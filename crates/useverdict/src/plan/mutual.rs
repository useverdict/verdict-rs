use super::*;

impl Planner<'_> {
    /// Lower a mutually recursive component into one tagged work table.
    pub(super) fn mutual(&mut self, id: &Relation) -> Result<Option<Input>, String> {
        fn reachable<'a>(
            graph: &BTreeMap<&'a Relation, Vec<&'a Relation>>,
            start: &'a Relation,
        ) -> BTreeSet<&'a Relation> {
            let mut found = BTreeSet::new();
            let mut pending = vec![start];
            while let Some(current) = pending.pop() {
                if found.insert(current) {
                    pending.extend(graph.get(current).into_iter().flatten().copied());
                }
            }
            found
        }
        let mut forward = BTreeMap::<&Relation, Vec<&Relation>>::new();
        let mut reverse = BTreeMap::<&Relation, Vec<&Relation>>::new();
        for (relation, definition) in &self.program.definitions {
            for atom in definition.clauses.iter().flat_map(|clause| &clause.joins) {
                forward.entry(relation).or_default().push(&atom.relation);
                reverse.entry(&atom.relation).or_default().push(relation);
            }
        }
        let reachable_forward = reachable(&forward, id);
        let reachable_reverse = reachable(&reverse, id);
        let members: Vec<_> = reachable_forward
            .intersection(&reachable_reverse)
            .map(|member| (*member).clone())
            .collect();
        if members.len() < 2 {
            return Ok(None);
        }
        let width = members.iter().map(|member| member.1).max().unwrap();
        let proof = self.request.mode == Mode::Proof;
        let name = self.cte_name(true);
        let mut columns = vec!["member".to_owned()];
        for i in 0..width {
            columns.push(format!("t{i}_tag"));
            columns.push(format!("t{i}_value"));
        }
        if proof {
            columns.extend(["proof".into(), "path".into()]);
        }
        let pg = self.profile.array_scans;
        let layout = |arity| Layout {
            types: vec![String::new(); arity],
            uuid: vec![false; arity],
            pg,
            live: vec![true; arity],
            proof,
            path: proof,
        };
        for member in &members {
            self.inputs.insert(
                member.clone(),
                Input {
                    source: Source::Table(name.clone()),
                    layout: layout(member.1),
                },
            );
            self.visiting.insert(member.clone());
        }
        let mut seeds = Vec::new();
        let mut steps = Vec::new();
        for (member_index, member) in members.iter().enumerate() {
            let def = &self.program.definitions[member];
            let row_layout = layout(member.1);
            let demand = vec![None; member.1];
            let finish = |query: Query| -> Query {
                let Query::Select(mut block) = query else {
                    unreachable!()
                };
                block.projection.retain(|(_, name)| name != "unit");
                block
                    .projection
                    .insert(0, (Expr::Integer(member_index as i64), "member".into()));
                let position = 1 + 2 * member.1;
                for i in member.1..width {
                    block.projection.insert(
                        position + 2 * (i - member.1),
                        (Expr::Null, format!("t{i}_tag")),
                    );
                    block.projection.insert(
                        position + 2 * (i - member.1) + 1,
                        (Expr::Null, format!("t{i}_value")),
                    );
                }
                Query::Select(block)
            };
            for mapping in &def.mappings {
                let (block, slots) = self.mapped(member, mapping)?;
                seeds.push(finish(self.finish(
                    member,
                    &row_layout,
                    block,
                    slots,
                    &demand,
                    (vec![], None),
                )));
            }
            if def.declared
                && self.program.database.is_none()
                && def.mappings.is_empty()
                && self.store.is_none_or(|store| {
                    store
                        .data()
                        .tables
                        .iter()
                        .any(|t| t.predicate.name == member.0 && t.predicate.arity == member.1)
                })
            {
                let (block, slots) = self.split(member, def);
                let children = vec![];
                seeds.push(finish(self.finish(
                    member,
                    &row_layout,
                    block,
                    slots,
                    &demand,
                    (children, None),
                )));
            }
            if def.context || (def.declared && self.program.database.is_none()) {
                for (i, (predicate, row)) in self.request.context.iter().enumerate() {
                    if predicate != &member.0 || row.len() != member.1 {
                        continue;
                    }
                    let slots = row
                        .iter()
                        .enumerate()
                        .map(|(j, value)| self.bind(Origin::Context(i, j), value.type_name()))
                        .collect();
                    seeds.push(finish(self.finish(
                        member,
                        &row_layout,
                        SelectBlock::default(),
                        slots,
                        &demand,
                        (vec![], None),
                    )));
                }
            }
            for clause in &def.clauses {
                let recursive: Vec<_> = clause
                    .joins
                    .iter()
                    .filter(|atom| members.contains(&atom.relation))
                    .collect();
                if recursive.len() > 1 {
                    return Err("nonlinear-recursion".into());
                }
                let (mut block, slots, children, mut path) = self.clause(clause, &demand)?;
                if let Some(atom) = recursive.first() {
                    let source = block
                        .from
                        .iter()
                        .find(|join| matches!(&join.source, Source::Table(table) if table == &name))
                        .ok_or("Missing recursive source")?;
                    let alias = source.alias.clone();
                    let tag = members
                        .iter()
                        .position(|member| member == &atom.relation)
                        .unwrap();
                    block.test(Expr::col(&alias, "member").eq(Expr::Integer(tag as i64)));
                    if proof {
                        path = Some(Expr::col(&alias, "path"));
                    }
                    steps.push(finish(self.finish(
                        member,
                        &row_layout,
                        block,
                        slots,
                        &demand,
                        (children, path),
                    )));
                } else {
                    seeds.push(finish(self.finish(
                        member,
                        &row_layout,
                        block,
                        slots,
                        &demand,
                        (children, path),
                    )));
                }
            }
        }
        if seeds.is_empty() {
            let mut block = SelectBlock::default();
            for column in &columns {
                let value = if pg {
                    let ty = match column.as_str() {
                        "member" => "integer",
                        "proof" | "path" => "jsonb",
                        _ => "text",
                    };
                    Expr::Native(Box::new(Expr::Null), ty.into())
                } else {
                    Expr::Null
                };
                block.project(value, column);
            }
            block.test(Expr::False);
            seeds.push(Query::Select(block));
        }
        seeds.extend(steps);
        self.ctes.push(CTE {
            name: name.clone(),
            columns,
            body: if pg {
                recursive_body(seeds, &name)
            } else {
                compound(seeds, false)
            },
        });
        for (index, member) in members.iter().enumerate() {
            let row_layout = layout(member.1);
            let alias = self.alias();
            let mut block = SelectBlock::default();
            block.join(Source::Table(name.clone()), alias.clone());
            block.test(Expr::col(&alias, "member").eq(Expr::Integer(index as i64)));
            for column in row_layout.columns() {
                let value = if column == "unit" {
                    Expr::Integer(1)
                } else {
                    Expr::col(&alias, &column)
                };
                block.project(value, &column);
            }
            self.inputs.insert(
                member.clone(),
                Input {
                    source: Source::Derived(Box::new(Query::Select(block))),
                    layout: row_layout,
                },
            );
            self.visiting.remove(member);
        }
        Ok(self.inputs.get(id).cloned())
    }
}
