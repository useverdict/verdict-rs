use super::*;

impl Planner<'_> {
    /// Lower a mutually recursive component into one tagged work table.
    pub(super) fn mutual(&mut self, id: &Relation) -> Result<Option<Node>, String> {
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
        let proof = self.request.mode == Mode::Proof && !self.denial;
        let name = self.cte_name(true);
        // A shared position can use one native column when the members
        // that populate it agree on their logical and physical types.
        let mut types = vec![String::new(); width];
        for (i, ty) in types.iter_mut().enumerate() {
            let mut candidates = members
                .iter()
                .flat_map(|member| {
                    let def = &self.program.definitions[member];
                    def.types
                        .get(i)
                        .into_iter()
                        .chain(def.clauses.iter().filter_map(|rule| rule.head.types.get(i)))
                })
                .filter(|ty| !ty.is_empty());
            if let Some(first) = candidates.next() {
                if concrete(first) && candidates.all(|other| other == first) {
                    *ty = first.clone();
                }
            }
        }
        let pg = self.profile.array_scans;
        let uuid = (0..width)
            .map(|i| {
                pg && members
                    .iter()
                    .filter(|member| member.1 > i)
                    .all(|member| self.storage[member][i])
            })
            .collect::<Vec<_>>();
        let layout = |arity, index| Layout {
            types: types[..arity].to_vec(),
            uuid: uuid[..arity].to_vec(),
            pg,
            live: vec![true; arity],
            inline: false,
            walk: proof.then(|| name.clone()),
            member: Some(index),
        };
        let mut columns = vec!["member".to_owned()];
        columns.extend(layout(width, 0).columns());
        for (index, member) in members.iter().enumerate() {
            let node = self.arena.add(Tree::Scan(
                Source::Table(name.clone()),
                layout(member.1, index),
            ));
            self.inputs.insert(member.clone(), node);
            self.visiting.insert(member.clone());
        }
        let mut seeds = Vec::new();
        let mut steps = Vec::new();
        for (member_index, member) in members.iter().enumerate() {
            let def = &self.program.definitions[member];
            let row_layout = layout(member.1, member_index);
            let demand = vec![None; member.1];
            let finish = |mut block: SelectBlock| {
                block.projection.retain(|(_, name)| name != "unit");
                block
                    .projection
                    .insert(0, (Expr::Integer(member_index as i64), "member".into()));
                for column in &columns[block.projection.len()..] {
                    block.project(Expr::Null, column);
                }
                Query::Select(block)
            };
            seeds.extend(
                self.base_arms(member, &row_layout, &demand, &demand)?
                    .into_iter()
                    .map(finish),
            );
            if def.context || (def.declared && self.program.database.is_none()) {
                for (i, (predicate, row)) in self.request.context.iter().enumerate() {
                    if predicate != predicate_name(member)
                        || row.len() != member.1
                        || !def.accepts_context(row)
                    {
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
                        vec![],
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
                for (mut block, slots, children) in self.lower(clause, &demand)? {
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
                        block.test(
                            Expr::col(&alias, "member").eq(Expr::Integer(tag as i64), &self.arena),
                        );
                    }
                    let row =
                        finish(self.finish(member, &row_layout, block, slots, &demand, children));
                    if recursive.is_empty() {
                        seeds.push(row);
                    } else {
                        steps.push(row);
                    }
                }
            }
        }
        if seeds.is_empty() {
            let mut block = SelectBlock::default();
            for column in &columns {
                let value = if pg {
                    let ty = match column.as_str() {
                        "member" => "integer",
                        _ => "text",
                    };
                    Expr::Native(self.arena.expr(Expr::Null), ty.into())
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
            body: self.arena.query(if pg {
                recursive_body(seeds, &name, &self.arena)
            } else {
                compound(seeds, false, &self.arena)
            }),
        });
        for (index, member) in members.iter().enumerate() {
            let row_layout = layout(member.1, index);
            let alias = self.alias();
            let mut block = SelectBlock::default();
            block.join(Source::Table(name.clone()), alias.clone());
            block.test(Expr::col(&alias, "member").eq(Expr::Integer(index as i64), &self.arena));
            for column in row_layout.columns() {
                let value = if column == "unit" {
                    Expr::Integer(1)
                } else {
                    Expr::col(&alias, &column)
                };
                block.project(value, &column);
            }
            let node = self.arena.add(Tree::Scan(
                Source::Derived(self.arena.query(Query::Select(block))),
                row_layout,
            ));
            self.inputs.insert(member.clone(), node);
            self.visiting.remove(member);
        }
        Ok(self.inputs.get(id).copied())
    }
}
