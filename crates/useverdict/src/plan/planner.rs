use super::*;
impl Planner<'_> {
    pub(super) fn cte_name(&mut self, recursive: bool) -> String {
        self.named_cte(if recursive { "walk" } else { "rel" })
    }

    pub(super) fn named_cte(&mut self, prefix: &str) -> String {
        loop {
            let name = format!("verdict_{prefix}_{}", self.next_alias);
            self.next_alias += 1;
            if self
                .request
                .outer
                .values()
                .any(|(alias, _)| alias.eq_ignore_ascii_case(&name))
            {
                continue;
            }
            if !self
                .program
                .definitions
                .values()
                .flat_map(|d| &d.mappings)
                .any(|m| {
                    m.table.eq_ignore_ascii_case(&name)
                        || m.table
                            .rsplit_once('.')
                            .is_some_and(|(_, table)| table.eq_ignore_ascii_case(&name))
                })
            {
                return name;
            }
        }
    }
    pub(super) fn alias(&mut self) -> String {
        loop {
            self.next_alias += 1;
            let alias = format!("v{}", self.next_alias);
            if !self
                .request
                .outer
                .values()
                .any(|(name, _)| name.eq_ignore_ascii_case(&alias))
            {
                return alias;
            }
        }
    }
    pub(super) fn uuid_type(&self, ty: &str) -> bool {
        if !self.profile.array_scans || !concrete(ty) || primitive(ty) {
            return false;
        }
        let mut found = false;
        // A sliced program may omit the mapping that determines the
        // physical type of a literal-only result.
        for m in self.catalog.definitions.values().flat_map(|d| &d.mappings) {
            for (logical, (name, storage)) in m.types.iter().zip(&m.columns) {
                if logical == ty && !name.is_empty() {
                    if storage != "uuid" {
                        return false;
                    }
                    found = true;
                }
            }
        }
        found
    }
    pub(super) fn bind(&mut self, origin: Origin, ty: &str) -> Slot {
        let i = self
            .origins
            .iter()
            .position(|o| o == &origin)
            .unwrap_or_else(|| {
                self.origins.push(origin);
                self.origins.len() - 1
            });
        let array = matches!(
            self.origins[i],
            Origin::Candidates | Origin::ContextColumn(..) | Origin::ContextArray(..)
        );
        let value = if self.profile.array_scans {
            Expr::TypedBind(
                i + 1,
                match ty {
                    "int" => "bigint",
                    "boolean" => "boolean",
                    _ => "text",
                }
                .into(),
                array,
            )
        } else {
            Expr::Bind(i + 1)
        };
        let value = if self.uuid_type(ty) && !array {
            Expr::Native(self.arena.expr(value), "uuid".into())
        } else {
            value
        };
        Slot::typed(ty, value)
    }
    pub(super) fn term(&mut self, term: &Term, env: &Env) -> Result<Slot, String> {
        match term {
            Term::Var(name) => env
                .get(name)
                .cloned()
                .ok_or_else(|| format!("Unbound variable {name}")),
            Term::Global(name) => {
                let ty = self
                    .request
                    .globals
                    .get(name)
                    .map(GroundTerm::type_name)
                    .ok_or_else(|| format!("Unknown global {name}"))?;
                Ok(self.bind(Origin::Global(name.clone()), ty))
            }

            Term::Literal(ty, value) => literal(ty, value),
            Term::Wildcard => Err("Wildcard has no value".into()),
        }
    }
    pub(super) fn query_arg(&mut self, i: usize) -> Result<Option<Slot>, String> {
        Ok(match &self.request.args[i] {
            Argument::Bound(v) => Some(self.bind(Origin::Argument(i), v.type_name())),
            Argument::Outer(ty) => {
                let (alias, col) = self.request.outer.get(&i).ok_or("Missing outer column")?;
                let value = Expr::col(alias, col);
                Some(Slot::typed(
                    ty,
                    if self.uuid_type(ty) {
                        Expr::Native(
                            self.arena
                                .expr(Expr::Cast(self.arena.expr(value), Storage::Text)),
                            "uuid".into(),
                        )
                    } else {
                        value
                    },
                ))
            }
            Argument::Free(_) => None,
        })
    }
    /// Split a mapped scalar inequality into two indexable ranges. Keep
    /// dynamic tags, entity identity and local joins on the equality path.
    fn inequality(&self, left: &Slot, right: &Slot) -> Expr {
        let uuid = |slot: &Slot| matches!(&slot.value, Expr::Native(_,ty) if ty=="uuid");
        if self.profile.array_scans && left.ty() == right.ty() && uuid(left) != uuid(right) {
            let text = |slot: &Slot| {
                if uuid(slot) {
                    Expr::Cast(self.arena.expr(slot.value.clone()), Storage::Text)
                } else {
                    slot.value.clone()
                }
            };
            return text(left).collate(&self.arena).compare(
                Comparison::Ne,
                text(right),
                &self.arena,
            );
        }
        let fallback = || left.eq(right, &self.arena).negate(&self.arena);
        if !self.profile.array_scans
            || left.ty() != right.ty()
            || !matches!(left.ty(), "int" | "string")
        {
            return fallback();
        }
        let (column, bound) = if right.value.is_constant() {
            (&left.value, &right.value)
        } else if left.value.is_constant() {
            (&right.value, &left.value)
        } else {
            return fallback();
        };
        let mapped = match column {
            Expr::NativeColumn(..) | Expr::Epoch(..) => true,
            Expr::Collate(id) => matches!(self.arena.scalar(*id), Expr::NativeColumn(..)),
            _ => false,
        };
        if mapped {
            self.ranges(column.clone(), bound.clone())
        } else {
            fallback()
        }
    }

    /// Both comparisons share the original bind and preserve SQL null semantics.
    fn ranges(&self, column: Expr, bound: Expr) -> Expr {
        Expr::Or(self.arena.expressions(vec![
            column.clone().compare(Comparison::Lt, bound.clone(), &self.arena),
            column.compare(Comparison::Gt, bound, &self.arena),
        ]))
    }

    pub(super) fn where_expr(
        &mut self,
        filter: &crate::clause::Where,
        alias: &str,
        mapping: &Mapping,
    ) -> Result<Expr, String> {
        use crate::clause::Where;
        Ok(match filter {
            Where::And(a, b) => {
                let items = vec![
                    self.where_expr(a, alias, mapping)?,
                    self.where_expr(b, alias, mapping)?,
                ];
                Expr::And(self.arena.expressions(items))
            }
            Where::Or(a, b) => {
                let items = vec![
                    self.where_expr(a, alias, mapping)?,
                    self.where_expr(b, alias, mapping)?,
                ];
                Expr::Or(self.arena.expressions(items))
            }
            Where::Compare(column, op, term) => {
                self.where_test(alias, column, op, term, mapping)?
            }
        })
    }
    pub(super) fn where_test(
        &mut self,
        alias: &str,
        column: &str,
        op: &str,
        term: &Term,
        mapping: &Mapping,
    ) -> Result<Expr, String> {
        let left = Expr::col(alias, column);
        let right = self.term(term, &Env::new())?;
        let op = comparison(op)?;
        if right.value == Expr::Null {
            return Ok(if op == Comparison::Eq {
                Expr::IsNull(self.arena.expr(left))
            } else {
                left.present(&self.arena)
            });
        }
        let storage = mapping
            .columns
            .iter()
            .find(|(name, _)| name == column)
            .map(|(_, storage)| storage.as_str());
        let left = if self.profile.array_scans
            && matches!(storage, Some("timestamptz:s" | "timestamptz:ms"))
            && right.ty() == "int"
        {
            Expr::Epoch(self.arena.expr(left), storage == Some("timestamptz:ms"))
        } else if right.ty() == "string" {
            left.collate(&self.arena)
        } else {
            left
        };
        // Keep a row filter separate from the key chosen for an edge probe.
        if op == Comparison::Eq {
            return Ok(left
                .compare(Comparison::Ne, right.value, &self.arena)
                .negate(&self.arena));
        }
        if self.profile.array_scans
            && op == Comparison::Ne
            && matches!(right.ty(), "int" | "string")
            && storage != Some("uuid")
        {
            return Ok(self.ranges(left, right.value));
        }
        Ok(left.compare(op, right.value, &self.arena))
    }
    /// Keep nullable scans on a native index range when the key comes
    /// from a join rather than a directly bound parameter.
    pub(super) fn range_position(&self, id: &Relation) -> Option<usize> {
        if let Some(i) = self.demands.get(id).and_then(|d| {
            d.iter()
                .position(|x| x.as_ref().is_some_and(|s| s.value != Expr::Null))
        }) {
            return Some(i);
        }
        for (rel, def) in &self.program.definitions {
            if !self.demands.contains_key(rel) {
                continue;
            }
            if let Some(step) = def.linear_step() {
                if step.edge == *id {
                    return Some(1 - step.from);
                }
            }
        }
        for (rel, def) in &self.program.definitions {
            if !self.demands.contains_key(rel) {
                continue;
            }
            for clause in &def.clauses {
                if !accepts(&clause.head, &self.demands[rel]) {
                    continue;
                }
                for (atom, _) in clause.inputs().filter(|(a, _)| a.relation == *id) {
                    for (i, t) in atom.terms.iter().enumerate() {
                        if t.variable().is_some()
                            && clause
                                .joins
                                .iter()
                                .any(|j| !std::ptr::eq(j, atom) && j.terms.contains(t))
                        {
                            return Some(i);
                        }
                    }
                }
            }
        }
        Some(0)
    }
    pub(super) fn mapped(
        &mut self,
        id: &Relation,
        mapping: &Mapping,
    ) -> Result<(SelectBlock, Vec<Slot>), String> {
        let alias = self.alias();
        let mut block = SelectBlock::default();
        let range = if self.program.database.is_some()
            && self.request.predicate == "authorize"
            && self.request.mode == Mode::Bindings
            && self.demands.get(id).is_some_and(|args| {
                args.iter()
                    .all(|slot| slot.as_ref().is_none_or(|s| s.value == Expr::Null))
            }) {
            Some(0)
        } else {
            self.range_position(id)
        };
        block.join(Source::Table(mapping.table.clone()), alias.clone());
        let mut slots = vec![];
        for (i, (name, storage)) in mapping.columns.iter().enumerate() {
            let ty = &mapping.types[i];
            let value = Expr::col(&alias, name);
            if let Some(lit) = &mapping.literals[i] {
                let slot = self.term(lit, &Env::new())?;
                if !name.is_empty() {
                    block.test(Slot::typed(ty, value).eq(&slot, &self.arena));
                }
                slots.push(slot);
            } else {
                if range == Some(i) && !self.profile.array_scans {
                    let min = if storage == "text" {
                        Expr::Text(String::new())
                    } else {
                        Expr::Integer(i64::MIN)
                    };
                    block.test(value.clone().compare(Comparison::Ge, min, &self.arena));
                } else {
                    block.test(value.clone().present(&self.arena));
                }
                let value = if self.profile.array_scans {
                    match storage.as_str() {
                        "uuid" => Expr::Native(
                            self.arena
                                .expr(Expr::NativeColumn(alias.clone(), name.clone())),
                            storage.clone(),
                        ),
                        "timestamptz:s" | "timestamptz:ms" => {
                            Expr::Epoch(self.arena.expr(value), storage.ends_with("ms"))
                        }
                        _ if matches!(ty.as_str(), "int" | "string") => {
                            Expr::NativeColumn(alias.clone(), name.clone())
                        }
                        _ => value,
                    }
                } else {
                    value
                };
                let value = if self.profile.preserve_text_collation && storage == "text" {
                    value.collate(&self.arena)
                } else {
                    value
                };
                slots.push(Slot::typed(ty, value));
            }
        }
        if let Some(filter) = &mapping.where_expr {
            block.test(self.where_expr(filter, &alias, mapping)?);
        } else {
            for (column, op, term) in &mapping.filters {
                block.test(self.where_test(&alias, column, op, term, mapping)?);
            }
        }
        Ok((block, slots))
    }
    pub(super) fn split(&mut self, id: &Relation, def: &Definition) -> (SelectBlock, Vec<Slot>) {
        let alias = self.alias();
        let mut block = SelectBlock::default();
        let table = self.store.and_then(|store| {
            store.data().tables.iter().find(|table| {
                table.predicate.name == predicate_name(id) && table.predicate.arity == id.1
            })
        });
        if let Some(table) = table {
            block.join(Source::Table(table.table.clone()), alias.clone());
        } else if self.store.is_some() {
            block.test(Expr::False);
        } else {
            block.join(Source::Table("verdict_facts".into()), alias.clone());
            block.test(
                Expr::col(&alias, "predicate")
                    .eq(Expr::Text(predicate_name(id).to_owned()), &self.arena),
            );
            if id.1 < 3 {
                block.test(Expr::IsNull(
                    self.arena
                        .expr(Expr::col(&alias, &format!("t{}_typeCode", id.1))),
                ));
            }
        }
        let slots = (0..id.1)
            .map(|i| {
                let (tag, value) = if let Some(table) = table {
                    let columns = &table.terms[i];
                    (
                        Expr::col(&alias, &columns.type_code),
                        Expr::col(&alias, &columns.value),
                    )
                } else if self.store.is_some() {
                    (Expr::Null, Expr::Null)
                } else {
                    (
                        Expr::col(&alias, &format!("t{i}_typeCode")),
                        Expr::col(&alias, &format!("t{i}_value")),
                    )
                };
                let ty = &def.types[i];
                if ty.is_empty() {
                    Slot {
                        tag,
                        value,
                        actions: None,
                    }
                } else {
                    block.test(tag.eq(Expr::Tag(ty.clone()), &self.arena));
                    Slot::typed(ty, value)
                }
            })
            .collect();
        (block, slots)
    }
}

/// A closure's seed relation reads the original predicate's facts.
pub(super) fn predicate_name(id: &Relation) -> &str {
    let name = id.0.split("#slice_").next().unwrap();
    name.strip_prefix("#edge_")
        .unwrap_or(name)
        .split('#')
        .next()
        .unwrap()
}

pub(super) fn accepts(atom: &Atom, demand: &Demand) -> bool {
    atom.terms
        .iter()
        .zip(&atom.types)
        .zip(demand)
        .all(|((term, ty), value)| {
            let Some(value) = value else { return true };
            if let Term::Literal(ty, action) = term {
                if value.actions.as_ref().is_some_and(BTreeSet::is_empty)
                    || ty == "string"
                        && value
                            .actions
                            .as_ref()
                            .is_some_and(|set| !set.contains(action))
                {
                    return false;
                }
            }
            if !compatible(ty, value.ty()) {
                return false;
            }
            if let Term::Literal(ty, text) = term {
                if matches!(
                    value.value,
                    Expr::Integer(_) | Expr::Boolean(_) | Expr::Text(_)
                ) {
                    return literal(ty, text).is_ok_and(|slot| slot.value == value.value);
                }
            }
            true
        })
}

fn propagate(clause: &Clause, demand: &Demand, atom: &Atom) -> Demand {
    atom.terms
        .iter()
        .map(|term| {
            if let Term::Literal(ty, v) = term {
                return literal(ty, v).ok();
            }
            if let Term::Var(name) = term {
                let i = clause
                    .head
                    .terms
                    .iter()
                    .position(|t| t.variable() == Some(name))?;
                if clause.recursive
                    && clause.joins.iter().any(|j| {
                        j.relation == clause.head.relation && j.terms[i] != clause.head.terms[i]
                    })
                {
                    return None;
                }
                return demand[i].clone();
            }
            None
        })
        .collect()
}

impl Planner<'_> {
    /// A strict closure may start at the demanded destination and extend
    /// the opposite endpoint. Preserve the original head column order.
    pub(super) fn reverse_step(
        &self,
        id: &Relation,
        def: &Definition,
        demand: &Demand,
    ) -> Option<Clause> {
        let step = def.linear_step()?;
        if self.request.mode == Mode::Proof || !def.strict_closure(&step) {
            return None;
        }
        let fixed = 1 - step.moving;
        if demand[step.moving]
            .as_ref()
            .is_none_or(|slot| slot.value == Expr::Null)
            || demand[fixed]
                .as_ref()
                .is_some_and(|slot| slot.value != Expr::Null)
        {
            return None;
        }
        let mut rule = step.rule;
        let prev = rule.joins.iter().find(|a| a.relation == *id)?.terms[step.moving].clone();
        for atom in &mut rule.joins {
            if atom.relation == *id {
                atom.terms[fixed] = prev.clone();
                atom.terms[step.moving] = rule.head.terms[step.moving].clone();
            } else {
                atom.terms[step.from] = prev.clone();
                atom.terms[1 - step.from] = rule.head.terms[fixed].clone();
            }
        }
        Some(rule)
    }
    /// A literal choice on an invariant argument remains valid when the
    /// direction of the edge changes. Keep its filter on the reversed step.
    fn walk_step(&self, def: &Definition) -> Option<crate::clause::LinearStep> {
        if self.program.database.is_none()
            || self.request.predicate == "authorize"
            || self.request.mode == Mode::Proof
        {
            return def.linear_step();
        }
        let rule = def.clauses.iter().find(|rule| rule.recursive)?;
        if rule.literal_filters.is_empty() {
            return def.linear_step();
        }
        let mut plain = def.clone();
        for clause in &mut plain.clauses {
            clause.literal_filters.clear();
        }
        let mut step = plain.linear_step()?;
        if rule.literal_filters.iter().any(|(term, _)| {
            !rule.head.terms.contains(term) || rule.head.terms[step.moving] == *term
        }) {
            return None;
        }
        step.rule = rule.clone();
        Some(step)
    }

    /// A reverse walk needs a single native endpoint shared by the edge and
    /// every contributing producer. Otherwise use the ordinary recursive rule.
    pub(super) fn reverse_target(&self, def: &Definition, demand: &Demand) -> Option<usize> {
        if self.request.traversal.is_none()
            && self.request.mode != Mode::Check
            && self.program.database.is_none()
        {
            return None;
        }
        let step = self.walk_step(def)?;
        if self.program.database.is_some()
            && demand.iter().any(|d| {
                d.as_ref().is_none_or(|s| {
                    s.value == Expr::Null
                        || self
                            .arena
                            .column(self.arena.expr(s.value.clone()))
                            .is_some()
                })
            })
        {
            return None;
        }
        if (def.strict_closure(&step)
            && (self.program.database.is_none() || self.request.predicate == "authorize"))
            || self.request.mode == Mode::Proof
            || (self.program.database.is_some() && !def.clauses.iter().any(|c| !c.recursive))
        {
            return None;
        }
        let key = demand[step.moving].as_ref()?;
        if key.value == Expr::Null || !concrete(key.ty()) || def.types[step.moving] != key.ty() {
            return None;
        }
        let edge = &self.program.definitions[&step.edge];
        if edge.types.iter().any(|ty| ty != key.ty()) {
            return None;
        }
        if step.rule.joins.iter().any(|atom| {
            atom.types.iter().enumerate().any(|(i, ty)| {
                !ty.is_empty() && ty != &self.program.definitions[&atom.relation].types[i]
            })
        }) {
            return None;
        }
        Some(step.moving)
    }

    pub(super) fn collect_demands(&mut self, root: &Relation, demand: Demand) {
        let mut work = vec![(root.clone(), demand)];
        while let Some((id, mut demand)) = work.pop() {
            if let Some(prev) = self.demands.get(&id) {
                for (slot, old) in demand.iter_mut().zip(prev) {
                    if slot != old {
                        *slot = None;
                    }
                }
                if *prev == demand {
                    continue;
                }
            }
            self.demands.insert(id.clone(), demand.clone());
            let Some(def) = self.program.definitions.get(&id) else {
                continue;
            };
            let reverse = self.reverse_step(&id, def, &demand);
            let reverse_target = self.reverse_target(def, &demand);
            if let Some(rule) = &reverse {
                self.reverse.insert(id.clone(), rule.clone());
            } else {
                self.reverse.remove(&id);
            }
            for clause in &def.clauses {
                let clause = if clause.recursive {
                    reverse.as_ref().unwrap_or(clause)
                } else {
                    clause
                };
                if !accepts(&clause.head, &demand) {
                    continue;
                }
                for (atom, _) in clause.inputs() {
                    if atom.relation == id && (!clause.recursive || reverse_target.is_some()) {
                        continue;
                    }
                    let mut pushed = demand.clone();
                    if let Some(pos) = reverse_target {
                        pushed[pos] = None;
                    }
                    work.push((atom.relation.clone(), propagate(clause, &pushed, atom)));
                }
            }
        }
        self.uses.clear();
        for (id, demand) in &self.demands {
            let Some(def) = self.program.definitions.get(id) else {
                continue;
            };
            for clause in &def.clauses {
                if accepts(&clause.head, demand) {
                    for (atom, _) in clause.inputs() {
                        *self.uses.entry(atom.relation.clone()).or_default() += 1;
                    }
                }
            }
        }
    }
    /// A wildcard can drop a column only when all callers ignore it.
    /// Keep row guards and multiplicities even when no values survive.
    pub(super) fn live_columns(&self, id: &Relation, recursive: bool, proof: bool) -> Vec<bool> {
        let mut live = vec![true; id.1];
        if recursive
            || proof
            || id.0 == self.request.predicate
            || matches!(id.0.as_str(), "allow" | "deny")
        {
            return live;
        }
        let mut calls = self
            .program
            .definitions
            .values()
            .flat_map(|d| &d.clauses)
            .flat_map(Clause::inputs)
            .filter(|(a, _)| a.relation == *id)
            .peekable();
        if calls.peek().is_none() {
            return live;
        }
        live.fill(false);
        for (atom, _) in calls {
            for (i, term) in atom.terms.iter().enumerate() {
                if term != &Term::Wildcard
                    || (!atom.types[i].is_empty()
                        && atom.types[i] != self.program.definitions[id].types[i])
                {
                    live[i] = true;
                }
            }
        }
        live
    }
    /// A forwarding chain with no matching head or live stored alternative
    /// is empty. Cyclic or shared paths remain conservative.
    pub(super) fn no_producer(&self, id: &Relation, seen: &mut BTreeSet<Relation>) -> bool {
        if !seen.insert(id.clone()) {
            return false;
        }
        let Some(def) = self.program.definitions.get(id) else {
            return false;
        };
        let Some(demand) = self.demands.get(id) else {
            return false;
        };
        if !def.mappings.is_empty()
            || self.request.context.iter().any(|(name, row)| {
                name == predicate_name(id) && row.len() == id.1 && def.accepts_context(row)
            })
            || (def.declared
                && self.store.is_none_or(|store| {
                    store.data().tables.iter().any(|t| {
                        t.predicate.name == predicate_name(id) && t.predicate.arity == id.1
                    })
                }))
        {
            return false;
        }
        def.clauses
            .iter()
            .filter(|c| accepts(&c.head, demand))
            .all(|c| {
                c.joins
                    .iter()
                    .any(|atom| self.no_producer(&atom.relation, seen))
            })
    }
    pub(super) fn input(&mut self, id: &Relation) -> Result<Node, String> {
        if let Some(input) = self.inputs.get(id) {
            return Ok(*input);
        }
        let demand = self
            .demands
            .get(id)
            .cloned()
            .unwrap_or_else(|| vec![None; id.1]);
        self.relation(id, demand, None)
    }

    /// Literal and type restrictions can break a syntactic self edge.
    /// Lower that demand through the same base scans and rule pipeline.
    pub(super) fn relation(
        &mut self,
        id: &Relation,
        demand: Demand,
        restricted: Option<&Atom>,
    ) -> Result<Node, String> {
        let def = self
            .program
            .definitions
            .get(id)
            .ok_or_else(|| format!("Unknown relation {}", id.0))?;
        let recursive = restricted.is_none()
            && def
                .clauses
                .iter()
                .any(|c| c.recursive && accepts(&c.head, &demand));
        if recursive {
            if let Some(input) = self.mutual(id)? {
                return Ok(input);
            }
            if def
                .clauses
                .iter()
                .any(|c| c.joins.iter().filter(|a| a.relation == *id).count() > 1)
            {
                return Err("nonlinear-recursion".into());
            }
        }
        let proof = self.request.mode == Mode::Proof && !self.denial;
        let mut types = def.types.clone();
        for ty in &mut types {
            if !concrete(ty) {
                ty.clear();
            }
        }
        for (i, ty) in types.iter_mut().enumerate() {
            if ty.is_empty() {
                if let Some(slot) = &demand[i] {
                    if concrete(slot.ty()) {
                        *ty = slot.ty().into();
                    }
                }
            }
        }
        let name = self.cte_name(recursive);
        let layout = Layout {
            uuid: self
                .storage
                .get(id)
                .cloned()
                .unwrap_or_else(|| vec![false; id.1]),
            pg: self.profile.array_scans,
            types,
            live: self.live_columns(id, recursive, proof),
            inline: proof && !recursive,
            walk: (proof && recursive).then(|| name.clone()),
            member: None,
        };
        let mapped = self.program.database.is_some() && !proof;
        let shared = restricted.is_none() && !mapped && self.uses.get(id).copied().unwrap_or(0) > 1;
        let replayed = restricted.is_none()
            && proof
            && !recursive
            && (def.mappings.len() > 1 || def.context)
            && self.visiting.iter().any(|parent| {
                self.program.definitions[parent]
                    .clauses
                    .iter()
                    .any(|rule| rule.recursive)
            });
        let source = Source::Table(name.clone());
        if recursive {
            let node = self.arena.add(Tree::Scan(source.clone(), layout.clone()));
            self.inputs.insert(id.clone(), node);
        }
        if restricted.is_none() && !self.visiting.insert(id.clone()) {
            return Err(format!("Unsupported recursive call to {}", id.0));
        }
        let mut seed_demand = if mapped
            && def.clauses.is_empty()
            && def.mappings.len() + usize::from(def.context) > 1
            && !self.visiting.is_empty()
            && self.visiting.len() > 1
        {
            vec![None; id.1]
        } else {
            demand.clone()
        };
        let reverse_target = self.reverse_target(def, &demand);
        if let Some(pos) = reverse_target {
            seed_demand[pos] = None;
        }
        let mut arms = self.base_arms(id, &layout, &demand, &seed_demand)?;
        if def.context || (def.declared && self.program.database.is_none()) {
            if self.profile.array_scans || mapped {
                let mut groups = BTreeMap::<Vec<&str>, Vec<usize>>::new();
                for (i, (name, row)) in self.request.context.iter().enumerate() {
                    if name == predicate_name(id) && row.len() == id.1 && def.accepts_context(row) {
                        groups
                            .entry(row.iter().map(GroundTerm::type_name).collect())
                            .or_default()
                            .push(i);
                    }
                }
                if groups.is_empty() && def.context && mapped {
                    groups.insert(def.types.iter().map(String::as_str).collect(), Vec::new());
                }
                for (types, rows) in groups {
                    let alias = self.alias();
                    let mut block = SelectBlock::default();
                    let arrays = types
                        .iter()
                        .enumerate()
                        .map(|(j, ty)| {
                            if def.context
                                && mapped
                                && (!self.program.invariants.is_empty()
                                    || !self.program.context_modes.is_empty())
                            {
                                self.bind(
                                    Origin::ContextArray(
                                        predicate_name(id).into(),
                                        types.iter().map(|s| s.to_string()).collect(),
                                        j,
                                    ),
                                    ty,
                                )
                                .value
                            } else if rows.is_empty() && self.profile.array_scans {
                                Expr::Native(
                                    self.arena.expr(Expr::Text("{}".into())),
                                    match *ty {
                                        "int" => "bigint[]",
                                        "boolean" => "boolean[]",
                                        _ => "text[]",
                                    }
                                    .into(),
                                )
                            } else {
                                self.bind(Origin::ContextColumn(rows.clone(), j), ty).value
                            }
                        })
                        .collect();
                    if self.profile.array_scans {
                        block.join(Source::Unnest(arrays), alias.clone());
                    } else {
                        for (i, value) in arrays.into_iter().enumerate() {
                            let name = format!("{alias}_{i}");
                            block.join(Source::JsonEach(value), name.clone());
                            if i > 0 {
                                block.from[i].on.push(
                                    Expr::col(&name, "key")
                                        .eq(Expr::col(&format!("{alias}_0"), "key"), &self.arena),
                                );
                            }
                        }
                    }
                    let slots = types
                        .iter()
                        .enumerate()
                        .map(|(j, ty)| {
                            let value = if self.profile.array_scans {
                                Expr::col(&alias, &format!("c{j}"))
                            } else {
                                Expr::col(&format!("{alias}_{j}"), "value")
                            };
                            let value = if self.uuid_type(ty) {
                                Expr::Native(
                                    self.arena
                                        .expr(Expr::Cast(self.arena.expr(value), Storage::Text)),
                                    "uuid".into(),
                                )
                            } else {
                                value
                            };
                            Slot::typed(ty, value)
                        })
                        .collect();
                    arms.push(self.finish(id, &layout, block, slots, &seed_demand, vec![]));
                }
            } else {
                for (i, (name, row)) in self.request.context.iter().enumerate() {
                    if name != predicate_name(id) || row.len() != id.1 || !def.accepts_context(row)
                    {
                        continue;
                    }
                    let slots = row
                        .iter()
                        .enumerate()
                        .map(|(j, v)| self.bind(Origin::Context(i, j), v.type_name()))
                        .collect();
                    arms.push(self.finish(
                        id,
                        &layout,
                        SelectBlock::default(),
                        slots,
                        &seed_demand,
                        vec![],
                    ));
                }
            }
        }
        for step in [false, true] {
            if step {
                if recursive && arms.is_empty() {
                    arms.push(layout.empty(&self.arena));
                }
                if let Some(step) = self.walk_step(def).filter(|_| recursive && !proof) {
                    if let Some(reverse) =
                        self.reverse_walk(&step, &demand, &layout, &name, &arms)?
                    {
                        self.visiting.remove(id);
                        self.inputs.insert(id.clone(), reverse);
                        return Ok(reverse);
                    }
                    if !mapped
                        && !self.reverse.contains_key(id)
                        && !demand
                            .iter()
                            .any(|slot| slot.as_ref().is_some_and(|s| s.value != Expr::Null))
                        && self.uses.get(id) == Some(&2)
                    {
                        let seeds = self.program.walk_seeds(id, &step);
                        if !seeds.is_empty()
                            && seeds.iter().all(|s| {
                                s.joins
                                    .iter()
                                    .all(|a| self.demands.contains_key(&a.relation))
                            })
                        {
                            self.restrict_seeds(&mut arms, &layout, &seeds)?;
                        }
                    }
                }
            }
            let mut alternatives = Vec::new();
            let reversed = self.reverse.get(id).cloned();
            for clause in &def.clauses {
                let is_step = clause.joins.iter().any(|a| a.relation == *id);
                if restricted.is_some_and(|atom| !crate::clause::compatible(atom, &clause.head)) {
                    continue;
                }
                if restricted.is_some() && clause.recursive {
                    return Err(format!("Unresolved recursion in {}", id.0));
                }
                if step != is_step || !accepts(&clause.head, &demand) {
                    continue;
                }
                // Keep demand collection intact so recursive dependencies
                // remain available to denials even when every grant is covered.
                if mapped
                    && self.request.predicate == "authorize"
                    && id.0 == "allow"
                    && let [helper] = clause.joins.as_slice()
                    && self.program.definitions[&helper.relation].clauses.len() > 1
                    && let Some(deny) = self.program.definitions.get(&("deny".into(), id.1))
                    && deny.clauses.iter().any(|denial| {
                        denial.head.terms == clause.head.terms
                            && denial.head.types == clause.head.types
                            && denial.joins == clause.joins
                            && denial.equalities == clause.equalities
                            && denial.literal_filters == clause.literal_filters
                            && denial.unbound == clause.unbound
                            && denial.tests.iter().all(|test| clause.tests.contains(test))
                    })
                {
                    continue;
                }
                let clause = if clause.recursive {
                    reversed.as_ref().unwrap_or(clause)
                } else {
                    clause
                };
                let contracted = if step
                    && self.request.mode != Mode::Proof
                    && reversed.is_none()
                    && reverse_target.is_none()
                {
                    self.contract_step(clause)
                } else {
                    None
                };
                let clause = contracted.as_ref().unwrap_or(clause);
                for (block, slots, children) in self.lower(clause, &seed_demand)? {
                    let arm = self.finish(id, &layout, block, slots, &seed_demand, children);
                    if !recursive && !proof && !mapped {
                        alternatives.push(arm);
                    } else if !arm.tests.contains(&Expr::False) || !mapped {
                        arms.push(arm);
                    }
                }
            }
            let domain = self.alias();
            arms.extend(factor(alternatives, &self.arena, &domain));
        }
        if restricted.is_none() {
            self.visiting.remove(id);
        }
        if arms.is_empty() {
            arms.push(layout.empty(&self.arena));
        }
        if mapped
            && !recursive
            && !def.clauses.is_empty()
            && self.request.mode == Mode::Bindings
            && arms.len() > 1
        {
            let free = self
                .request
                .args
                .iter()
                .enumerate()
                .filter(|(_, arg)| matches!(arg, Argument::Free(_)))
                .map(|(i, _)| i)
                .collect::<Vec<_>>();
            let authorization = self.request.predicate == "authorize";
            if let [slot] = free.as_slice()
                && (if authorization {
                    matches!(id.0.as_str(), "allow" | "deny")
                } else {
                    self.request.predicate == id.0
                })
            {
                if authorization {
                    for row in &mut arms {
                        for (i, bound) in demand.iter().enumerate() {
                            if let Some(bound) = bound
                                && bound.value != Expr::Null
                                && let Some((value, _)) = row
                                    .projection
                                    .iter_mut()
                                    .find(|(_, name)| *name == format!("t{i}"))
                                && *value != Expr::Null
                            {
                                *value = bound.value.clone();
                            }
                        }
                    }
                }
                arms = self.group_projection(arms, *slot, authorization);
            }
        }
        if !recursive
            && !proof
            && arms.len() > 1
            && (!mapped
                || (self.bound_query() && self.request.predicate == id.0)
                || (self.request.predicate == "authorize" && !def.clauses.is_empty()))
            && demand
                .iter()
                .all(|s| s.as_ref().is_some_and(|s| s.value != Expr::Null))
            && def.clauses.iter().all(|c| c.unbound.is_empty())
            && (!def.declared || self.bound_query())
        {
            let mut block = SelectBlock::default();
            let slots = demand
                .iter()
                .map(|s| s.clone().unwrap())
                .collect::<Vec<_>>();
            layout.project(&mut block, &slots, &self.arena);
            existence(&mut block, arms, &self.arena);
            arms = vec![block];
        }
        if !recursive
            && !proof
            && !mapped
            && arms.len() > 1
            && arms
                .iter()
                .all(|row| row.from.is_empty() && row.tests.is_empty())
        {
            let rows = arms
                .into_iter()
                .map(|row| row.projection.into_iter().map(|(expr, _)| expr).collect())
                .collect();
            let mut block = SelectBlock::default();
            let alias = self.alias();
            block.join(
                Source::Derived(self.arena.query(Query::Values(rows))),
                alias.clone(),
            );
            for (i, name) in layout.columns().iter().enumerate() {
                block.project(Expr::col(&alias, &format!("column{}", i + 1)), name);
            }
            arms = vec![block];
        }
        if recursive && self.profile.array_scans && mapped {
            for row in &mut arms {
                for (value, name) in &mut row.projection {
                    if let Some(i) = name.strip_prefix('t').and_then(|n| n.parse::<usize>().ok())
                        && !layout.uuid[i]
                        && !matches!(layout.types[i].as_str(), "int" | "boolean")
                        && !matches!(value, Expr::Collate(_))
                    {
                        if matches!(value, Expr::Native(_, ty) if ty == "text") {
                            *value = Expr::Cast(self.arena.expr(value.clone()), Storage::Text);
                        }
                        *value = value.clone().collate(&self.arena);
                    }
                }
            }
        }
        let arms = arms.into_iter().map(Query::Select).collect();
        let body = if recursive && self.profile.array_scans {
            recursive_body(arms, &name, &self.arena)
        } else {
            compound(
                arms,
                !recursive
                    && !def
                        .clauses
                        .iter()
                        .any(|c| c.joins.iter().any(|a| a.relation == *id))
                    && !(def.clauses.is_empty() && def.declared),
                &self.arena,
            )
        };
        let source = if recursive
            || replayed
            || (shared
                && !(self.request.mode == Mode::Check && self.visiting.is_empty())
                && (!def.clauses.is_empty()
                    || def.mappings.len() > 1
                    || def.context
                    || (!proof && self.uses[id] > 2)))
        {
            self.ctes.push(CTE {
                name,
                columns: layout.columns(),
                body: self.arena.query(body),
            });
            source
        } else {
            Source::Derived(self.arena.query(body))
        };
        if mapped
            && def.clauses.is_empty()
            && def.mappings.len() + usize::from(def.context) > 1
            && let Source::Derived(query) = source
        {
            self.mapped_sources.insert(query);
        }
        let input = self.arena.add(Tree::Scan(source, layout));
        if restricted.is_none() {
            self.inputs.insert(id.clone(), input);
        }
        Ok(input)
    }
    /// Share the projecting scan only when the alternatives have the same
    /// physical lookup. Unfiltered projections retain independent index seeks.
    fn group_projection(
        &self,
        arms: Vec<SelectBlock>,
        slot: usize,
        authorization: bool,
    ) -> Vec<SelectBlock> {
        let column = format!("t{slot}");
        let projected = |row: &SelectBlock| {
            let (value, _) = row.projection.iter().find(|(_, name)| *name == column)?;
            self.arena.column(self.arena.expr(value.clone()))
        };
        let mut groups = Vec::<(ProjectionKey, Vec<SelectBlock>)>::new();
        let mut result = Vec::new();
        for mut row in arms {
            let Some((alias, name)) = projected(&row) else {
                if authorization
                    && let [scan] = row.from.as_slice()
                    && matches!(scan.source, Source::Table(_))
                    && let Some(value) = row
                        .projection
                        .iter()
                        .find(|(_, name)| *name == column)
                        .map(|(value, _)| value)
                    && value.is_constant()
                {
                    let alias = scan.alias.clone();
                    let source = scan.source.clone();
                    if let Some((_, members)) = groups.iter_mut().find(|(key, rows)| {
                        key.source == source
                            && key.name.is_empty()
                            && rows[0].projection == row.projection
                    }) {
                        row.redirect(&alias, &members[0].from[0].alias, &self.arena);
                        row.from[0].alias.clone_from(&members[0].from[0].alias);
                        members.push(row);
                    } else {
                        groups.push((
                            ProjectionKey {
                                source,
                                name: String::new(),
                                lookup: None,
                            },
                            vec![row],
                        ));
                    }
                    continue;
                }
                result.push(row);
                continue;
            };
            let Some(scan) = row.from.iter().find(|j| j.alias == alias) else {
                result.push(row);
                continue;
            };
            let source = scan.source.clone();
            let physical = matches!(source, Source::Table(_)) && row.from[0].alias == alias;
            let reused = matches!(source, Source::Derived(id) if self.mapped_sources.contains(&id) && matches!(self.arena.relation(id), Query::Union { .. }));
            if !physical && !reused {
                result.push(row);
                continue;
            }
            for join in &mut row.from {
                row.tests.append(&mut join.on);
            }
            let lookup = row
                .tests
                .iter()
                .find_map(|test| lookup(test, &alias, &self.arena));
            if physical && lookup.is_none() && row.from.len() > 1 {
                result.push(row);
                continue;
            }
            let key = ProjectionKey {
                source,
                name,
                lookup: if physical { lookup } else { None },
            };
            if let Some((_, members)) = groups.iter_mut().find(|(k, _)| *k == key) {
                members.push(row);
            } else {
                groups.push((key, vec![row]));
            }
        }
        for (key, mut members) in groups {
            let physical = matches!(key.source, Source::Table(_));
            if key.name.is_empty() && members.len() > 1 {
                let mut common = SelectBlock {
                    projection: members[0].projection.clone(),
                    ..Default::default()
                };
                existence(&mut common, members, &self.arena);
                result.push(common);
                continue;
            }
            if physical {
                members = merge_probes(members, &self.arena, true);
            }
            if members.len() == 1
                || (physical && key.lookup.is_none())
                || (!authorization && physical)
            {
                result.extend(members);
                continue;
            }
            let name = projected(&members[0]).unwrap().0;
            let mut common = SelectBlock {
                projection: members[0].projection.clone(),
                ..Default::default()
            };
            common.join(key.source, name.clone());
            for row in &mut members {
                let local = projected(row).unwrap().0;
                row.from.retain(|j| j.alias != local);
                row.redirect(&local, &name, &self.arena);
            }
            for test in &members[0].tests {
                if lookup(test, &name, &self.arena).is_some()
                    && members.iter().all(|row| row.tests.contains(test))
                {
                    common.test(test.clone());
                }
            }
            for row in &mut members {
                row.tests.retain(|test| !common.tests.contains(test));
                row.projection.clear();
                row.project(Expr::Integer(1), "");
            }
            let unconditional = members
                .iter()
                .any(|row| row.from.is_empty() && row.tests.is_empty());
            let recursive = members.iter().any(|row| {
                row.from.iter().any(
                    |j| matches!(&j.source, Source::Table(t) if t.starts_with("verdict_walk_")),
                )
            });
            if unconditional && !recursive {
                result.push(common);
                continue;
            }
            if unconditional {
                common.test(Expr::Or(
                    self.arena.expressions(
                        members
                            .into_iter()
                            .map(|row| self.membership(row))
                            .collect(),
                    ),
                ));
            } else {
                existence(&mut common, members, &self.arena);
            }
            common.distinct = !authorization;
            result.push(common);
        }
        result
    }

    /// Repeatedly following a strict closure reaches the same fixed point
    /// as following its base edges when only one output position moves.
    fn contract_step(&self, rule: &Clause) -> Option<Clause> {
        let [first, second] = rule.joins.as_slice() else {
            return None;
        };
        let (prior, link, index) = if first.relation == rule.head.relation {
            (first, second, 1)
        } else {
            (second, first, 0)
        };
        let [new, old] = link.terms.as_slice() else {
            return None;
        };
        if prior.relation != rule.head.relation
            || link.relation == rule.head.relation
            || new == old
            || !rule.equalities.is_empty()
            || rule
                .literal_filters
                .iter()
                .any(|(term, _)| term == new || term == old)
            || rule.tests.iter().any(|test| match test {
                Test::Not(_) => true,
                Test::Compare(a, _, b) => [a, b].iter().any(|&t| t == new || t == old),
            })
        {
            return None;
        }
        let mut moving = false;
        for (head, previous) in rule.head.terms.iter().zip(&prior.terms) {
            head.variable()?;
            previous.variable()?;
            if head == previous {
                if head == new || head == old {
                    return None;
                }
            } else if moving || head != new || previous != old {
                return None;
            } else {
                moving = true;
            }
        }
        let closure = &self.program.definitions[&link.relation];
        let step = closure.linear_step()?;
        if !moving
            || closure.context
            || !closure.mappings.is_empty()
            || !closure.strict_closure(&step)
            || step.from != step.moving
            || step.rule.head.terms[0] == step.rule.head.terms[1]
            || closure.types != self.program.definitions[&step.edge].types
        {
            return None;
        }
        let mut contracted = rule.clone();
        contracted.joins[index].relation = step.edge;
        Some(contracted)
    }

    /// Lower mapped and stored rows before adding context or recursive steps.
    pub(super) fn base_arms(
        &mut self,
        id: &Relation,
        layout: &Layout,
        demand: &Demand,
        seed_demand: &Demand,
    ) -> Result<Vec<SelectBlock>, String> {
        let def = &self.program.definitions[id];
        let mut arms = Vec::new();
        for mapping in &def.mappings {
            if !mapping
                .types
                .iter()
                .zip(demand)
                .all(|(ty, d)| d.as_ref().is_none_or(|s| compatible(ty, s.ty())))
            {
                continue;
            }
            let (block, slots) = self.mapped(id, mapping)?;
            arms.push(self.finish(id, layout, block, slots, seed_demand, vec![]));
        }
        let name = if layout.member.is_some() {
            &id.0
        } else {
            predicate_name(id)
        };
        if def.declared
            && self.program.database.is_none()
            && def.mappings.is_empty()
            && self.store.is_none_or(|store| {
                store
                    .data()
                    .tables
                    .iter()
                    .any(|t| t.predicate.name == name && t.predicate.arity == id.1)
            })
        {
            let (block, slots) = self.split(id, def);
            arms.push(self.finish(id, layout, block, slots, seed_demand, vec![]));
        }
        Ok(arms)
    }

    /// Seed a forward walk from independent caller joins. A disjunction of
    /// probes retains every reachable key without multiplying seed rows.
    pub(super) fn restrict_seeds(
        &mut self,
        arms: &mut Vec<SelectBlock>,
        layout: &Layout,
        seeds: &[crate::clause::SeedJoin],
    ) -> Result<(), String> {
        if arms.is_empty() {
            return Ok(());
        }
        let alias = self.alias();
        let slots = layout.slots(&alias, &self.arena);
        let mut probes = vec![];
        for seed in seeds {
            let mut block = SelectBlock::default();
            let mut env = Env::new();
            for atom in &seed.joins {
                self.join_atom(atom, &mut block, &mut env)?;
            }
            for (pos, name) in &seed.keys {
                block.test(slots[*pos].eq(&env[name], &self.arena));
            }
            block.project(Expr::Integer(1), "");
            probes.push(Expr::Exists(self.arena.query(Query::Select(block))));
        }
        let mut block = SelectBlock::default();
        block.join(
            Source::Derived(self.arena.query(compound(
                arms.drain(..).map(Query::Select).collect(),
                true,
                &self.arena,
            ))),
            alias,
        );
        block.test(Expr::Or(self.arena.expressions(probes)));
        layout.project(&mut block, &slots, &self.arena);
        arms.push(block);
        Ok(())
    }

    /// A bound moving endpoint can walk back to the original grant rows.
    /// The grant itself is a valid zero-hop result for non-strict walks.
    pub(super) fn reverse_walk(
        &mut self,
        step: &crate::clause::LinearStep,
        demand: &Demand,
        layout: &Layout,
        name: &str,
        arms: &[SelectBlock],
    ) -> Result<Option<Node>, String> {
        let Some(key) = demand[step.moving].as_ref() else {
            return Ok(None);
        };
        if self
            .reverse_target(&self.program.definitions[&step.rule.head.relation], demand)
            .is_none()
            || key.value == Expr::Null
            || self.reverse.contains_key(&step.rule.head.relation)
            || arms.is_empty()
            || !concrete(key.ty())
            || layout.types[step.moving] != key.ty()
        {
            return Ok(None);
        }
        let native = if layout.uuid[step.moving] && !matches!(key.value, Expr::Native(..)) {
            Slot::typed(
                key.ty(),
                Expr::Native(self.arena.expr(key.value.clone()), "uuid".into()),
            )
        } else {
            key.clone()
        };
        let key = &native;
        let mut seed = SelectBlock::default();
        let value =
            if layout.pg && !layout.uuid[step.moving] && !matches!(key.ty(), "int" | "boolean") {
                key.value.clone().collate(&self.arena)
            } else {
                key.value.clone()
            };
        seed.project(value, "node");
        seed.test(key.value.clone().present(&self.arena));
        let edge = self.input(&step.edge)?;

        let path = self.alias();
        let node = if matches!(key.value, Expr::Native(..)) {
            Expr::Native(
                self.arena
                    .expr(Expr::NativeColumn(path.clone(), "node".into())),
                "uuid".into(),
            )
        } else {
            Expr::col(&path, "node")
        };
        let node = Slot::typed(key.ty(), node);
        let mut hop = SelectBlock::default();
        hop.join(Source::Table(name.into()), path);
        let (edge_slots, _, _) = self.scan(edge, &mut hop);
        hop.test(edge_slots[step.from].eq(&node, &self.arena));
        let mut next = edge_slots[1 - step.from].value.clone();
        if layout.pg && !matches!(key.value, Expr::Native(..)) && matches!(next, Expr::Native(..)) {
            next = Expr::Cast(self.arena.expr(next), Storage::Text);
        }
        if layout.pg && matches!(key.value, Expr::Native(..)) && !matches!(next, Expr::Native(..)) {
            next = Expr::Native(self.arena.expr(next), "uuid".into());
        }
        if !step.rule.literal_filters.is_empty() {
            let mut env = Env::new();
            for (term, bound) in step.rule.head.terms.iter().zip(demand) {
                if let (Term::Var(name), Some(bound)) = (term, bound) {
                    env.insert(name.clone(), bound.clone());
                }
            }
            self.conditions(&step.rule, &mut hop, &mut env)?;
        }
        hop.project(next, "node");
        self.ctes.push(CTE {
            name: name.into(),
            columns: vec!["node".into()],
            body: self.arena.query(compound(
                vec![Query::Select(seed), Query::Select(hop)],
                false,
                &self.arena,
            )),
        });
        let mut grants = SelectBlock::default();
        let alias = self.alias();
        let mut slots = layout.slots(&alias, &self.arena);
        grants.join(
            Source::Derived(self.arena.query(compound(
                arms.iter().cloned().map(Query::Select).collect(),
                true,
                &self.arena,
            ))),
            alias,
        );
        let path = self.alias();
        grants.join(Source::Table(name.into()), path.clone());
        grants.test(slots[step.moving].eq(
            &Slot::typed(
                key.ty(),
                if matches!(key.value, Expr::Native(..)) {
                    Expr::Native(
                        self.arena
                            .expr(Expr::NativeColumn(path.clone(), "node".into())),
                        "uuid".into(),
                    )
                } else {
                    Expr::col(&path, "node")
                },
            ),
            &self.arena,
        ));
        slots[step.moving] = key.clone();
        layout.project(&mut grants, &slots, &self.arena);
        grants.distinct = !self.bound_query();
        Ok(Some(self.arena.add(Tree::Scan(
            Source::Derived(self.arena.query(Query::Select(grants))),
            layout.clone(),
        ))))
    }

    pub(super) fn finish(
        &mut self,
        id: &Relation,
        layout: &Layout,
        mut block: SelectBlock,
        slots: Vec<Slot>,
        demand: &Demand,
        mut children: Vec<Expr>,
    ) -> SelectBlock {
        for (i, slot) in slots.iter().enumerate() {
            if let Some(bound) = &demand[i] {
                if bound.value == Expr::Null {
                    block.test(slot.restrict(bound.ty(), self.profile, &self.arena));
                } else if slot.value != Expr::Null {
                    block.test(slot.eq(bound, &self.arena));
                }
            }
        }
        layout.project(&mut block, &slots, &self.arena);
        if layout.inline || layout.walk.is_some() {
            children.push(proof_fact(id, &slots, &self.arena));
            let premises = Expr::JsonArray(self.arena.expressions(children));
            if layout.inline {
                block.project(premises, "premises");
            } else if let Some(walk) = &layout.walk {
                let mut edge = block.clone();
                let key = layout.reference(walk, &block.projection, &self.arena);
                edge.projection.clear();
                edge.project(key, "vertex");
                edge.project(premises, "premises");
                self.edges.push(Query::Select(edge));
                proof::strip_premises(&mut block, &self.arena);
            }
        }
        block
    }
}

impl Planner<'_> {
    /// A single branch can contribute its scans and predicates directly.
    /// Preserve the boundary for compounds, limits and correlated projections.
    fn scan(&mut self, input: Node, block: &mut SelectBlock) -> (Vec<Slot>, Option<Expr>, bool) {
        let (source, layout) = self.arena.scan(input);
        let shared = format!("s{}", input.0);
        let alias = if matches!(source, Source::Table(_))
            && !block.from.iter().any(|j| j.alias == shared)
            && !self
                .request
                .outer
                .values()
                .any(|(alias, _)| alias.eq_ignore_ascii_case(&shared))
        {
            shared
        } else {
            self.alias()
        };
        let mut slots = layout.slots(&alias, &self.arena);
        let mut premises = layout
            .inline
            .then(|| Expr::Premises(self.arena.expr(Expr::col(&alias, "premises"))));
        if let Source::Derived(query) = &source {
            if let Query::Select(mut branch) = self.arena.relation(*query) {
                if self.program.database.is_some() && self.request.mode != Mode::Proof {
                    for join in &mut branch.from {
                        branch.tests.append(&mut join.on);
                    }
                }
                if layout.walk.is_none()
                    && !branch.tests.contains(&Expr::False)
                    && !branch.distinct
                    && branch.limit.is_none()
                    && block
                        .from
                        .iter()
                        .all(|existing| branch.from.iter().all(|next| next.alias != existing.alias))
                {
                    let value = |name: &str| {
                        branch
                            .projection
                            .iter()
                            .find(|(_, column)| column == name)
                            .map(|(expr, _)| expr.clone())
                    };
                    for (i, slot) in slots.iter_mut().enumerate() {
                        if let Some(expr) = value(&format!("t{i}")) {
                            slot.value = expr;
                        }
                        if let Some(tag) = value(&format!("k{i}")) {
                            slot.tag = tag;
                        }
                    }
                    if layout.inline {
                        premises = value("premises");
                    }
                    block.from.extend(branch.from);
                    for test in branch.tests {
                        block.test(test);
                    }
                    return (slots, premises, false);
                }
            }
        }
        block.join(source, alias);
        if let Some(walk) = &layout.walk {
            let mut key = SelectBlock::default();
            layout.project(&mut key, &slots, &self.arena);
            premises = Some(layout.reference(walk, &key.projection, &self.arena));
        }
        (slots, premises, layout.walk.is_some())
    }

    pub(super) fn join_atom(
        &mut self,
        atom: &Atom,
        block: &mut SelectBlock,
        env: &mut Env,
    ) -> Result<Option<Expr>, String> {
        let input = self.atom_input(atom)?;
        self.bind_atom(atom, input, block, env)
    }

    /// A bound query tests the seeds and one step from the invariant walk.
    fn bound_walk(&mut self, id: &Relation, args: &Demand) -> Result<Node, String> {
        let def = &self.program.definitions[id];
        if let Some(step) = def.linear_step() {
            let mut demand = args.clone();
            demand[step.moving] = None;
            self.demands.insert(id.clone(), demand);
        }
        let walk = self.input(id)?;
        let (_, layout) = self.arena.scan(walk);
        let mut branches = Vec::new();
        for clause in &def.clauses {
            for (block, slots, children) in self.lower(clause, args)? {
                let row = self.finish(id, &layout, block, slots, args, children);
                branches.push(Query::Select(row));
            }
        }
        let union = compound(branches, true, &self.arena);
        Ok(self
            .arena
            .add(Tree::Scan(Source::Derived(self.arena.query(union)), layout)))
    }

    fn call_demand(&mut self, atom: &Atom, env: &Env) -> Result<Demand, String> {
        atom.terms
            .iter()
            .map(|term| match term {
                Term::Wildcard => Ok(None),
                Term::Var(name) if !env.contains_key(name) => Ok(None),
                _ => self.term(term, env).map(Some),
            })
            .collect()
    }

    fn atom_input(&mut self, atom: &Atom) -> Result<Node, String> {
        let specialize = self.program.definitions[&atom.relation]
            .clauses
            .iter()
            .any(|c| {
                c.unbound
                    .iter()
                    .any(|&i| matches!(atom.terms[i], Term::Literal(..)))
            })
            && !self.program.definitions[&atom.relation]
                .clauses
                .iter()
                .any(|c| c.recursive);
        let recursive_call = self.visiting.contains(&atom.relation)
            && self.program.definitions[&atom.relation]
                .clauses
                .iter()
                .any(|c| c.recursive && crate::clause::compatible(atom, &c.head));
        let input = if recursive_call && !self.inputs.contains_key(&atom.relation) {
            let saved = self.demands.remove(&atom.relation);
            self.visiting.remove(&atom.relation);
            let inner = self.input(&atom.relation)?;
            self.visiting.insert(atom.relation.clone());
            if let Some(d) = saved {
                self.demands.insert(atom.relation.clone(), d);
            }
            inner
        } else if specialize
            || (self.visiting.contains(&atom.relation) && !self.inputs.contains_key(&atom.relation))
        {
            let demand = atom
                .terms
                .iter()
                .zip(&atom.types)
                .map(|(term, ty)| match term {
                    Term::Literal(ty, value) => literal(ty, value).ok(),
                    _ if !ty.is_empty() => Some(Slot::typed(ty, Expr::Null)),
                    _ => None,
                })
                .collect();
            self.relation(&atom.relation, demand, Some(atom))?
        } else {
            self.input(&atom.relation)?
        };
        Ok(input)
    }

    pub(super) fn bind_atom(
        &mut self,
        atom: &Atom,
        input: Node,
        block: &mut SelectBlock,
        env: &mut Env,
    ) -> Result<Option<Expr>, String> {
        let (slots, premises, _) = self.scan(input, block);
        for (i, term) in atom.terms.iter().enumerate() {
            let slot = &slots[i];
            block.test(slot.restrict(&atom.types[i], self.profile, &self.arena));
            match term {
                Term::Wildcard => (),
                Term::Var(name) if !env.contains_key(name) => {
                    env.insert(name.clone(), slot.clone());
                }
                _ => {
                    let mut rhs = self.term(term, env)?;
                    if self.profile.array_scans
                        && slot.ty().is_empty()
                        && matches!(rhs.ty(), "int" | "boolean")
                    {
                        rhs.value = Expr::Cast(self.arena.expr(rhs.value), Storage::Text);
                    }
                    block.test(slot.eq(&rhs, &self.arena))
                }
            }
        }
        if self.denial {
            return Ok(None);
        }
        Ok(premises)
    }
    /// Bind fixed inputs first, then grow the row from the best available premise.
    pub(super) fn lower(&mut self, clause: &Clause, demand: &Demand) -> Result<Vec<Arm>, String> {
        let mut block = SelectBlock::default();
        let mut env = Env::new();
        let mapped = self.program.database.is_some() && self.request.mode != Mode::Proof;
        let decision = (if mapped {
            self.request.predicate == "authorize"
        } else {
            self.request.mode == Mode::Check
        }) && !clause.recursive;
        let expand = mapped && !clause.recursive;
        for (i, term) in clause.head.terms.iter().enumerate() {
            if !decision && !expand && !clause.unbound.contains(&i) {
                continue;
            }
            if let (Term::Var(name), Some(slot)) = (term, &demand[i]) {
                if slot.value != Expr::Null && (mapped || slot.actions.is_none()) {
                    if let Some(previous) = env.insert(name.clone(), slot.clone()) {
                        block.test(previous.eq(slot, &self.arena));
                    }
                }
            }
        }
        let mut children = vec![];
        if self.request.mode == Mode::Proof
            && (!clause.tests.is_empty() || !clause.literal_filters.is_empty())
        {
            children.push(Expr::Null);
        }
        let mut pending = clause.joins.iter().collect::<Vec<_>>();
        let mut bindings = vec![(block, env)];
        while !pending.is_empty() && !bindings.is_empty() {
            let env = &bindings[0].1;
            let mut best = 0;
            if (decision || mapped) && clause.joins.len() > 1 {
                let mut score = 0;
                for (i, atom) in pending.iter().enumerate() {
                    let def = &self.program.definitions[&atom.relation];
                    let recursive = def.clauses.iter().any(|rule| rule.recursive);
                    let facts = def
                        .clauses
                        .first()
                        .is_some_and(|rule| rule.joins.is_empty());
                    let known = atom
                        .terms
                        .iter()
                        .filter(|term| match term {
                            Term::Literal(..) | Term::Global(_) => true,
                            Term::Var(name) => env.contains_key(name),
                            _ => false,
                        })
                        .count();
                    let rank = if decision && def.clauses.len() > 1 && !recursive {
                        usize::from(!facts)
                    } else {
                        known + usize::from(decision) * 2 + if facts { 10 } else { 0 }
                    };
                    if rank > score {
                        best = i;
                        score = rank;
                    }
                }
            }
            let atom = if mapped {
                pending.swap_remove(best)
            } else {
                pending.remove(best)
            };
            let mut next = Vec::new();
            for (mut block, mut env) in bindings {
                if self.request.mode != Mode::Proof
                    && !clause.recursive
                    && (!mapped || decision)
                    && self.guard(atom, &mut block, &env)?
                {
                    next.push((block, env));
                    continue;
                }
                let def = &self.program.definitions[&atom.relation];
                if expand
                    && def.clauses.is_empty()
                    && !def.declared
                    && !def.context
                    && def.mappings.is_empty()
                {
                    continue;
                }
                let input = if expand
                    && !decision
                    && self
                        .request
                        .args
                        .iter()
                        .all(|a| matches!(a, Argument::Bound(_)))
                    && def.clauses.iter().any(|r| r.recursive)
                    && atom
                        .terms
                        .iter()
                        .all(|t| t.variable().is_none_or(|name| env.contains_key(name)))
                {
                    let args = self.call_demand(atom, &env)?;
                    if args.iter().flatten().any(|s| {
                        self.arena
                            .column(self.arena.expr(s.value.clone()))
                            .is_some()
                    }) {
                        self.atom_input(atom)?
                    } else if self.reverse_target(def, &args).is_some()
                        || def
                            .linear_step()
                            .is_some_and(|step| def.strict_closure(&step))
                    {
                        self.demands.insert(atom.relation.clone(), args);
                        self.input(&atom.relation)?
                    } else {
                        self.bound_walk(&atom.relation, &args)?
                    }
                } else if expand
                    && !def.clauses.iter().any(|r| r.recursive)
                    && (!def.clauses.is_empty() || (def.mappings.len() == 1 && !def.context))
                {
                    let args = self.call_demand(atom, &env)?;
                    self.relation(&atom.relation, args, Some(atom))?
                } else {
                    self.atom_input(atom)?
                };
                let (source, layout) = self.arena.scan(input);
                if expand
                    && let Source::Derived(query) = source
                    && let Query::Union { arms, .. } = self.arena.relation(query)
                    && !self.program.definitions[&atom.relation].clauses.is_empty()
                {
                    for arm in arms {
                        let mut branch = block.clone();
                        let mut vars = env.clone();
                        let scan = self
                            .arena
                            .add(Tree::Scan(Source::Derived(arm), layout.clone()));
                        self.bind_atom(atom, scan, &mut branch, &mut vars)?;
                        if !branch.tests.contains(&Expr::False) {
                            next.push((branch, vars));
                        }
                    }
                } else {
                    children.extend(self.bind_atom(atom, input, &mut block, &mut env)?);
                    next.push((block, env));
                }
            }
            bindings = next;
        }
        let mut rows = Vec::new();
        for (mut block, mut env) in bindings {
            self.conditions(clause, &mut block, &mut env)?;
            let mut slots = vec![];
            for (i, term) in clause.head.terms.iter().enumerate() {
                let slot = if clause.unbound.contains(&i) {
                    demand[i]
                        .clone()
                        .unwrap_or_else(|| Slot::typed(&clause.head.types[i], Expr::Null))
                } else {
                    self.term(term, &env)?
                };
                block.test(slot.restrict(&clause.head.types[i], self.profile, &self.arena));
                slots.push(slot);
            }
            if mapped {
                for (slot, bound) in slots.iter().zip(demand) {
                    if let Some(bound) = bound
                        && bound.value != Expr::Null
                        && slot.value != Expr::Null
                    {
                        block.test(slot.eq(bound, &self.arena));
                    }
                }
                if block.tests.contains(&Expr::False) {
                    continue;
                }
            }
            let mut proof = children.clone();
            if self.request.mode == Mode::Proof {
                for item in &clause.evidence {
                    let source = &item.source;
                    let mut metadata = serde_json::json!({"id":source.id,"rule":source.rule});
                    if let Some(label) = &source.label {
                        metadata["label"] = label.clone().into();
                    }
                    if let Some(rationale) = &source.rationale {
                        metadata["rationale"] = rationale.clone().into();
                    }
                    let mut parts =
                        vec![Expr::Text(String::new()), Expr::Text(metadata.to_string())];
                    if let Some(atom) = &item.fact {
                        let fields = atom
                            .terms
                            .iter()
                            .map(|term| self.term(term, &env))
                            .collect::<Result<Vec<_>, _>>()?;
                        parts.push(proof_fact(&atom.relation, &fields, &self.arena));
                    }
                    proof.push(Expr::JsonArray(self.arena.expressions(parts)));
                }
            }
            rows.push((block, slots, proof));
        }
        if decision
            && rows.len() > 1
            && demand
                .iter()
                .all(|s| s.as_ref().is_some_and(|s| s.value != Expr::Null))
        {
            let mut common = SelectBlock::default();
            existence(
                &mut common,
                rows.into_iter().map(|row| row.0).collect(),
                &self.arena,
            );
            return Ok(vec![(
                common,
                demand.iter().flatten().cloned().collect(),
                vec![],
            )]);
        }
        Ok(rows)
    }
    /// Apply rule bindings and guards to an environment supplied by the joins.
    pub(super) fn conditions(
        &mut self,
        clause: &Clause,
        block: &mut SelectBlock,
        env: &mut Env,
    ) -> Result<(), String> {
        for (name, term) in &clause.equalities {
            let value = self.term(term, env)?;
            env.insert(name.clone(), value);
        }
        for test in &clause.tests {
            match test {
                Test::Not(atom) => {
                    let mut anti = SelectBlock::default();
                    self.join_atom(atom, &mut anti, &mut env.clone())?;
                    self.exclude(block, anti);
                }
                Test::Compare(left, op, right) => {
                    let l = self.term(left, env)?;
                    let r = self.term(right, env)?;
                    let cmp = comparison(op)?;
                    let expr = match cmp {
                        Comparison::Eq => l.eq(&r, &self.arena),
                        Comparison::Ne => self.inequality(&l, &r),
                        _ if !compatible(l.ty(), r.ty()) => Expr::False,
                        _ => {
                            // Dynamic columns may carry identity tags alongside primitives.
                            block.test(l.restrict("primitive", self.profile, &self.arena));
                            block.test(r.restrict("primitive", self.profile, &self.arena));
                            let value = if l.ty() != "int" && l.ty() != "boolean" {
                                l.value.collate(&self.arena)
                            } else {
                                l.value
                            };
                            let test = value.compare(cmp, r.value, &self.arena);
                            if l.tag == r.tag {
                                test
                            } else {
                                Expr::And(
                                    self.arena
                                        .expressions(vec![l.tag.eq(r.tag, &self.arena), test]),
                                )
                            }
                        }
                    };
                    block.test(expr);
                }
            }
        }
        for (term, values) in &clause.literal_filters {
            let slot = self.term(term, env)?;
            let mut options = BTreeMap::<String, Vec<Expr>>::new();
            for v in values {
                let v = self.term(v, env)?;
                if compatible(slot.ty(), v.ty()) {
                    options.entry(v.ty().into()).or_default().push(v.value);
                }
            }
            let mut arms = vec![];
            for (ty, values) in options {
                let expr = Expr::In(
                    self.arena.expr(slot.value.clone()),
                    self.arena.expressions(values),
                );
                let guard = slot.restrict(&ty, self.profile, &self.arena);
                arms.push(if guard == Expr::True {
                    expr
                } else {
                    Expr::And(self.arena.expressions(vec![guard, expr]))
                });
            }
            block.test(match arms.len() {
                0 => Expr::False,
                1 => arms.pop().unwrap(),
                _ => Expr::Or(self.arena.expressions(arms)),
            });
        }
        Ok(())
    }
    /// Negate each alternative separately so a denial can stop at the first match.
    fn exclude(&self, block: &mut SelectBlock, mut anti: SelectBlock) {
        anti.project(Expr::Integer(1), "");
        if let Some(Join {
            source: Source::Derived(query),
            ..
        }) = anti.from.first()
        {
            if let Query::Union { arms, .. } = self.arena.relation(*query) {
                for arm in arms {
                    let mut probe = anti.clone();
                    probe.from[0].source = Source::Derived(arm);
                    block.test(
                        Expr::Exists(self.arena.query(Query::Select(probe))).negate(&self.arena),
                    );
                }
                return;
            }
        }
        block.test(Expr::Exists(self.arena.query(Query::Select(anti))).negate(&self.arena));
    }

    /// Distribute a bounded positive union under EXISTS; anti-joins remain
    /// whole probes so a match in any denied arm still overrides every grant.
    pub(super) fn membership(&self, block: SelectBlock) -> Expr {
        if block.from.is_empty() && block.tests.is_empty() {
            return Expr::True;
        }
        if block.from.is_empty() && block.tests.len() == 1 {
            return block.tests.into_iter().next().unwrap();
        }
        if block.tests.iter().any(|test| matches!(test, Expr::Not(_))) {
            return Expr::Exists(self.arena.query(Query::Select(block)));
        }
        if let Some(Join {
            source: Source::Derived(query),
            ..
        }) = block.from.first()
        {
            if !self.mapped_sources.contains(query)
                && let Query::Union { all: true, arms } = self.arena.relation(*query)
                && arms.len() <= self.profile.max_storage_variants
            {
                return Expr::Or(
                    self.arena.expressions(
                        arms.iter()
                            .map(|q| {
                                let mut arm = block.clone();
                                arm.from[0].source = Source::Derived(*q);
                                Expr::Exists(self.arena.query(Query::Select(arm)))
                            })
                            .collect(),
                    ),
                );
            }
        }
        Expr::Exists(self.arena.query(Query::Select(block)))
    }

    /// A fully bound general query yields an empty tuple on success.
    fn bound_query(&self) -> bool {
        self.request.mode != Mode::Proof
            && self.request.predicate != "authorize"
            && self
                .request
                .args
                .iter()
                .all(|arg| matches!(arg, Argument::Bound(_)))
    }

    pub(super) fn root(
        &mut self,
        id: &Relation,
        deny: Option<&Relation>,
        args: &Demand,
    ) -> Result<(Query, Vec<String>), String> {
        let input = self.input(id)?;
        let (source, layout) = self.arena.scan(input);
        if self.bound_query() && self.request.mode == Mode::Bindings {
            let (Query::Select(probe), columns) = self.root_branch(id, deny, args, input, false)?
            else {
                unreachable!()
            };
            let mut result = SelectBlock::default();
            result.project(Expr::Integer(1), "v0");
            result.test(self.membership(probe));
            return Ok((Query::Select(result), columns));
        }
        if self.program.database.is_some()
            && self.request.mode != Mode::Proof
            && let Source::Derived(query) = source
            && let Query::Union { arms, .. } = self.arena.relation(query)
        {
            let mut branches = Vec::new();
            let mut columns = Vec::new();
            for arm in arms {
                let scan = self
                    .arena
                    .add(Tree::Scan(Source::Derived(arm), layout.clone()));
                let (branch, types) = self.root_branch(id, None, args, scan, true)?;
                columns = types;
                branches.push(branch);
            }
            if self.request.mode == Mode::Check && self.request.predicate != "authorize" {
                let mut block = SelectBlock::default();
                block.project(
                    Expr::Exists(self.arena.query(compound(branches, false, &self.arena))),
                    "",
                );
                return Ok((Query::Select(block), columns));
            }
            if self.request.mode == Mode::Check {
                let mut block = SelectBlock::default();
                let tests = branches
                    .into_iter()
                    .map(|q| match q {
                        Query::Select(row) => row.projection[0].0.clone(),
                        _ => unreachable!(),
                    })
                    .collect();
                block.test(Expr::Or(self.arena.expressions(tests)));
                if let Some(deny) = deny {
                    let slots = args
                        .iter()
                        .map(|arg| arg.clone().unwrap_or_else(|| Slot::typed("", Expr::Null)))
                        .collect::<Vec<_>>();
                    self.deny(&mut block, deny, &slots)?;
                }
                block.project(Expr::Integer(1), "");
                let mut result = SelectBlock::default();
                result.project(self.membership(block), "");
                return Ok((Query::Select(result), columns));
            }
            let body = compound(branches, false, &self.arena);
            if let Some(deny) = deny {
                let mut block = SelectBlock::default();
                let alias = self.alias();
                block.join(Source::Derived(self.arena.query(body)), alias.clone());
                let mut slots = layout.slots(&alias, &self.arena);
                for (slot, arg) in slots.iter_mut().zip(args) {
                    if let Some(arg) = arg {
                        *slot = arg.clone();
                    }
                }
                self.deny(&mut block, deny, &slots)?;
                block.project(slots[2].value.clone(), "t2");
                block.distinct = true;
                return Ok((Query::Select(block), columns));
            }
            return Ok((body, columns));
        }
        self.root_branch(id, deny, args, input, false)
    }

    fn deny(
        &mut self,
        block: &mut SelectBlock,
        deny: &Relation,
        slots: &[Slot],
    ) -> Result<(), String> {
        self.denial = true;
        let input = self.input(deny)?;
        self.denial = false;
        let alias = self.alias();
        let mut anti = SelectBlock::default();
        let (source, layout) = self.arena.scan(input);
        anti.join(source, alias.clone());
        for (i, slot) in layout.slots(&alias, &self.arena).iter().enumerate() {
            let test = slot.eq(&slots[i], &self.arena);
            anti.test(Expr::Or(self.arena.expressions(vec![
                Expr::IsNull(self.arena.expr(slot.value.clone())),
                test,
            ])));
        }
        if self.program.database.is_some() && self.request.mode == Mode::Bindings {
            anti.project(Expr::Integer(1), "");
            block.test(Expr::Exists(self.arena.query(Query::Select(anti))).negate(&self.arena));
        } else {
            self.exclude(block, anti);
        }
        Ok(())
    }

    fn root_branch(
        &mut self,
        id: &Relation,
        deny: Option<&Relation>,
        args: &Demand,
        input: Node,
        compound_arm: bool,
    ) -> Result<(Query, Vec<String>), String> {
        let mut block = SelectBlock::default();
        let (slots, premises, walk) = self.scan(input, &mut block);
        let mut columns = vec![];
        for (i, slot) in slots.iter().enumerate() {
            if let Some(bound) = &args[i] {
                if matches!(self.request.args[i], Argument::Outer(_)) {
                    block.test(bound.value.clone().present(&self.arena));
                    if self.program.definitions[id]
                        .clauses
                        .iter()
                        .any(|c| c.unbound.contains(&i))
                    {
                        block.test(Expr::Or(self.arena.expressions(vec![
                            Expr::And(self.arena.expressions(vec![
                                Expr::IsNull(self.arena.expr(slot.value.clone())),
                                slot.restrict(bound.ty(), self.profile, &self.arena),
                            ])),
                            slot.eq(bound, &self.arena),
                        ])));
                    } else {
                        block.test(slot.eq(bound, &self.arena));
                    }
                } else {
                    block.test(slot.eq(bound, &self.arena));
                }
            }
            if let Argument::Free(ty) = &self.request.args[i] {
                let ty = if ty == "bool" { "boolean" } else { ty.as_str() };
                block.test(slot.restrict(ty, self.profile, &self.arena));
                if !self.request.candidates.is_empty() {
                    if self.profile.array_scans {
                        let candidate = self.bind(Origin::Candidates, ty);
                        let alias = self.alias();
                        block.join(Source::Unnest(vec![candidate.value]), alias.clone());
                        let value = Expr::col(&alias, "c0");
                        let value = if self.uuid_type(ty) {
                            Expr::Native(
                                self.arena
                                    .expr(Expr::Cast(self.arena.expr(value), Storage::Text)),
                                "uuid".into(),
                            )
                        } else {
                            value
                        };
                        block.test(slot.eq(&Slot::typed(ty, value), &self.arena));
                    } else {
                        let mut candidates = vec![];
                        for (j, value) in self.request.candidates.iter().enumerate() {
                            let candidate = self.bind(Origin::Candidate(j), value.type_name());
                            candidates.push(slot.eq(&candidate, &self.arena));
                        }
                        block.test(Expr::Or(self.arena.expressions(candidates)));
                    }
                }
                if self.request.mode == Mode::Bindings {
                    if self.request.equalities.iter().any(|(_, right)| *right == i) {
                        continue;
                    }
                    let ty = if !concrete(ty) {
                        slot.ty().to_owned()
                    } else {
                        ty.to_owned()
                    };
                    if ty.is_empty() {
                        block.project(slot.tag.clone(), &format!("k{i}"));
                    }
                    let mut value = slot.value.clone();
                    if self.uuid_type(&ty) && !matches!(value, Expr::Native(..)) {
                        value = Expr::Native(self.arena.expr(value), "uuid".into());
                    }
                    block.project(value, &format!("t{i}"));
                    columns.push(ty);
                }
            }
        }
        for &(left, right) in &self.request.equalities {
            let a = slots.get(left).ok_or("Invalid binding equality")?;
            let b = slots.get(right).ok_or("Invalid binding equality")?;
            block.test(a.eq(b, &self.arena));
        }
        if let Some(deny) = deny {
            self.deny(&mut block, deny, &slots)?;
        }
        if let Some(premises) = premises {
            block.project(Expr::Null, "vertex");
            let value = match premises {
                Expr::Premises(inner) => self.arena.scalar(inner),
                Expr::Reference(..) => Expr::JsonArray(self.arena.expressions(vec![premises])),
                other => other,
            };
            let value =
                if self.request.predicate == "authorize" && !self.program.invariants.is_empty() {
                    Expr::JsonArray(self.arena.expressions(vec![
                        Expr::Premises(self.arena.expr(value)),
                        proof_fact(&("authorize".into(), slots.len()), &slots, &self.arena),
                    ]))
                } else {
                    value
                };
            block.project(value, "premises");
        }
        if block.projection.is_empty() {
            block.project(Expr::Integer(1), "");
        }
        match self.request.mode {
            Mode::Check if compound_arm && self.request.predicate != "authorize" => {}
            Mode::Check => {
                let membership = self.membership(block);
                return Ok((
                    Query::Select(SelectBlock {
                        projection: vec![(membership, String::new())],
                        ..Default::default()
                    }),
                    columns,
                ));
            }
            Mode::Bindings => {
                block.distinct = self.request.predicate == "authorize"
                    || !self.request.candidates.is_empty()
                    || (self.program.database.is_some()
                        && (!self.program.invariants.is_empty()
                            || self.program.definitions[id].clauses.iter().any(|c| {
                                c.joins.iter().any(|a| {
                                    self.program.definitions[&a.relation]
                                        .mappings
                                        .iter()
                                        .any(|m| !m.primary_key.is_empty())
                                })
                            }))
                        && !invariant::unique_projection(self.program, id, self.request))
            }
            Mode::Proof => {
                if walk {
                    block.limit = Some(1);
                }
            }
        }
        Ok((Query::Select(block), columns))
    }
}

#[derive(PartialEq)]
struct ProjectionKey {
    source: Source,
    name: String,
    lookup: Option<(String, Node)>,
}

/// Identify a parameter lookup independently of the generated scan alias.
fn lookup(test: &Expr, alias: &str, arena: &Arena) -> Option<(String, Node)> {
    let Expr::Compare(left, Comparison::Eq, right) = test else {
        return None;
    };
    let (owner, column) = arena.column(*left)?;
    if owner != alias {
        return None;
    }
    let mut value = arena.scalar(*right);
    while let Expr::Native(inner, _) | Expr::Collate(inner) = value {
        value = arena.scalar(inner);
    }
    matches!(value, Expr::Bind(_) | Expr::TypedBind(..)).then_some((column, *right))
}

/// Match sibling probes after renaming only their local table alias.
/// Correlated columns, casts and every other predicate must agree.
fn merge_probes(rows: Vec<SelectBlock>, arena: &Arena, projected: bool) -> Vec<SelectBlock> {
    let mut pending = rows.into_iter().map(Some).collect::<Vec<_>>();
    let mut result = Vec::new();
    for i in 0..pending.len() {
        let Some(mut row) = pending[i].take() else {
            continue;
        };
        let [scan] = row.from.as_slice() else {
            result.push(row);
            continue;
        };
        if !matches!(scan.source, Source::Table(_)) || !scan.on.is_empty() {
            result.push(row);
            continue;
        }
        let mut difference = None;
        let mut values = Vec::new();
        for candidate in &mut pending[i + 1..] {
            let Some(other) = candidate else { continue };
            let [other_scan] = other.from.as_slice() else {
                continue;
            };
            if scan.source != other_scan.source
                || !other_scan.on.is_empty()
                || row.tests.len() != other.tests.len()
            {
                continue;
            }
            let mut normalized = other.clone();
            normalized.redirect(&other_scan.alias, &scan.alias, arena);
            if projected && row.projection != normalized.projection {
                continue;
            }
            let mut changes = row
                .tests
                .iter()
                .zip(&normalized.tests)
                .enumerate()
                .filter(|(_, (a, b))| a != b);
            let Some((
                slot,
                (
                    Expr::Compare(col, Comparison::Eq, first),
                    Expr::Compare(other_col, Comparison::Eq, next),
                ),
            )) = changes.next()
            else {
                continue;
            };
            if changes.next().is_some()
                || col != other_col
                || difference.is_some_and(|d| d != slot)
                || !arena
                    .column(*col)
                    .is_some_and(|(alias, _)| alias == scan.alias)
                || !matches!(
                    arena.scalar(*first),
                    Expr::Text(_) | Expr::Boolean(_) | Expr::Integer(_)
                )
                || std::mem::discriminant(&arena.scalar(*first))
                    != std::mem::discriminant(&arena.scalar(*next))
            {
                continue;
            }
            if values.is_empty() {
                values.push(*first);
            }
            if !values.contains(next) {
                values.push(*next);
            }
            difference = Some(slot);
            *candidate = None;
        }
        if let Some(slot) = difference
            && let Expr::Compare(col, _, _) = row.tests[slot]
        {
            row.tests[slot] = Expr::In(col, values);
            row.distinct |= projected;
        }
        result.push(row);
    }
    result
}

/// Factor a bound decision before rendering. Only identical scans and
/// predicates can move outside the disjunction. Each residual branch
/// retains its own local aliases, including correlated references.
fn existence(common: &mut SelectBlock, rows: Vec<SelectBlock>, arena: &Arena) {
    let first = &rows[0];
    common.from.extend(
        first
            .from
            .iter()
            .filter(|scan| rows.iter().all(|row| row.from.contains(scan)))
            .cloned(),
    );
    common.tests.extend(
        first
            .tests
            .iter()
            .filter(|test| rows.iter().all(|row| row.tests.contains(test)))
            .cloned(),
    );
    let mut groups: Vec<(Option<Expr>, Vec<SelectBlock>)> = Vec::new();
    let mut residual = rows;
    for row in &mut residual {
        row.from.retain(|scan| !common.from.contains(scan));
        row.tests.retain(|test| !common.tests.contains(test));
    }
    let probe = |expr: &Expr| {
        let Expr::Not(id) = expr else { return None };
        let Expr::Exists(query) = arena.scalar(*id) else {
            return None;
        };
        let Query::Select(mut row) = arena.relation(query) else {
            return None;
        };
        if row.from.len() != 1 {
            return None;
        }
        let name = row.from[0].alias.clone();
        row.from[0].alias.clear();
        row.redirect(&name, "", arena);
        Some(row)
    };
    let mut negatives = Vec::<(SelectBlock, usize)>::new();
    for row in &residual {
        for test in &row.tests {
            if let Some(probe) = probe(test) {
                if let Some((_, count)) = negatives.iter_mut().find(|(key, _)| *key == probe) {
                    *count += 1;
                } else {
                    negatives.push((probe, 1));
                }
            }
        }
    }
    let mut guards = Vec::<(SelectBlock, Expr)>::new();
    for mut row in merge_probes(residual, arena, false) {
        let mut shared = Vec::new();
        row.tests.retain(|test| {
            let Some(key) = probe(test) else { return true };
            if !negatives
                .iter()
                .any(|(other, count)| *count > 1 && *other == key)
            {
                return true;
            }
            let guard = if let Some((_, guard)) = guards.iter().find(|(other, _)| *other == key) {
                guard.clone()
            } else {
                guards.push((key, test.clone()));
                test.clone()
            };
            if !shared.contains(&guard) {
                shared.push(guard);
            }
            false
        });
        let guard = match shared.len() {
            0 => row
                .tests
                .iter()
                .rposition(|test| {
                    matches!(test, Expr::Exists(_))
                        || (row.from.is_empty() && matches!(test, Expr::Or(_)))
                })
                .map(|i| row.tests.remove(i)),
            1 => shared.pop(),
            _ => Some(Expr::And(arena.expressions(shared))),
        };
        if let Some((_, group)) = groups.iter_mut().find(|(key, _)| *key == guard) {
            group.push(row);
        } else {
            groups.push((guard, vec![row]));
        }
    }
    let mut alternatives = Vec::new();
    for (guard, mut rows) in groups {
        let mut terms = Vec::new();
        rows = merge_probes(rows, arena, false);
        let recursive = rows.iter().any(|row| {
            row.from
                .iter()
                .any(|j| matches!(&j.source, Source::Table(t) if t.starts_with("verdict_walk_")))
        });
        for row in &mut rows {
            let condition = if !row.from.is_empty() {
                row.projection.clear();
                row.project(Expr::Integer(1), "");
                Expr::Exists(arena.query(Query::Select(std::mem::take(row))))
            } else if row.tests.is_empty() {
                Expr::True
            } else if row.tests.len() == 1 {
                row.tests.pop().unwrap()
            } else {
                Expr::And(arena.expressions(std::mem::take(&mut row.tests)))
            };
            if !terms.contains(&condition) {
                terms.push(condition);
            }
        }
        let condition = if terms.contains(&Expr::True) && !recursive {
            Expr::True
        } else if terms.len() == 1 {
            terms.pop().unwrap()
        } else {
            Expr::Or(arena.expressions(terms))
        };
        alternatives.push(match guard {
            None => condition,
            Some(guard) if condition == Expr::True => guard,
            Some(guard) => Expr::And(arena.expressions(vec![guard, condition])),
        });
    }
    if alternatives.contains(&Expr::True) {
        return;
    }
    if alternatives.len() == 1 {
        common.test(alternatives.pop().unwrap());
    } else {
        common.test(Expr::Or(arena.expressions(alternatives)));
    }
}

/// Factor already lowered rows by scan identity. Literal outputs can
/// share a driver by joining a finite domain and testing each alternative
/// against its own literal and residual predicates.
fn factor(arms: Vec<SelectBlock>, arena: &Arena, alias: &str) -> Vec<SelectBlock> {
    let mut groups = Vec::<Vec<SelectBlock>>::new();
    for row in arms {
        if let Some(group) = groups.iter_mut().find(|group| {
            let first = &group[0];
            row.from.iter().any(|scan| first.from.contains(scan))
                && row.projection.len() == first.projection.len()
                && row
                    .projection
                    .iter()
                    .zip(&first.projection)
                    .all(|((a, _), (b, _))| {
                        a == b || matches!((a, b), (Expr::Text(_), Expr::Text(_)))
                    })
        }) {
            group.push(row);
        } else {
            groups.push(vec![row]);
        }
    }
    groups
        .into_iter()
        .map(|mut group| {
            if group.len() == 1 {
                return group.pop().unwrap();
            }
            let mut common = SelectBlock {
                projection: group[0].projection.clone(),
                ..Default::default()
            };
            let positions = common
                .projection
                .iter()
                .enumerate()
                .filter_map(|(i, (value, _))| {
                    group
                        .iter()
                        .any(|row| row.projection[i].0 != *value)
                        .then_some(i)
                })
                .collect::<Vec<_>>();
            if !positions.is_empty() {
                let mut values = Vec::new();
                for row in &mut group {
                    let tuple = positions
                        .iter()
                        .map(|&i| row.projection[i].0.clone())
                        .collect::<Vec<_>>();
                    if !values.contains(&tuple) {
                        values.push(tuple.clone());
                    }
                    for (j, value) in tuple.into_iter().enumerate() {
                        let col = Expr::col(alias, &format!("column{}", j + 1));
                        row.test(col.clone().eq(value, arena));
                        common.projection[positions[j]].0 = col;
                    }
                }
                common.join(
                    Source::Derived(arena.query(Query::Values(values))),
                    alias.into(),
                );
            }
            existence(&mut common, group, arena);
            common
        })
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn physical_names_are_reserved() {
        for table in [
            "verdict_rel_0",
            "public.verdict_rel_0",
            "public.VERDICT_REL_0",
        ] {
            let program = crate::language::compile(&format!(
                r#"@table("{table}", id: "text") declare doc(Doc);"#
            ))
            .unwrap();
            let request = crate::Inputs::default().request(
                "doc",
                vec![Argument::Free("Doc".into())],
                Mode::Bindings,
            );
            for profile in [DialectProfile::POSTGRES, DialectProfile::SQLITE] {
                let mut planner = Planner::new(&program, &request, profile, 0);
                assert_eq!(planner.cte_name(false), "verdict_rel_1");
            }
        }
    }
}
