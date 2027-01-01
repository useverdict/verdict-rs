use super::*;

impl Planner<'_> {
    /// A fully bound subgoal can filter a decision without multiplying its
    /// driving rows. Only parameter and literal guards can cross arm scopes.
    pub(super) fn guard(
        &mut self,
        atom: &Atom,
        block: &mut SelectBlock,
        env: &Env,
    ) -> Result<bool, String> {
        let def = &self.program.definitions[&atom.relation];
        if def.clauses.is_empty()
            || def.clauses.iter().any(|c| c.recursive)
            || atom
                .terms
                .iter()
                .any(|t| t.variable().is_some_and(|name| !env.contains_key(name)))
        {
            return Ok(false);
        }
        let args = atom
            .terms
            .iter()
            .map(|term| {
                if *term == Term::Wildcard {
                    Ok(None)
                } else {
                    self.term(term, env).map(Some)
                }
            })
            .collect::<Result<Vec<_>, String>>()?;
        if self.program.database.is_some()
            && !def.declared
            && !def.context
            && def.mappings.is_empty()
            && def.clauses.iter().all(|c| !accepts(&c.head, &args))
        {
            block.test(Expr::False);
            return Ok(true);
        }
        if let Some(test) = membership(def, &args, &self.arena) {
            block.test(test);
            return Ok(true);
        }
        let local = args.iter().flatten().any(|slot| {
            let value = match &slot.value {
                Expr::Native(inner, _) => &self.arena.scalar(*inner),
                other => other,
            };
            !matches!(
                value,
                Expr::Text(_)
                    | Expr::Integer(_)
                    | Expr::Boolean(_)
                    | Expr::Bind(_)
                    | Expr::TypedBind(..)
            )
        });
        if local && self.program.database.is_some() && self.request.predicate == "authorize" {
            let input = self.relation(&atom.relation, args, Some(atom))?;
            self.bind_atom(atom, input, block, &mut env.clone())?;
            return Ok(true);
        }
        if local || (self.request.mode != Mode::Check && self.request.predicate != "authorize") {
            return Ok(false);
        }
        if let Some((_, test)) = self
            .guards
            .get(&atom.relation)
            .into_iter()
            .flatten()
            .find(|(key, _)| key == &args)
        {
            block.test(self.arena.scalar(*test));
            return Ok(true);
        }
        let mut probe = SelectBlock::default();
        if self.program.database.is_some() {
            let input = self.relation(&atom.relation, args.clone(), Some(atom))?;
            self.bind_atom(atom, input, &mut probe, &mut env.clone())?;
        } else {
            self.join_atom(atom, &mut probe, &mut env.clone())?;
        }
        probe.project(Expr::Integer(1), "");
        let test = if self.program.database.is_some() && probe.from.is_empty() {
            match probe.tests.as_slice() {
                [] => Expr::True,
                [test] => test.clone(),
                _ => Expr::And(self.arena.expressions(probe.tests)),
            }
        } else {
            self.membership(probe)
        };
        self.guards
            .entry(atom.relation.clone())
            .or_default()
            .push((args, self.arena.expr(test.clone())));
        block.test(test);
        Ok(true)
    }
}

/// Fold a finite string relation only when all but one position are known.
/// Independent IN lists would lose the pairing between tuple alternatives.
fn membership(def: &Definition, args: &Demand, arena: &Arena) -> Option<Expr> {
    if def.declared || def.context || !def.mappings.is_empty() || def.clauses.len() < 2 {
        return None;
    }
    let mut open = None;
    for (i, arg) in args.iter().enumerate() {
        let arg = arg.as_ref()?;
        if arg.ty() != "string" {
            return None;
        }
        if !matches!(arg.value, Expr::Text(_)) && open.replace(i).is_some() {
            return None;
        }
    }
    let open = open?;
    let mut values = Vec::new();
    for rule in &def.clauses {
        if !rule.joins.is_empty() || !rule.tests.is_empty() || !rule.literal_filters.is_empty() {
            return None;
        }
        let mut matches = true;
        for (i, term) in rule.head.terms.iter().enumerate() {
            let Term::Literal(ty, text) = term else {
                return None;
            };
            if ty != "string" {
                return None;
            }
            if i != open && args[i].as_ref()?.value != Expr::Text(text.clone()) {
                matches = false;
            }
        }
        if matches {
            let Term::Literal(_, text) = &rule.head.terms[open] else {
                return None;
            };
            let value = Expr::Text(text.clone());
            if !values.contains(&value) {
                values.push(value);
            }
        }
    }
    Some(if values.is_empty() {
        Expr::False
    } else {
        Expr::In(
            arena.expr(args[open].as_ref()?.value.clone().collate(arena)),
            arena.expressions(values),
        )
    })
}
