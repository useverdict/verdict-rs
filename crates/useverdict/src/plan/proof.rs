use super::*;

/// Keep proof keys scoped to a single fixed point, including the member
/// discriminator for mutually recursive relations.
impl Layout {
    pub(super) fn reference(
        &self,
        walk: &str,
        projection: &[(Expr, String)],
        arena: &Arena,
    ) -> Expr {
        let mut fields = Vec::new();
        if let Some(member) = self.member {
            fields.push(Expr::Integer(member as i64));
        }
        let mut values = projection.iter();
        for (i, ty) in self.types.iter().enumerate() {
            if !self.live[i] {
                continue;
            }
            if ty.is_empty() {
                let (tag, _) = values.next().unwrap();
                fields.push(Expr::Cast(arena.expr(tag.clone()), Storage::Text));
            }
            let (value, _) = values.next().unwrap();
            let native_text = !matches!(ty.as_str(), "" | "int" | "boolean" | "timestamptz");
            fields.push(if native_text {
                value.clone()
            } else {
                Expr::Cast(arena.expr(value.clone()), Storage::Text)
            });
        }
        Expr::Reference(
            walk.into(),
            arena.expr(Expr::JsonArray(arena.expressions(fields))),
        )
    }
}

pub(super) fn proof_fact(id: &Relation, slots: &[Slot], arena: &Arena) -> Expr {
    let mut fields = vec![Expr::Text(predicate_name(id).into())];
    for slot in slots {
        fields.push(slot.tag.clone());
        fields.push(if slot.ty() == "int" {
            Expr::Cast(arena.expr(slot.value.clone()), Storage::Text)
        } else {
            slot.value.clone()
        });
    }
    Expr::JsonArray(arena.expressions(fields))
}

impl Planner<'_> {
    /// Replay the original rule scans once against the completed fixed points.
    /// The uncorrelated gate prevents all edge scans on a miss or denial.
    pub(super) fn proof_rows(&mut self, goals: Query) -> Query {
        if self.edges.is_empty() {
            return goals;
        }
        let name = self.named_cte("proof_goals");
        let mut goals = goals;
        if let Query::Select(block) = &mut goals {
            block.project(Expr::Integer(0), "candidate");
        }
        self.ctes.push(CTE {
            name: name.clone(),
            columns: vec![],
            body: self.arena.query(goals),
        });
        let mut goal = SelectBlock::default();
        goal.join(Source::Table(name), String::new());
        goal.project(Expr::col("", "vertex"), "vertex");
        goal.project(Expr::col("", "premises"), "premises");
        let mut probe = goal.clone();
        probe.projection.clear();
        probe.project(Expr::Integer(1), "");
        probe.test(Expr::In(
            self.arena.expr(Expr::col("", "candidate")),
            self.arena.expressions(vec![Expr::Integer(0)]),
        ));
        let gate = Expr::Exists(self.arena.query(Query::Select(probe)));
        let mut rows = vec![Query::Select(goal)];
        for mut edge in self.edges.drain(..) {
            if let Query::Select(block) = &mut edge {
                block.test(gate.clone());
            }
            rows.push(edge);
        }
        compound(rows, true, &self.arena)
    }
}

/// Remove witness projections from a walk without modifying its replay.
pub(super) fn strip_premises(block: &mut SelectBlock, arena: &Arena) {
    for join in &mut block.from {
        if let Source::Derived(id) = &mut join.source {
            *id = without_premises(*id, arena);
        }
    }
}

fn without_premises(id: Node, arena: &Arena) -> Node {
    let mut query = arena.relation(id);
    match &mut query {
        Query::Select(block) => {
            block.projection.retain(|(_, name)| name != "premises");
            strip_premises(block, arena);
        }
        Query::Union { arms, .. } => {
            for arm in arms {
                *arm = without_premises(*arm, arena);
            }
        }
        Query::Values(_) => return id,
    }
    arena.query(query)
}
