use crate::{
    Column,
    clause::Program,
    plan::{Expr, Query, Source, SqlPlan},
};

/// A caller-supplied table can supply a mapped row only along a direct
/// projection of its declared key. Leave shared and recursive sources intact.
pub fn elide(
    program: &Program,
    plan: &mut SqlPlan,
    table: &str,
    column: Column<'_>,
) -> Result<(), String> {
    let valid = program
        .definitions
        .values()
        .flat_map(|d| &d.mappings)
        .any(|m| {
            m.table == table
                && m.primary_key.iter().any(|k| k == column.name)
                && m.columns
                    .iter()
                    .zip(&m.types)
                    .any(|((name, _), ty)| name == column.name && ty == column.ty)
        });
    if !valid || column.alias.is_empty() {
        return Err("Expected a qualified mapped primary key".into());
    }
    let Query::Select(root) = &mut plan.body else {
        return Ok(());
    };
    if let Some((membership, _)) = root.projection.first_mut() {
        elide_membership(membership, table, column);
    }
    Ok(())
}

fn elide_membership(expr: &mut Expr, table: &str, column: Column<'_>) {
    match expr {
        Expr::Or(arms) => {
            for arm in arms {
                elide_membership(arm, table, column);
            }
        }
        Expr::Exists(inner) => {
            let Query::Select(block) = inner.as_mut() else {
                return;
            };
            if let Some(join) = block.from.first_mut() {
                if let Source::Derived(query) = &mut join.source {
                    replace(query, "t2_value", table, column);
                }
            }
        }
        _ => (),
    }
}

fn replace(query: &mut Query, key: &str, table: &str, column: Column<'_>) {
    match query {
        Query::Union { arms, .. } => {
            for arm in arms {
                replace(arm, key, table, column)
            }
        }
        Query::Values(_) => (),
        Query::Select(block) => {
            let Some((expr, _)) = block.projection.iter().find(|(_, name)| name == key) else {
                return;
            };
            let mut expr = expr;
            while let Expr::Collate(inner) = expr {
                expr = inner;
            }
            let Expr::Column(alias, name) = expr else {
                return;
            };
            let Some(index) = block.from.iter().position(|j| j.alias == *alias) else {
                return;
            };
            let single = block.from.len() == 1;
            let join = &mut block.from[index];
            match &mut join.source {
                Source::Derived(q) => replace(q, name, table, column),
                Source::Table(source) if source == table && name == column.name && single => {
                    let alias = alias.clone();
                    block.from.clear();
                    for (e, _) in &mut block.projection {
                        redirect(e, &alias, column.alias);
                    }
                    for e in &mut block.tests {
                        redirect(e, &alias, column.alias);
                    }
                }
                _ => (),
            }
        }
    }
}
pub(crate) fn redirect(e: &mut Expr, old: &str, new: &str) {
    match e {
        Expr::Column(alias, _) if alias == old => *alias = new.into(),
        Expr::Compare(a, _, b) => {
            redirect(a, old, new);
            redirect(b, old, new)
        }
        Expr::And(items) | Expr::Or(items) => {
            for item in items {
                redirect(item, old, new)
            }
        }
        Expr::In(x, items) => {
            redirect(x, old, new);
            for item in items {
                redirect(item, old, new)
            }
        }
        Expr::JsonArray(items) | Expr::JsonConcat(items) => {
            for item in items {
                redirect(item, old, new)
            }
        }
        Expr::ProofAppend(a, b) | Expr::ProofContains(a, b) => {
            redirect(a, old, new);
            redirect(b, old, new)
        }
        Expr::Native(e, _)
        | Expr::Epoch(e, _)
        | Expr::Cast(e, _)
        | Expr::Negate(e)
        | Expr::Not(e)
        | Expr::IsNull(e)
        | Expr::Collate(e) => redirect(e, old, new),
        _ => (),
    }
}
