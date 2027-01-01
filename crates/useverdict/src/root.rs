use crate::{
    Column,
    clause::Program,
    plan::{Arena, Expr, Node, Query, SelectBlock, Source, SqlPlan},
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
    let arena = Arena::from_nodes(std::mem::take(&mut plan.nodes));
    let mut root = arena.relation(plan.body);
    if let Query::Select(block) = &mut root {
        if let Some((membership, _)) = block.projection.first_mut() {
            elide_membership(membership, table, column, &arena);
        }
    }
    plan.body = arena.query(root);
    plan.nodes = arena.into_nodes();
    Ok(())
}

/// Follow only direct projections of the verified key. Rebuild the path
/// through the arena so another branch can still reference the old scan.
fn elide_membership(expr: &mut Expr, table: &str, column: Column<'_>, arena: &Arena) {
    match expr {
        Expr::Or(arms) | Expr::And(arms) => {
            for id in arms {
                let mut arm = arena.scalar(*id);
                elide_membership(&mut arm, table, column, arena);
                *id = arena.expr(arm);
            }
        }
        Expr::Exists(inner) => {
            let Query::Select(mut block) = arena.relation(*inner) else {
                return;
            };
            if block.from.len() == 1 {
                let join = &block.from[0];
                if matches!(&join.source, Source::Table(source) if source == table) {
                    let alias = join.alias.clone();
                    let bound = block.tests.iter().any(|test| {
                        let Expr::Compare(a, crate::plan::Comparison::Eq, b) = test else {
                            return false;
                        };
                        let a = arena.column(*a);
                        let b = arena.column(*b);
                        let key = Some((alias.clone(), column.name.into()));
                        let host = Some((column.alias.into(), column.name.into()));
                        (a == key && b == host) || (a == host && b == key)
                    });
                    if bound {
                        block.from.clear();
                        for test in &mut block.tests {
                            redirect(test, &alias, column.alias, arena);
                        }
                    }
                }
            }
            if let Some(join) = block.from.first_mut() {
                if let Source::Derived(query) = &mut join.source {
                    *query = replace(*query, "t2", table, column, arena);
                }
            }
            *inner = arena.query(Query::Select(block));
        }
        _ => (),
    }
}

fn replace(id: Node, key: &str, table: &str, column: Column<'_>, arena: &Arena) -> Node {
    let mut query = arena.relation(id);
    match &mut query {
        Query::Union { arms, .. } => {
            for arm in arms {
                *arm = replace(*arm, key, table, column, arena);
            }
        }
        Query::Values(_) => (),
        Query::Select(block) => {
            let Some((expr, _)) = block.projection.iter().find(|(_, name)| name == key) else {
                return id;
            };
            let mut expr = expr.clone();
            while let Expr::Collate(inner) = expr {
                expr = arena.scalar(inner);
            }
            let Expr::Column(alias, name) = expr else {
                return id;
            };
            let Some(index) = block.from.iter().position(|j| j.alias == alias) else {
                return id;
            };
            let single = block.from.len() == 1;
            match &mut block.from[index].source {
                Source::Derived(q) => *q = replace(*q, &name, table, column, arena),
                Source::Table(source) if source == table && name == column.name && single => {
                    block.from.clear();
                    block.redirect(&alias, column.alias, arena);
                }
                _ => (),
            }
        }
    }
    arena.query(query)
}

impl SelectBlock {
    /// Redirect the projection and filters when a driving scan is removed.
    pub(crate) fn redirect(&mut self, old: &str, new: &str, arena: &Arena) {
        for expr in self
            .projection
            .iter_mut()
            .map(|(expr, _)| expr)
            .chain(&mut self.tests)
            .chain(self.from.iter_mut().flat_map(|join| &mut join.on))
        {
            redirect(expr, old, new, arena);
        }
    }
}

/// Rename columns on the affected path without mutating shared nodes.
fn redirect(e: &mut Expr, old: &str, new: &str, arena: &Arena) {
    let visit = |id: &mut Node| {
        let mut child = arena.scalar(*id);
        redirect(&mut child, old, new, arena);
        *id = arena.expr(child);
    };
    match e {
        Expr::Column(alias, _) | Expr::NativeColumn(alias, _) if alias == old => {
            *alias = new.into()
        }
        Expr::Exists(query) => {
            redirect_query(query, old, new, arena);
        }
        Expr::Compare(a, _, b) => {
            visit(a);
            visit(b);
        }
        Expr::And(items) | Expr::Or(items) | Expr::JsonArray(items) => {
            items.iter_mut().for_each(visit)
        }
        Expr::In(x, items) => {
            visit(x);
            items.iter_mut().for_each(visit);
        }
        Expr::Premises(e)
        | Expr::Reference(_, e)
        | Expr::Native(e, _)
        | Expr::Epoch(e, _)
        | Expr::Cast(e, _)
        | Expr::Negate(e)
        | Expr::Not(e)
        | Expr::IsNull(e)
        | Expr::Collate(e)
        | Expr::JsonExtract(e, _) => visit(e),
        _ => (),
    }
}

/// A correlated probe can refer to the projected scan from any nested arm.
fn redirect_query(id: &mut Node, old: &str, new: &str, arena: &Arena) {
    let mut query = arena.relation(*id);
    match &mut query {
        Query::Select(row) => {
            if row.from.iter().any(|j| j.alias == old) {
                return;
            }
            row.redirect(old, new, arena);
        }
        Query::Union { arms, .. } => {
            for arm in arms {
                redirect_query(arm, old, new, arena);
            }
        }
        Query::Values(rows) => {
            for expr in rows.iter_mut().flatten() {
                redirect(expr, old, new, arena);
            }
        }
    }
    *id = arena.query(query);
}
