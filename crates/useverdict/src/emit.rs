//! Render SQLite syntax from the structured plan.
use crate::plan::*;
use crate::sqlite::quote;
pub fn emit(plan: &SqlPlan) -> String {
    let mut sql = String::new();
    if !plan.ctes.is_empty() {
        sql.push_str(if plan.recursive {
            "WITH RECURSIVE "
        } else {
            "WITH "
        });
        for (i, cte) in plan.ctes.iter().enumerate() {
            if i > 0 {
                sql.push_str(", ");
            }
            sql.push_str(&quote(&cte.name));
            if !cte.columns.is_empty() {
                sql.push_str(&format!(
                    "({})",
                    cte.columns
                        .iter()
                        .map(|s| quote(s))
                        .collect::<Vec<_>>()
                        .join(", ")
                ));
            }
            sql.push_str(&format!(" AS ({})", query(&cte.body)));
        }
        sql.push(' ');
    }
    sql.push_str(&query(&plan.body));
    sql
}
fn query(q: &Query) -> String {
    match q {
        Query::Union { all, arms } => arms.iter().map(query).collect::<Vec<_>>().join(if *all {
            " UNION ALL "
        } else {
            " UNION "
        }),
        Query::Values(rows) => format!(
            "VALUES {}",
            rows.iter()
                .map(|row| format!("({})", list(row, ", ")))
                .collect::<Vec<_>>()
                .join(", ")
        ),
        Query::Select(block) => {
            let mut sql = String::from(if block.distinct {
                "SELECT DISTINCT "
            } else {
                "SELECT "
            });
            sql.push_str(
                &block
                    .projection
                    .iter()
                    .map(|(e, name)| {
                        if name.is_empty() {
                            expr(e)
                        } else {
                            format!("{} AS {}", expr(e), quote(name))
                        }
                    })
                    .collect::<Vec<_>>()
                    .join(", "),
            );
            for (i, join) in block.from.iter().enumerate() {
                sql.push_str(if i == 0 { " FROM " } else { " JOIN " });
                sql.push_str(&match &join.source {
                    Source::Table(name) => quote(name),
                    Source::Derived(q) => format!("({})", query(q)),
                    Source::JsonEach(e) => format!("json_each({})", expr(e)),
                });
                if !join.alias.is_empty() {
                    sql.push_str(&format!(" AS {}", quote(&join.alias)));
                }
                if !join.on.is_empty() {
                    sql.push_str(&format!(" ON {}", list(&join.on, " AND ")));
                }
            }
            if !block.tests.is_empty() {
                sql.push_str(&format!(" WHERE {}", list(&block.tests, " AND ")));
            }
            if let Some(n) = block.limit {
                sql.push_str(&format!(" LIMIT {n}"));
            }
            sql
        }
    }
}
fn list(items: &[Expr], sep: &str) -> String {
    items.iter().map(expr).collect::<Vec<_>>().join(sep)
}
fn expr(e: &Expr) -> String {
    match e {
        Expr::Column(a, n) if a.is_empty() => quote(n),
        Expr::Column(a, n) => format!("{}.{}", quote(a), quote(n)),
        Expr::Bind(i) => format!("?{i}"),
        Expr::Text(s) => format!("'{}'", s.replace('\'', "''")),
        Expr::Integer(n) => n.to_string(),
        Expr::Null => "NULL".into(),
        Expr::True => "TRUE".into(),
        Expr::False => "FALSE".into(),
        Expr::Star => "*".into(),
        Expr::Compare(l, op, r) => format!(
            "{} {} {}",
            expr(l),
            match op {
                Comparison::Eq => "=",
                Comparison::Ne => "<>",
                Comparison::Gt => ">",
                Comparison::Ge => ">=",
                Comparison::Lt => "<",
                Comparison::Le => "<=",
            },
            expr(r)
        ),
        Expr::And(items) => format!("({})", list(items, " AND ")),
        Expr::Or(items) => format!("({})", list(items, " OR ")),
        Expr::Not(item) => format!("NOT ({})", expr(item)),
        Expr::IsNull(item) => format!("{} IS NULL", expr(item)),
        Expr::In(item, values) => format!("{} IN ({})", expr(item), list(values, ", ")),
        Expr::Exists(q) => format!("EXISTS ({})", query(q)),
        Expr::Collate(item) => format!("{} COLLATE BINARY", expr(item)),
        Expr::Cast(item, storage) => format!(
            "CAST({} AS {})",
            expr(item),
            match storage {
                Storage::Text => "TEXT",
                Storage::Integer => "INTEGER",
                Storage::Real => "REAL",
            }
        ),
        Expr::JsonArray(items) => format!("json_array({})", list(items, ", ")),
        Expr::JsonExtract(item, i) => format!("json_extract({}, '$[{i}]')", expr(item)),
        Expr::JsonConcat(items) => format!(
            "json_array({})",
            items
                .iter()
                .map(|e| format!("json({})", expr(e)))
                .collect::<Vec<_>>()
                .join(", ")
        ),
        Expr::ProofContains(path, key) => format!(
            "EXISTS (SELECT 1 FROM json_each({}) WHERE value = {})",
            expr(path),
            expr(key)
        ),
        Expr::ProofAppend(path, key) => format!(
            "json_insert({}, '$[#]', CAST({} AS TEXT))",
            expr(path),
            expr(key)
        ),
    }
}
