//! Shared block rendering with dialect-specific scalar and scan syntax.
use crate::plan::*;
fn quote(name: &str) -> String {
    format!("\"{}\"", name.replace('"', "\"\""))
}
pub fn emit(plan: &SqlPlan) -> String {
    Renderer {
        pg: false,
        limit: usize::MAX,
    }
    .plan(plan)
}
pub fn postgres(plan: &SqlPlan) -> String {
    Renderer {
        pg: true,
        limit: usize::MAX,
    }
    .plan(plan)
}
pub fn bounded(plan: &SqlPlan, limit: usize) -> Result<String, String> {
    if limit < 2 {
        return Err(String::from("compound-limit"));
    }
    let renderer = Renderer { pg: false, limit };
    for cte in &plan.ctes {
        if let Query::Union { arms, .. } = &cte.body {
            if arms.len() > limit
                && renderer
                    .recursive_start(arms, &cte.name)
                    .is_some_and(|start| start == 0 || arms.len() - start >= limit)
            {
                return Err(String::from("compound-recursion"));
            }
        }
    }
    Ok(renderer.plan(plan))
}
struct Renderer {
    limit: usize,
    pg: bool,
}
impl Renderer {
    fn plan(&self, plan: &SqlPlan) -> String {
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
                sql.push_str(&format!(" AS ({})", self.cte_body(cte)));
            }
            sql.push(' ');
        }
        sql.push_str(&self.query(&plan.body));
        sql
    }
    fn recursive_start(&self, arms: &[Query], name: &str) -> Option<usize> {
        arms.iter().position(|arm| matches!(arm,Query::Select(block) if block.from.iter().any(|join|matches!(&join.source,Source::Table(table) if table==name))))
    }
    /// SQLite requires each recursive reference at the top level of its arm.
    fn cte_body(&self, cte: &CTE) -> String {
        if let Query::Union { arms, all } = &cte.body {
            if arms.len() > self.limit {
                if let Some(start) = self.recursive_start(arms, &cte.name) {
                    let seeds = self.compound(&arms[..start], *all);
                    let steps = self.compound(&arms[start..], *all);
                    let separator = if *all { " UNION ALL " } else { " UNION " };
                    return format!("SELECT * FROM ({seeds}){separator}{steps}");
                }
            }
        }
        self.query(&cte.body)
    }
    fn compound(&self, arms: &[Query], all: bool) -> String {
        let separator = if all { " UNION ALL " } else { " UNION " };
        if arms.len() <= self.limit {
            return arms
                .iter()
                .map(|q| self.query(q))
                .collect::<Vec<_>>()
                .join(separator);
        }
        let size = arms.len().div_ceil(self.limit);
        arms.chunks(size)
            .map(|chunk| format!("SELECT * FROM ({})", self.compound(chunk, all)))
            .collect::<Vec<_>>()
            .join(separator)
    }
    fn query(&self, q: &Query) -> String {
        match q {
            Query::Union { all, arms } => self.compound(arms, *all),
            Query::Values(rows) => format!(
                "VALUES {}",
                rows.iter()
                    .map(|row| format!("({})", self.list(row, ", ")))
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
                                self.expr(e)
                            } else {
                                format!("{} AS {}", self.expr(e), quote(name))
                            }
                        })
                        .collect::<Vec<_>>()
                        .join(", "),
                );
                for (i, join) in block.from.iter().enumerate() {
                    sql.push_str(if i == 0 {
                        " FROM "
                    } else if self.pg && join.on.is_empty() {
                        " CROSS JOIN "
                    } else {
                        " JOIN "
                    });
                    sql.push_str(&match &join.source {
                        Source::Table(name) if self.pg => crate::postgres::relation(name),
                        Source::Table(name) => quote(name),
                        Source::Derived(q) => format!("({})", self.query(q)),
                        Source::Lateral(q) => format!("LATERAL ({} OFFSET 0)", self.query(q)),
                        Source::Unnest(items) => format!("unnest({})", self.list(items, ", ")),
                        Source::JsonEach(e) => format!("json_each({})", self.expr(e)),
                    });
                    if !join.alias.is_empty() {
                        sql.push_str(&format!(" AS {}", quote(&join.alias)));
                    }
                    if let Source::Unnest(items) = &join.source {
                        sql.push_str(&format!(
                            "({})",
                            (0..items.len())
                                .map(|i| format!("c{i}"))
                                .collect::<Vec<_>>()
                                .join(", ")
                        ));
                    }
                    if !join.on.is_empty() {
                        sql.push_str(&format!(" ON {}", self.list(&join.on, " AND ")));
                    }
                }
                if !block.tests.is_empty() {
                    sql.push_str(&format!(" WHERE {}", self.list(&block.tests, " AND ")));
                }
                if let Some(n) = block.limit {
                    sql.push_str(&format!(" LIMIT {n}"));
                }
                sql
            }
        }
    }
    fn list(&self, items: &[Expr], sep: &str) -> String {
        items
            .iter()
            .map(|item| self.expr(item))
            .collect::<Vec<_>>()
            .join(sep)
    }
    fn expr(&self, e: &Expr) -> String {
        match e {
            Expr::Negate(e) => format!("-{}", self.expr(e)),
            Expr::Tag(ty) => self.expr(&Expr::Text(ty.clone())),
            Expr::Column(a, n) if a.is_empty() => quote(n),
            Expr::Column(a, n) if n == "*" => format!("{}.*", quote(a)),
            Expr::Column(a, n) => format!("{}.{}", quote(a), quote(n)),
            Expr::Boolean(v) => {
                if self.pg {
                    v.to_string()
                } else {
                    i64::from(*v).to_string()
                }
            }
            Expr::TypedBind(i, ty, array) => {
                format!("${i}::{ty}{}", if *array { "[]" } else { "" })
            }
            Expr::Native(e, ty)
                if ty == "uuid" && matches!(e.as_ref(), Expr::Text(_) | Expr::TypedBind(..)) =>
            {
                let sql = self.expr(e);
                format!(
                    r#"CASE WHEN {sql} COLLATE "C" ~ '^[0-9a-f]{{8}}-[0-9a-f]{{4}}-[0-9a-f]{{4}}-[0-9a-f]{{4}}-[0-9a-f]{{12}}$' THEN ({sql})::uuid END"#
                )
            }
            Expr::Native(e, ty) => format!("({})::{ty}", self.expr(e)),
            Expr::Epoch(e, ms) => format!(
                "FLOOR(EXTRACT(EPOCH FROM {}){})::bigint",
                self.expr(e),
                if *ms { " * 1000" } else { "" }
            ),
            Expr::Bind(i) => format!("?{i}"),
            Expr::Text(s) if self.pg => {
                format!("E'{}'::text", s.replace('\\', "\\\\").replace('\'', "''"))
            }
            Expr::Text(s) => format!("'{}'", s.replace('\'', "''")),
            Expr::Integer(n) if self.pg => format!("({n})::bigint"),
            Expr::Integer(n) => n.to_string(),
            Expr::Null => "NULL".into(),
            Expr::True => "TRUE".into(),
            Expr::False => "FALSE".into(),
            Expr::Star => "*".into(),
            Expr::Compare(l, op, r) => format!(
                "{} {} {}",
                self.expr(l),
                match op {
                    Comparison::Eq => "=",
                    Comparison::Ne => "<>",
                    Comparison::Gt => ">",
                    Comparison::Ge => ">=",
                    Comparison::Lt => "<",
                    Comparison::Le => "<=",
                },
                self.expr(r)
            ),
            Expr::And(items) => format!("({})", self.list(items, " AND ")),
            Expr::Or(items) => format!("({})", self.list(items, " OR ")),
            Expr::Not(item) => format!("NOT ({})", self.expr(item)),
            Expr::IsNull(item) => format!("{} IS NULL", self.expr(item)),
            Expr::In(item, values) => {
                format!("{} IN ({})", self.expr(item), self.list(values, ", "))
            }
            Expr::Exists(q) => format!("EXISTS ({})", self.query(q)),
            Expr::Collate(item) if self.pg && matches!(item.as_ref(), Expr::Native(..)) => {
                self.expr(item)
            }
            Expr::Collate(item) if self.pg => format!(
                r#"{} COLLATE "C""#,
                self.expr(item).trim_end_matches(r#" COLLATE "C""#)
            ),
            Expr::Collate(item) => format!("{} COLLATE BINARY", self.expr(item)),
            Expr::Cast(item, storage) => format!(
                "CAST({} AS {})",
                self.expr(item),
                match storage {
                    Storage::Text => "TEXT",
                    Storage::Integer => "INTEGER",
                    Storage::Real => "REAL",
                }
            ),
            Expr::JsonArray(items) | Expr::JsonConcat(items) if self.pg => {
                format!("jsonb_build_array({})", self.list(items, ", "))
            }
            Expr::ProofContains(path, key) if self.pg => format!(
                "{} @> jsonb_build_array(({})::text)",
                self.expr(path),
                self.expr(key)
            ),
            Expr::ProofAppend(path, key) if self.pg => format!(
                "{} || jsonb_build_array(({})::text)",
                self.expr(path),
                self.expr(key)
            ),
            Expr::JsonArray(items) => format!("json_array({})", self.list(items, ", ")),
            Expr::JsonExtract(item, i) => format!("json_extract({}, '$[{i}]')", self.expr(item)),
            Expr::JsonConcat(items) => format!(
                "json_array({})",
                items
                    .iter()
                    .map(|e| format!("json({})", self.expr(e)))
                    .collect::<Vec<_>>()
                    .join(", ")
            ),
            Expr::ProofContains(path, key) => format!(
                "EXISTS (SELECT 1 FROM json_each({}) WHERE value = {})",
                self.expr(path),
                self.expr(key)
            ),
            Expr::ProofAppend(path, key) => format!(
                "json_insert({}, '$[#]', CAST({} AS TEXT))",
                self.expr(path),
                self.expr(key)
            ),
        }
    }
}
