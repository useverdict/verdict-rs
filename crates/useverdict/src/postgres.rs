//! PostgreSQL statement execution.
#[cfg(feature = "sqlx-postgres")]
use crate::Value;
pub use crate::sqlite::Statement;
#[path = "pg_async.rs"]
mod driver;
pub use driver::*;
/// Quote each identifier in a policy relation independently.
pub(crate) fn relation(name: &str) -> String {
    name.split('.')
        .map(crate::sqlite::quote)
        .collect::<Vec<_>>()
        .join(".")
}
#[cfg(feature = "sqlx-postgres")]
pub trait VerdictQueryBuilderExt {
    fn push_verdict(&mut self, fragment: &Statement) -> Result<&mut Self, String>;
}
#[cfg(feature = "sqlx-postgres")]
impl VerdictQueryBuilderExt for sqlx::QueryBuilder<'_, sqlx::Postgres> {
    /// Let sqlx assign the first occurrence of each slot, then reuse its
    /// number for subsequent references. Treat literal dollars as SQL text.
    fn push_verdict(&mut self, fragment: &Statement) -> Result<&mut Self, String> {
        let tokens = crate::sql_tokens::tokenize(&fragment.sql)?;
        let mut bindings = fragment
            .params
            .iter()
            .map(pg_binding)
            .map(|b| b.map(Some))
            .collect::<Result<Vec<_>, _>>()?;
        for token in &tokens {
            if let Some(n) = token
                .strip_prefix('$')
                .and_then(|s| s.parse::<usize>().ok())
            {
                if n == 0 || n > fragment.params.len() {
                    return Err("Unknown fragment parameter".into());
                }
            }
        }
        let mut slots = std::collections::BTreeMap::new();
        let mut last = 0;
        for token in tokens {
            let Some(n) = token
                .strip_prefix('$')
                .and_then(|s| s.parse::<usize>().ok())
            else {
                continue;
            };
            let pos = token.as_ptr() as usize - fragment.sql.as_ptr() as usize;
            self.push(&fragment.sql[last..pos]);
            if let Some(slot) = slots.get(&n) {
                self.push(slot);
            } else {
                let start = self.sql().len();
                match bindings[n - 1].take().ok_or("Missing fragment parameter")? {
                    PgBinding::Text(s) => self.push_bind(s.to_owned()),
                    PgBinding::Integer(n) => self.push_bind(n),
                    PgBinding::Boolean(b) => self.push_bind(b),
                    PgBinding::Texts(v) => {
                        self.push_bind(v.iter().map(|s| s.to_string()).collect::<Vec<_>>())
                    }
                    PgBinding::Integers(v) => self.push_bind(v),
                    PgBinding::Booleans(v) => self.push_bind(v),
                };
                slots.insert(n, self.sql()[start..].to_string());
            }
            last = pos + token.len();
        }
        self.push(&fragment.sql[last..]);
        Ok(self)
    }
}
#[cfg(feature = "compiler")]
pub fn emit(plan: &crate::plan::SqlPlan) -> String {
    crate::emit::postgres(plan)
}

#[cfg(feature = "sqlx-postgres")]
enum PgBinding<'a> {
    Text(&'a str),
    Integer(i64),
    Boolean(bool),
    Texts(Vec<&'a str>),
    Integers(Vec<i64>),
    Booleans(Vec<bool>),
}

#[cfg(feature = "sqlx-postgres")]
fn pg_binding(value: &Value) -> Result<PgBinding<'_>, String> {
    Ok(match value {
        Value::String(s) => PgBinding::Text(s),
        Value::Int64(n) => PgBinding::Integer(*n),
        Value::Boolean(b) => PgBinding::Boolean(*b),
        Value::Array(items) => match items.first() {
            Some(Value::String(_)) => PgBinding::Texts(
                items
                    .iter()
                    .map(|v| match v {
                        Value::String(s) => Ok(s.as_str()),
                        _ => Err("Mixed array"),
                    })
                    .collect::<Result<Vec<_>, _>>()?,
            ),
            Some(Value::Int64(_)) => PgBinding::Integers(
                items
                    .iter()
                    .map(|v| match v {
                        Value::Int64(n) => Ok(*n),
                        _ => Err("Mixed array"),
                    })
                    .collect::<Result<Vec<_>, _>>()?,
            ),
            Some(Value::Boolean(_)) => PgBinding::Booleans(
                items
                    .iter()
                    .map(|v| match v {
                        Value::Boolean(b) => Ok(*b),
                        _ => Err("Mixed array"),
                    })
                    .collect::<Result<Vec<_>, _>>()?,
            ),
            // An empty array has no element type. The generated SQL supplies
            // the target array cast, so bind its PostgreSQL text spelling.
            None => PgBinding::Text("{}"),
            _ => return Err("Invalid array".into()),
        },
    })
}
#[cfg(feature = "sqlx-postgres")]
pub fn bind<'a>(
    sql: &'a str,
    values: &'a [Value],
) -> Result<sqlx::query::Query<'a, sqlx::Postgres, sqlx::postgres::PgArguments>, String> {
    let mut q = sqlx::query(sql);
    for value in values {
        q = match pg_binding(value)? {
            PgBinding::Text(s) => q.bind(s),
            PgBinding::Integer(n) => q.bind(n),
            PgBinding::Boolean(b) => q.bind(b),
            PgBinding::Texts(v) => q.bind(v),
            PgBinding::Integers(v) => q.bind(v),
            PgBinding::Booleans(v) => q.bind(v),
        };
    }
    Ok(q)
}
#[cfg(feature = "sqlx-postgres")]
impl Statement {
    pub async fn execute_pg(&self, db: &mut sqlx::PgConnection) -> Result<Vec<Vec<Value>>, String> {
        use sqlx::{Column, Row, TypeInfo, ValueRef};
        let rows = bind(&self.sql, &self.params)?
            .fetch_all(db)
            .await
            .map_err(|e| format!("{e}: {}", self.sql))?;
        rows.iter()
            .map(|row| {
                (0..row.len())
                    .map(|i| {
                        let raw = row.try_get_raw(i).map_err(|e| e.to_string())?;
                        if raw.is_null()
                            && i == 0
                            && row.len() == 2
                            && row.column(i).name() == "vertex"
                        {
                            return Ok(Value::String(String::new()));
                        }
                        match raw.type_info().name() {
                            "BOOL" => row.try_get(i).map(Value::Boolean),
                            "INT8" => row.try_get(i).map(Value::Int64),
                            "INT4" => row.try_get::<i32, _>(i).map(|n| Value::Int64(n.into())),
                            "UUID" => row
                                .try_get::<uuid::Uuid, _>(i)
                                .map(|v| Value::String(v.to_string())),
                            "JSONB" | "JSON" => row
                                .try_get::<serde_json::Value, _>(i)
                                .map(|v| Value::String(v.to_string())),
                            _ => row.try_get(i).map(Value::String),
                        }
                        .map_err(|e| e.to_string())
                    })
                    .collect()
            })
            .collect()
    }
}
#[cfg(feature = "compiler")]
impl crate::GeneralClient {
    pub fn mapped_columns(&self) -> impl Iterator<Item = (&str, &str, &str)> {
        self.program
            .definitions
            .values()
            .flat_map(|d| &d.mappings)
            .flat_map(|m| {
                m.columns
                    .iter()
                    .filter(|(n, _)| !n.is_empty())
                    .map(|(n, t)| (m.table.as_str(), n.as_str(), t.as_str()))
            })
    }
    #[cfg(feature = "sqlx-postgres")]
    pub async fn verify_pg_tables(&self, db: &mut sqlx::PgConnection) -> Result<(), String> {
        crate::aot::verify_tables(db, self.mapped_columns())
            .await
            .map_err(|e| e.to_string())
    }
}
