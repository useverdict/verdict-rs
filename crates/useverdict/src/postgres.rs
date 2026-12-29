//! PostgreSQL statement execution.
#[cfg(feature = "sqlx-postgres")]
use crate::Value;
pub use crate::sqlite::Statement;
#[path = "pg_async.rs"]
mod driver;
pub use driver::*;
/// Quote each identifier in a policy relation independently.
#[cfg(feature = "compiler")]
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
        if fragment.params.iter().any(|v| matches!(v, Value::Array(_))) {
            return Err("Expected scalar fragment bindings".into());
        }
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
            let value = fragment
                .params
                .get(n.wrapping_sub(1))
                .ok_or("Unknown fragment parameter")?;
            let pos = token.as_ptr() as usize - fragment.sql.as_ptr() as usize;
            self.push(&fragment.sql[last..pos]);
            if let Some(slot) = slots.get(&n) {
                self.push(slot);
            } else {
                let start = self.sql().len();
                match value {
                    Value::String(s) => {
                        self.push_bind(s.clone());
                    }
                    Value::Int64(n) => {
                        self.push_bind(*n);
                    }
                    Value::Boolean(b) => {
                        self.push_bind(*b);
                    }
                    Value::Array(_) => return Err("Expected scalar fragment bindings".into()),
                }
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
pub fn bind<'a>(
    sql: &'a str,
    values: &'a [Value],
) -> Result<sqlx::query::Query<'a, sqlx::Postgres, sqlx::postgres::PgArguments>, String> {
    let mut q = sqlx::query(sql);
    for v in values {
        q = match v {
            Value::String(s) => q.bind(s),
            Value::Int64(n) => q.bind(*n),
            Value::Boolean(b) => q.bind(*b),
            Value::Array(items) => match items.first() {
                Some(Value::String(_)) => q.bind(
                    items
                        .iter()
                        .map(|v| {
                            if let Value::String(s) = v {
                                Ok(s.as_str())
                            } else {
                                Err("Mixed array")
                            }
                        })
                        .collect::<Result<Vec<_>, _>>()?,
                ),
                Some(Value::Int64(_)) => q.bind(
                    items
                        .iter()
                        .map(|v| {
                            if let Value::Int64(n) = v {
                                Ok(*n)
                            } else {
                                Err("Mixed array")
                            }
                        })
                        .collect::<Result<Vec<_>, _>>()?,
                ),
                Some(Value::Boolean(_)) => q.bind(
                    items
                        .iter()
                        .map(|v| {
                            if let Value::Boolean(b) = v {
                                Ok(*b)
                            } else {
                                Err("Mixed array")
                            }
                        })
                        .collect::<Result<Vec<_>, _>>()?,
                ),
                _ => return Err("Invalid array".into()),
            },
        };
    }
    Ok(q)
}
#[cfg(feature = "sqlx-postgres")]
impl Statement {
    pub async fn execute_pg(&self, db: &mut sqlx::PgConnection) -> Result<Vec<Vec<Value>>, String> {
        use sqlx::{Row, TypeInfo, ValueRef};
        let rows = bind(&self.sql, &self.params)?
            .fetch_all(db)
            .await
            .map_err(|e| format!("{e}: {}", self.sql))?;
        rows.iter()
            .map(|row| {
                (0..row.len())
                    .map(|i| {
                        let raw = row.try_get_raw(i).map_err(|e| e.to_string())?;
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
        let mut tables = std::collections::BTreeMap::new();
        for (table, name, ty) in self.mapped_columns() {
            if !tables.contains_key(table) {
                let cols=sqlx::query_as::<_,(String,String)>("SELECT attname::text, atttypid::regtype::text FROM pg_catalog.pg_attribute WHERE attrelid = pg_catalog.to_regclass($1) AND attnum > 0 AND NOT attisdropped").bind(relation(table)).fetch_all(&mut *db).await.map_err(|e|e.to_string())?;
                tables.insert(
                    table,
                    cols.into_iter()
                        .collect::<std::collections::BTreeMap<_, _>>(),
                );
            }
            let expected = match ty {
                "int" => "integer",
                "bool" => "boolean",
                "varchar" => "character varying",
                "timestamptz:s" | "timestamptz:ms" => "timestamp with time zone",
                s => s,
            };
            if tables[table].get(name).map(String::as_str) != Some(expected) {
                return Err(format!("Expected {table}.{name} to be {expected}"));
            }
        }
        Ok(())
    }
}
