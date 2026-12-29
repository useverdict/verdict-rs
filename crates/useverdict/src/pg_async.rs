//! Lazy requests borrow an executor only while the request is alive.
use crate::{Value, postgres::Statement};
use std::{
    future::{Future, IntoFuture},
    pin::Pin,
};
pub type PgFuture<'a, T> = Pin<Box<dyn Future<Output = Result<T, String>> + Send + 'a>>;
pub type Rows = Vec<Vec<Value>>;
pub trait PgExecutor: Send {
    fn execute<'a>(&'a mut self, stmt: &'a Statement) -> PgFuture<'a, Rows>;
}
type Decode<T> = Box<dyn FnOnce(&Statement, Rows) -> Result<T, String> + Send>;
pub struct Pending<T> {
    statement: Result<Statement, String>,
    decode: Decode<T>,
    executor: Option<Box<dyn PgExecutor>>,
}
pub struct Bound<'a, T> {
    pending: Pending<T>,
    executor: &'a mut dyn PgExecutor,
}
impl<T> Pending<T> {
    pub fn new(
        statement: Result<Statement, String>,
        decode: impl FnOnce(&Statement, Rows) -> Result<T, String> + Send + 'static,
    ) -> Self {
        Self {
            statement,
            decode: Box::new(decode),
            executor: None,
        }
    }
    /// Own a clone of a pool or another executor for a directly awaitable request.
    pub fn with_pool(mut self, pool: impl PgExecutor + 'static) -> Self {
        self.executor = Some(Box::new(pool));
        self
    }
    pub fn with_tx(self, tx: &mut impl PgExecutor) -> Bound<'_, T> {
        Bound {
            pending: self,
            executor: tx,
        }
    }
    pub fn with_connection(self, db: &mut impl PgExecutor) -> Bound<'_, T> {
        self.with_tx(db)
    }
}
impl<T: Send + 'static> IntoFuture for Pending<T> {
    type Output = Result<T, String>;
    type IntoFuture = PgFuture<'static, T>;
    fn into_future(self) -> Self::IntoFuture {
        Box::pin(async move {
            let mut executor = self.executor.ok_or("Missing PostgreSQL executor")?;
            let stmt = self.statement?;
            let rows = executor.execute(&stmt).await?;
            (self.decode)(&stmt, rows)
        })
    }
}
impl<'a, T: Send + 'a> IntoFuture for Bound<'a, T> {
    type Output = Result<T, String>;
    type IntoFuture = PgFuture<'a, T>;
    fn into_future(self) -> Self::IntoFuture {
        Box::pin(async move {
            let stmt = self.pending.statement?;
            let rows = self.executor.execute(&stmt).await?;
            (self.pending.decode)(&stmt, rows)
        })
    }
}
pub fn decision(_: &Statement, rows: Rows) -> Result<bool, String> {
    match rows.first().map(Vec::as_slice) {
        Some([Value::Boolean(b)]) => Ok(*b),
        _ => Err("Expected a boolean decision".into()),
    }
}
#[cfg(feature = "sqlx-postgres")]
impl PgExecutor for sqlx::PgConnection {
    fn execute<'a>(&'a mut self, stmt: &'a Statement) -> PgFuture<'a, Rows> {
        Box::pin(stmt.execute_pg(self))
    }
}
#[cfg(feature = "sqlx-postgres")]
impl PgExecutor for sqlx::Transaction<'_, sqlx::Postgres> {
    fn execute<'a>(&'a mut self, stmt: &'a Statement) -> PgFuture<'a, Rows> {
        Box::pin(stmt.execute_pg(self))
    }
}
#[cfg(feature = "sqlx-postgres")]
impl PgExecutor for sqlx::PgPool {
    fn execute<'a>(&'a mut self, stmt: &'a Statement) -> PgFuture<'a, Rows> {
        Box::pin(async move {
            let mut conn = self.acquire().await.map_err(|e| e.to_string())?;
            stmt.execute_pg(&mut conn).await
        })
    }
}
#[cfg(feature = "tokio-postgres")]
async fn execute_tokio(
    db: &impl tokio_postgres::GenericClient,
    stmt: &Statement,
) -> Result<Rows, String> {
    use tokio_postgres::types::{ToSql, Type};
    let args = stmt
        .params
        .iter()
        .map(|v| -> Result<Box<dyn ToSql + Sync + Send>, String> {
            Ok(match v {
                Value::Int64(n) => Box::new(*n),
                Value::Boolean(b) => Box::new(*b),
                Value::String(s) => Box::new(s.clone()),
                Value::Array(items) => match items.first() {
                    Some(Value::Int64(_)) => Box::new(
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
                    Some(Value::String(_)) => Box::new(
                        items
                            .iter()
                            .map(|v| {
                                if let Value::String(s) = v {
                                    Ok(s.clone())
                                } else {
                                    Err("Mixed array")
                                }
                            })
                            .collect::<Result<Vec<_>, _>>()?,
                    ),
                    Some(Value::Boolean(_)) => Box::new(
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
            })
        })
        .collect::<Result<Vec<_>, _>>()?;
    let refs = args
        .iter()
        .map(|v| v.as_ref() as &(dyn ToSql + Sync))
        .collect::<Vec<_>>();
    let rows = db
        .query(&stmt.sql, &refs)
        .await
        .map_err(|e| e.to_string())?;
    rows.iter()
        .map(|r| {
            r.columns()
                .iter()
                .enumerate()
                .map(|(i, c)| {
                    match *c.type_() {
                        Type::BOOL => r.try_get(i).map(Value::Boolean),
                        Type::INT8 => r.try_get(i).map(Value::Int64),
                        Type::INT4 => r.try_get::<_, i32>(i).map(|v| Value::Int64(v.into())),
                        Type::UUID => r
                            .try_get::<_, uuid::Uuid>(i)
                            .map(|v| Value::String(v.to_string())),
                        Type::JSONB | Type::JSON => r
                            .try_get::<_, serde_json::Value>(i)
                            .map(|v| Value::String(v.to_string())),
                        _ => r.try_get(i).map(Value::String),
                    }
                    .map_err(|e| e.to_string())
                })
                .collect()
        })
        .collect()
}
#[cfg(feature = "tokio-postgres")]
impl PgExecutor for tokio_postgres::Client {
    fn execute<'a>(&'a mut self, stmt: &'a Statement) -> PgFuture<'a, Rows> {
        Box::pin(execute_tokio(self, stmt))
    }
}
#[cfg(feature = "tokio-postgres")]
impl PgExecutor for tokio_postgres::Transaction<'_> {
    fn execute<'a>(&'a mut self, stmt: &'a Statement) -> PgFuture<'a, Rows> {
        Box::pin(execute_tokio(self, stmt))
    }
}
#[cfg(feature = "deadpool")]
impl PgExecutor for deadpool_postgres::Pool {
    fn execute<'a>(&'a mut self, stmt: &'a Statement) -> PgFuture<'a, Rows> {
        Box::pin(async move {
            let conn = self.get().await.map_err(|e| e.to_string())?;
            execute_tokio(&**conn, stmt).await
        })
    }
}
#[cfg(feature = "deadpool")]
impl PgExecutor for deadpool_postgres::Transaction<'_> {
    fn execute<'a>(&'a mut self, stmt: &'a Statement) -> PgFuture<'a, Rows> {
        Box::pin(execute_tokio(&**self, stmt))
    }
}
#[cfg(feature = "compiler")]
mod dynamic {
    use super::*;
    use crate::{
        AuthorizationClient as Compiler, BindingRow, Fact, FromVerdictRow,
        GeneralClient as General, GroundTerm, Inputs, Query, Term,
    };
    #[derive(Clone)]
    pub struct AuthorizationClient(Compiler);
    #[derive(Clone)]
    pub struct GeneralClient(General);
    impl AuthorizationClient {
        pub fn new(source: &str) -> Result<Self, String> {
            Compiler::postgres(source).map(Self)
        }
        pub async fn verify_tables(&self, db: &mut impl PgExecutor) -> Result<(), String> {
            self.general().verify_tables(db).await
        }
        pub fn general(&self) -> GeneralClient {
            GeneralClient(self.0.general().clone())
        }
        pub fn sql(&self) -> crate::Sql<'_> {
            self.0.sql()
        }
        pub fn authorize(
            &self,
            actor: GroundTerm,
            action: &str,
            resource: GroundTerm,
            inputs: &Inputs,
        ) -> Pending<bool> {
            Pending::new(self.0.authorize(actor, action, resource, inputs), decision)
        }
        pub fn enumerate(
            &self,
            actor: GroundTerm,
            action: &str,
            ty: &str,
            inputs: &Inputs,
        ) -> Pending<Vec<GroundTerm>> {
            Pending::new(self.0.enumerate(actor, action, ty, inputs), |stmt, rows| {
                rows.iter()
                    .map(|r| stmt.decode(r).map(|mut v| v.remove(0)))
                    .collect()
            })
        }
        pub fn filter(
            &self,
            actor: GroundTerm,
            action: &str,
            ty: &str,
            candidates: Vec<GroundTerm>,
            inputs: &Inputs,
        ) -> Pending<Vec<GroundTerm>> {
            let statement = self.0.filter(actor, action, ty, candidates.clone(), inputs);
            Pending::new(statement, move |stmt, rows| {
                let allowed = rows
                    .iter()
                    .map(|r| stmt.decode(r).map(|mut v| v.remove(0)))
                    .collect::<Result<std::collections::BTreeSet<_>, _>>()?;
                Ok(candidates
                    .into_iter()
                    .filter(|v| allowed.contains(v))
                    .collect())
            })
        }
    }
    impl GeneralClient {
        pub fn new(source: &str) -> Result<Self, String> {
            General::postgres(source).map(Self)
        }
        pub fn prove(&self, goal: &Fact, inputs: &Inputs) -> Pending<Option<Vec<Fact>>> {
            Pending::new(self.0.prove(goal, inputs), |stmt, rows| stmt.witness(&rows))
        }
        pub fn query_as<T: Send + 'static + for<'r> FromVerdictRow<'r>>(
            &self,
            query: &Query,
            inputs: &Inputs,
        ) -> Pending<Vec<T>> {
            let statement = self.0.query(query, inputs);
            let query = query.clone();
            Pending::new(statement, move |stmt, rows| {
                rows.iter()
                    .map(|raw| {
                        let mut values = stmt.decode(raw)?.into_iter();
                        let mut row = BindingRow::new();
                        for term in &query.predicate().terms {
                            if let Term::Variable { name, .. } = term {
                                if !row.contains_key(name) {
                                    row.insert(
                                        name.clone(),
                                        values.next().ok_or("Missing binding")?,
                                    );
                                }
                            }
                        }
                        T::from_verdict_row(&row, query.projection()).map_err(|e| e.to_string())
                    })
                    .collect()
            })
        }
        pub async fn verify_tables(&self, db: &mut impl PgExecutor) -> Result<(), String> {
            for (table, name, ty) in self.0.mapped_columns() {
                let stmt=Statement{sql:"SELECT atttypid::regtype::text FROM pg_catalog.pg_attribute WHERE attrelid = pg_catalog.to_regclass($1) AND attnum > 0 AND NOT attisdropped AND attname = $2".into(),params:vec![Value::String(crate::postgres::relation(table)),Value::String(name.into())],columns:vec![]};
                let rows = db.execute(&stmt).await?;
                let expected = match ty {
                    "int" => "integer",
                    "bool" => "boolean",
                    "varchar" => "character varying",
                    "timestamptz:s" | "timestamptz:ms" => "timestamp with time zone",
                    s => s,
                };
                if rows.first().and_then(|r| r.first()) != Some(&Value::String(expected.into())) {
                    return Err(format!("Expected {table}.{name} to be {expected}"));
                }
            }
            Ok(())
        }
    }
}
#[cfg(feature = "compiler")]
pub use dynamic::*;
