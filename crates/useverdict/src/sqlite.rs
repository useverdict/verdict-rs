//! SQLite rendering and execution for structured SQL plans.

use crate::{GroundTerm, Value};

pub fn quote(name: &str) -> String {
    format!("\"{}\"", name.replace('"', "\"\""))
}

#[cfg(feature = "compiler")]
pub use crate::emit::emit;

#[derive(Clone, Debug)]
pub struct Statement {
    pub sql: String,
    pub params: Vec<Value>,
    pub columns: Vec<String>,
}
impl Statement {
    /// Decode the shortest witness and return its facts in dependency order.
    /// A missing row means the goal has no proof.
    pub fn witness(&self, rows: &[Vec<Value>]) -> Result<Option<Vec<crate::Fact>>, String> {
        self.proof_rows(rows, false)
    }

    /// Decode a positive certificate, retaining the assumptions used by its winning derivation.
    pub fn proof_witness(
        &self,
        rows: &[Vec<Value>],
    ) -> Result<Option<crate::ProofWitness>, String> {
        crate::witness::decode_proof(rows, true, &|tag, value| {
            decode_value(tag.as_str().ok_or("Invalid proof type")?, value)
        })
    }

    /// Decode a certificate using only positive atom derivations.
    #[doc(hidden)]
    pub fn positive_witness(
        &self,
        rows: &[Vec<Value>],
    ) -> Result<Option<Vec<crate::Fact>>, String> {
        self.proof_rows(rows, true)
    }

    fn proof_rows(
        &self,
        rows: &[Vec<Value>],
        positive: bool,
    ) -> Result<Option<Vec<crate::Fact>>, String> {
        decode_witness(rows, positive, &|tag, value| {
            decode_value(tag.as_str().ok_or("Invalid proof type")?, value)
        })
    }

    pub fn decode(&self, raw: &[Value]) -> Result<Vec<GroundTerm>, String> {
        let mut cells = raw.iter();
        self.columns
            .iter()
            .map(|ty| {
                let ty = if ty.is_empty() {
                    match cells.next() {
                        Some(Value::String(tag)) => tag.as_str(),
                        _ => return Err("Missing result type".into()),
                    }
                } else {
                    ty
                };
                decode_value(ty, cells.next().ok_or("Missing result value")?.clone())
            })
            .collect()
    }
}

#[cfg(any(feature = "rusqlite", feature = "sqlx-sqlite"))]
fn context_json(values: &[Value]) -> String {
    fn json(v: &Value) -> serde_json::Value {
        match v {
            Value::String(s) => serde_json::Value::from(s.clone()),
            Value::Int64(n) => serde_json::Value::from(*n),
            Value::Boolean(b) => serde_json::Value::from(*b),
            Value::Array(items) => serde_json::Value::Array(items.iter().map(json).collect()),
        }
    }
    serde_json::Value::Array(values.iter().map(json).collect()).to_string()
}

#[cfg(feature = "rusqlite")]
pub fn parameter(v: &Value) -> rusqlite::types::Value {
    use rusqlite::types::Value as Sql;
    match v {
        Value::String(s) => Sql::Text(s.clone()),
        Value::Int64(n) => Sql::Integer(*n),
        Value::Array(values) => Sql::Text(context_json(values)),
        Value::Boolean(b) => Sql::Integer(i64::from(*b)),
    }
}
#[cfg(feature = "rusqlite")]
impl Statement {
    pub fn execute(&self, db: &rusqlite::Connection) -> Result<Vec<Vec<Value>>, String> {
        let mut stmt = db
            .prepare_cached(&self.sql)
            .map_err(|e| format!("{e}: {}", self.sql))?;
        let count = stmt.column_count();
        let proof = count == 2 && stmt.column_name(0).ok() == Some("vertex");
        let mut rows = stmt
            .query(rusqlite::params_from_iter(
                self.params.iter().map(parameter),
            ))
            .map_err(|e| e.to_string())?;
        let mut result = Vec::new();
        while let Some(row) = rows.next().map_err(|e| e.to_string())? {
            let mut values = Vec::with_capacity(count);
            for i in 0..count {
                use rusqlite::types::ValueRef;
                values.push(match row.get_ref(i).map_err(|e| e.to_string())? {
                    ValueRef::Text(s) => {
                        Value::String(std::str::from_utf8(s).map_err(|e| e.to_string())?.into())
                    }
                    ValueRef::Null if i == 0 && proof => Value::String(String::new()),
                    ValueRef::Integer(n) => Value::Int64(n),
                    _ => return Err("Unexpected SQLite result type".into()),
                });
            }
            result.push(values);
        }
        Ok(result)
    }
    pub fn explain(&self, db: &rusqlite::Connection) -> Result<Vec<String>, String> {
        let mut stmt = db
            .prepare(&format!("EXPLAIN QUERY PLAN {}", self.sql))
            .map_err(|e| e.to_string())?;
        stmt.query_map(
            rusqlite::params_from_iter(self.params.iter().map(parameter)),
            |row| row.get(3),
        )
        .map_err(|e| e.to_string())?
        .collect::<Result<_, _>>()
        .map_err(|e| e.to_string())
    }
}

#[cfg(feature = "sqlx-sqlite")]
impl Statement {
    pub async fn execute_async(
        &self,
        db: &mut sqlx::SqliteConnection,
    ) -> Result<Vec<Vec<Value>>, String> {
        use sqlx::{Column, Row, TypeInfo, ValueRef};
        let mut query = sqlx::query(&self.sql);
        for value in &self.params {
            query = match value {
                Value::String(s) => query.bind(s),
                Value::Int64(n) => query.bind(*n),
                Value::Array(values) => query.bind(context_json(values)),
                Value::Boolean(b) => query.bind(*b),
            };
        }
        query
            .fetch_all(db)
            .await
            .map_err(|e| e.to_string())?
            .into_iter()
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
                            "TEXT" => row.try_get(i).map(Value::String),
                            "INTEGER" | "BOOLEAN" => row.try_get(i).map(Value::Int64),
                            _ => return Err("Unexpected SQLite result type".into()),
                        }
                        .map_err(|e| e.to_string())
                    })
                    .collect()
            })
            .collect()
    }
}

#[cfg(feature = "rusqlite")]
pub struct SqliteSplitFactStore<'a> {
    db: &'a rusqlite::Connection,
}
#[cfg(feature = "rusqlite")]
impl<'a> SqliteSplitFactStore<'a> {
    pub fn create(db: &'a rusqlite::Connection) -> Result<Self, String> {
        db.execute_batch("CREATE TABLE IF NOT EXISTS verdict_facts (
        predicate TEXT NOT NULL, t0_typeCode TEXT, t0_value, t1_typeCode TEXT, t1_value, t2_typeCode TEXT, t2_value);
        CREATE INDEX IF NOT EXISTS verdict_facts_first ON verdict_facts(predicate,t0_typeCode,t0_value);
        CREATE INDEX IF NOT EXISTS verdict_facts_second ON verdict_facts(predicate,t1_typeCode,t1_value);
        CREATE INDEX IF NOT EXISTS verdict_facts_third ON verdict_facts(predicate,t2_typeCode,t2_value);").map_err(|e|e.to_string())?;
        Ok(Self { db })
    }
    pub fn insert(&self, fact: &crate::Fact) -> Result<(), String> {
        if fact.terms.len() > 3 {
            return Err("Expected at most three terms".into());
        }
        let mut params = vec![rusqlite::types::Value::Text(fact.name.clone())];
        for term in &fact.terms {
            params.push(term.type_name().to_owned().into());
            params.push(parameter(&term.value()));
        }
        params.resize(7, rusqlite::types::Value::Null);
        self.db
            .execute(
                "INSERT INTO verdict_facts VALUES (?1,?2,?3,?4,?5,?6,?7)",
                rusqlite::params_from_iter(params),
            )
            .map_err(|e| e.to_string())?;
        Ok(())
    }
}

pub fn decode_value(ty: &str, value: Value) -> Result<GroundTerm, String> {
    match (ty, value) {
        ("int", Value::String(text)) => text
            .parse::<i64>()
            .map(|n| GroundTerm::Constant(Value::Int64(n)))
            .map_err(|e| e.to_string()),
        ("boolean", Value::Int64(n)) if n == 0 || n == 1 => {
            Ok(GroundTerm::Constant(Value::Boolean(n == 1)))
        }
        (_, v) => GroundTerm::from_parts(ty, v),
    }
}

pub(crate) use crate::witness::decode_witness;
