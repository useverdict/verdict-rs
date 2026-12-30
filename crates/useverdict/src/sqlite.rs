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
    /// Decode the first witness and return its facts in dependency order.
    /// A missing row means the goal has no proof.
    pub fn witness(&self, rows: &[Vec<Value>]) -> Result<Option<Vec<crate::Fact>>, String> {
        decode_witness(rows, &|tag, value| {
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

#[cfg(feature = "rusqlite")]
pub fn parameter(v: &Value) -> rusqlite::types::Value {
    use rusqlite::types::Value as Sql;
    match v {
        Value::String(s) => Sql::Text(s.clone()),
        Value::Int64(n) => Sql::Integer(*n),
        Value::Array(_) => Sql::Null,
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
        use sqlx::{Row, TypeInfo, ValueRef};
        let mut query = sqlx::query(&self.sql);
        for value in &self.params {
            query = match value {
                Value::String(s) => query.bind(s),
                Value::Int64(n) => query.bind(*n),
                Value::Array(_) => return Err("Unexpected array".into()),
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
        ("boolean", Value::Int64(n)) if n == 0 || n == 1 => {
            Ok(GroundTerm::Constant(Value::Boolean(n == 1)))
        }
        (_, v) => GroundTerm::from_parts(ty, v),
    }
}

pub(crate) fn decode_witness(
    rows: &[Vec<Value>],
    decode: &impl Fn(&serde_json::Value, Value) -> Result<GroundTerm, String>,
) -> Result<Option<Vec<crate::Fact>>, String> {
    let Some(row) = rows.first() else {
        return Ok(None);
    };
    let [Value::String(tree)] = row.as_slice() else {
        return Err("Invalid proof result".into());
    };
    let tree = serde_json::from_str(tree).map_err(|e| e.to_string())?;
    let mut steps = vec![];
    proof_steps(decode, &tree, &mut steps)?;
    Ok(Some(steps))
}

fn proof_steps(
    decode: &impl Fn(&serde_json::Value, Value) -> Result<GroundTerm, String>,
    tree: &serde_json::Value,
    steps: &mut Vec<crate::Fact>,
) -> Result<(), String> {
    let (root, children) = tree
        .as_array()
        .and_then(|nodes| nodes.split_first())
        .ok_or("Empty proof tree")?;
    for child in children {
        proof_steps(decode, child, steps)?;
    }
    let (name, fields) = root
        .as_array()
        .and_then(|fields| fields.split_first())
        .ok_or("Invalid proof step")?;
    if fields.len() % 2 != 0 {
        return Err("Incomplete proof term".into());
    }
    let mut terms = vec![];
    for pair in fields.chunks_exact(2) {
        let value = if let Some(b) = pair[1].as_bool() {
            Value::Boolean(b)
        } else if let Some(n) = pair[1].as_i64() {
            Value::Int64(n)
        } else {
            Value::String(pair[1].as_str().ok_or("Invalid proof payload")?.into())
        };
        terms.push(decode(&pair[0], value)?);
    }
    steps.push(crate::Fact {
        name: name.as_str().ok_or("Invalid proof predicate")?.into(),
        terms,
    });
    Ok(())
}
