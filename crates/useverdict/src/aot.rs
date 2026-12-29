//! Runtime support for generated PostgreSQL clients.
use crate::{
    GroundTerm, Value,
    postgres::{Pending, PgExecutor, Statement},
};
use std::collections::{BTreeMap, BTreeSet};
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TableMismatch {
    pub table: String,
    pub column: String,
    pub expected: String,
    pub actual: Option<String>,
}
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Error {
    Denied { operation: &'static str },
    Backend(String),
    InvalidInput(String),
    Decode(String),
    TableVerification(Vec<TableMismatch>),
    UnsupportedFragment(String),
}
impl std::fmt::Display for Error {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Denied { operation } => write!(f, "Authorization denied for {operation}"),
            Self::Backend(s)
            | Self::InvalidInput(s)
            | Self::Decode(s)
            | Self::UnsupportedFragment(s) => f.write_str(s),
            Self::TableVerification(issues) => {
                for issue in issues {
                    writeln!(
                        f,
                        "Expected {}.{} to be {}, found {}",
                        issue.table,
                        issue.column,
                        issue.expected,
                        issue.actual.as_deref().unwrap_or("missing")
                    )?;
                }
                Ok(())
            }
        }
    }
}
impl std::error::Error for Error {}
impl From<String> for Error {
    fn from(message: String) -> Self {
        Self::Backend(message)
    }
}
impl From<Error> for String {
    fn from(error: Error) -> Self {
        error.to_string()
    }
}
pub type Request<T> = Pending<T, Error>;

pub async fn verify_tables<'a>(
    db: &mut impl PgExecutor,
    columns: impl IntoIterator<Item = (&'a str, &'a str, &'a str)>,
) -> Result<(), Error> {
    let mut tables = BTreeMap::new();
    let mut issues = Vec::new();
    for (table, name, ty) in columns {
        if !tables.contains_key(table) {
            let statement=Statement{
                sql:"SELECT attname::text, atttypid::regtype::text FROM pg_catalog.pg_attribute WHERE attrelid = pg_catalog.to_regclass($1) AND attnum > 0 AND NOT attisdropped".into(),
                params:vec![Value::String(crate::postgres::relation(table))],
                columns:vec![],
            };
            let mut actual = BTreeMap::new();
            for row in db.execute(&statement).await? {
                let [Value::String(name), Value::String(ty)] = row.as_slice() else {
                    return Err(Error::Decode("Invalid pg_attribute row".into()));
                };
                actual.insert(name.clone(), ty.clone());
            }
            tables.insert(table, actual);
        }
        let expected = match ty {
            "int" => "integer",
            "bool" => "boolean",
            "varchar" => "character varying",
            "timestamptz:s" | "timestamptz:ms" => "timestamp with time zone",
            other => other,
        };
        let actual = tables[table].get(name);
        if actual.map(String::as_str) != Some(expected) {
            issues.push(TableMismatch {
                table: table.into(),
                column: name.into(),
                expected: expected.into(),
                actual: actual.cloned(),
            });
        }
    }
    if issues.is_empty() {
        Ok(())
    } else {
        Err(Error::TableVerification(issues))
    }
}

#[doc(hidden)]
pub fn check(statement: Result<Statement, Error>) -> Request<bool> {
    Pending::new(statement, |s, rows| {
        crate::postgres::decision(s, rows).map_err(Error::Decode)
    })
}
#[doc(hidden)]
pub fn enforce(statement: Result<Statement, Error>, operation: &'static str) -> Request<()> {
    Pending::new(statement, move |s, rows| {
        if crate::postgres::decision(s, rows).map_err(Error::Decode)? {
            Ok(())
        } else {
            Err(Error::Denied { operation })
        }
    })
}
#[doc(hidden)]
pub fn bindings(
    statement: Result<Statement, Error>,
    projection: &'static [usize],
) -> Request<Vec<Vec<GroundTerm>>> {
    Pending::new(statement, move |stmt, rows| {
        rows.iter()
            .map(|raw| {
                let values = stmt.decode(raw).map_err(Error::Decode)?;
                projection
                    .iter()
                    .map(|i| {
                        values
                            .get(*i)
                            .cloned()
                            .ok_or_else(|| Error::Decode("Missing binding".into()))
                    })
                    .collect()
            })
            .collect()
    })
}
#[doc(hidden)]
pub fn ids<T: Ord + Send + 'static>(
    statement: Result<Statement, Error>,
    wrap: fn(String) -> T,
    candidates: Option<Vec<T>>,
) -> Request<Vec<T>> {
    Pending::new(statement, move |_, rows| {
        let allowed = rows
            .into_iter()
            .map(|row| match row.as_slice() {
                [Value::String(id)] => Ok(wrap(id.clone())),
                _ => Err(Error::Decode("Expected a resource identifier".into())),
            })
            .collect::<Result<BTreeSet<_>, _>>()?;
        Ok(match candidates {
            Some(ids) => ids.into_iter().filter(|id| allowed.contains(id)).collect(),
            None => allowed.into_iter().collect(),
        })
    })
}
#[derive(Clone, Copy, Debug)]
pub struct Column<'a> {
    pub alias: &'a str,
    pub name: &'a str,
}
impl Column<'_> {
    pub fn sql(self) -> Result<String, Error> {
        if [self.alias, self.name]
            .iter()
            .any(|s| s.is_empty() || s.contains('\0') || s.len() > 63)
        {
            return Err(Error::InvalidInput("Invalid PostgreSQL column".into()));
        }
        Ok(format!(
            "{}.{}",
            crate::sqlite::quote(self.alias),
            crate::sqlite::quote(self.name)
        ))
    }
}

/// Rebind generated SQL without interpreting user values as SQL text.
#[doc(hidden)]
pub fn statement(
    sql: &str,
    params: Vec<Value>,
    columns: &[&str],
    arrays: &[&str],
) -> Result<Statement, Error> {
    let mut result = Statement {
        sql: sql.into(),
        params,
        columns: columns.iter().map(|s| s.to_string()).collect(),
    };
    if result
        .params
        .iter()
        .any(|v| matches!(v,Value::Array(items) if items.is_empty()))
    {
        // Drivers infer array element types from the first element.
        let mut slots = Vec::new();
        let mut kept = Vec::new();
        for (i, v) in result.params.into_iter().enumerate() {
            if matches!(&v,Value::Array(items) if items.is_empty()) {
                let ty = arrays
                    .get(i)
                    .filter(|ty| matches!(**ty, "text" | "boolean" | "bigint"))
                    .ok_or_else(|| Error::InvalidInput("Missing array type".into()))?;
                slots.push(format!("ARRAY[]::{ty}[]"));
            } else {
                kept.push(v);
                slots.push(format!("${}", kept.len()));
            }
        }
        result.sql = replace_slots(sql, &slots)?;
        result.params = kept;
    }
    Ok(result)
}
fn replace_slots(sql: &str, slots: &[String]) -> Result<String, Error> {
    let mut out = String::new();
    let mut last = 0;
    for token in crate::sql_tokens::tokenize(sql).map_err(Error::InvalidInput)? {
        let Some(n) = token
            .strip_prefix('$')
            .and_then(|s| s.parse::<usize>().ok())
        else {
            continue;
        };
        let pos = token.as_ptr() as usize - sql.as_ptr() as usize;
        out.push_str(&sql[last..pos]);
        out.push_str(
            slots
                .get(n.wrapping_sub(1))
                .ok_or_else(|| Error::InvalidInput("Invalid SQL bind slot".into()))?,
        );
        last = pos + token.len();
    }
    out.push_str(&sql[last..]);
    Ok(out)
}
impl Statement {
    /// Append a fragment and shift its bind slots past the existing parameters.
    pub fn append_fragment(&mut self, fragment: &Statement) -> Result<(), Error> {
        let slots = (1..=fragment.params.len())
            .map(|n| format!("${}", self.params.len() + n))
            .collect::<Vec<_>>();
        let sql = replace_slots(&fragment.sql, &slots)?;
        self.sql.push_str(&sql);
        self.params.extend_from_slice(&fragment.params);
        Ok(())
    }
}
#[doc(hidden)]
pub fn outer(
    mut stmt: Statement,
    actor: Option<Column<'_>>,
    resource: Column<'_>,
) -> Result<Statement, Error> {
    let mut sql = String::new();
    let mut last = 0;
    let tokens = crate::sql_tokens::tokenize(&stmt.sql).map_err(Error::InvalidInput)?;
    // A host alias must remain visible from the correlated subquery.
    for column in actor.into_iter().chain([resource]) {
        let alias = crate::sqlite::quote(column.alias);
        if tokens
            .windows(2)
            .any(|pair| pair[0] == "AS" && pair[1] == alias)
            || tokens.contains(&column.alias)
        {
            return Err(Error::InvalidInput(format!(
                "Host alias {} conflicts with a generated identifier",
                column.alias
            )));
        }
    }
    for token in tokens {
        let column = match token {
            "\"__verdict_actor\"" => actor,
            "\"__verdict_resource\"" => Some(resource),
            _ => continue,
        };
        let column = column.ok_or_else(|| Error::InvalidInput("Missing actor column".into()))?;
        let pos = token.as_ptr() as usize - stmt.sql.as_ptr() as usize;
        sql.push_str(&stmt.sql[last..pos]);
        column.sql()?;
        sql.push_str(&crate::sqlite::quote(column.alias));
        last = pos + token.len();
        if stmt.sql[last..].starts_with(".\"__verdict_id\"") {
            last += ".\"__verdict_id\"".len();
            sql.push('.');
            sql.push_str(&crate::sqlite::quote(column.name));
        }
    }
    sql.push_str(&stmt.sql[last..]);
    stmt.sql = format!("({sql})");
    Ok(stmt)
}
#[doc(hidden)]
pub fn integer(value: Value) -> Result<i64, Error> {
    match value {
        Value::Int64(n) => Ok(n),
        _ => Err(Error::Decode("Expected integer".into())),
    }
}
#[doc(hidden)]
pub fn boolean(value: Value) -> Result<bool, Error> {
    match value {
        Value::Boolean(b) => Ok(b),
        _ => Err(Error::Decode("Expected boolean".into())),
    }
}
#[doc(hidden)]
pub fn text(value: Value) -> Result<String, Error> {
    match value {
        Value::String(s) => Ok(s),
        _ => Err(Error::Decode("Expected text".into())),
    }
}

#[doc(hidden)]
pub fn operand(column: Column<'_>, uuid: bool, stmt: &Statement) -> Result<String, Error> {
    let mut sql = column.sql()?;
    if uuid && !stmt.params.is_empty() {
        sql.push_str("::uuid");
    } else {
        sql.push_str(" COLLATE \"C\"");
    }
    Ok(sql)
}
