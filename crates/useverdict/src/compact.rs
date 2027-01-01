use crate::{GroundTerm, Value};
use std::collections::{HashMap, HashSet};
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PredicateKey {
    pub name: String,
    pub arity: usize,
}
pub const FIRST_IDENTITY_CODE: i64 = 16;
pub const MAX_IDENTITY_CODE: i64 = 2_147_483_647;
pub const MAX_FACT_ID: i64 = 9_007_199_254_740_991;

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum TermEncoding {
    CompactV1,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct IdentityAssignment {
    pub code: i64,
    pub type_name: String,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct IdentityCodecSnapshot {
    entries: Vec<IdentityAssignment>,
    next_code: i64,
}

impl IdentityCodecSnapshot {
    pub fn new(entries: Vec<IdentityAssignment>, next_code: i64) -> Self {
        Self { entries, next_code }
    }
    pub fn entries(&self) -> &[IdentityAssignment] {
        &self.entries
    }
    pub fn next_code(&self) -> i64 {
        self.next_code
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TermColumns {
    pub type_code: String,
    pub value: String,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PredicateTable {
    pub predicate: PredicateKey,
    pub table: String,
    pub fact_id_column: String,
    pub fixed_column: String,
    pub terms: Vec<TermColumns>,
}

#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct SqliteMetadata {
    pub version: String,
    pub source_id: String,
}

#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct RecursiveCapabilities {
    pub supported: bool,
    pub max_recursive_references: usize,
    pub recursive_reference_in_subquery: bool,
    pub mutual_recursion: bool,
    pub compound_recursive_terms: bool,
}

#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct SqliteLimits {
    pub max_parameters: usize,
    pub max_compound_terms: usize,
    pub max_sql_bytes: usize,
    pub max_columns: usize,
}

#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct StoreCapabilities {
    pub sqlite: SqliteMetadata,
    pub recursion: RecursiveCapabilities,
    pub limits: SqliteLimits,
    pub json: bool,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum SnapshotVisibility {
    Committed,
    TransactionLocal { transaction_id: u64 },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct StoreSnapshotData {
    pub encoding: TermEncoding,
    pub allocation_version: u32,
    pub identity_codec: IdentityCodecSnapshot,
    pub tables: Vec<PredicateTable>,
    pub capabilities: StoreCapabilities,
    pub compatibility_identity: String,
    pub schema_revision: String,
    pub visibility: SnapshotVisibility,
}

#[derive(Debug, Clone, PartialEq, Eq)]
/// Immutable metadata descriptor; the store validates persisted data before publication.
pub struct StoreSnapshot {
    data: StoreSnapshotData,
}

impl StoreSnapshot {
    pub fn new(data: StoreSnapshotData) -> Self {
        Self { data }
    }
    /// Stable compiler metadata, excluding operation visibility and its derived compatibility label.
    /// Matching descriptors do not authenticate a caller's adapter or fact contents.
    pub fn compiler_key(&self) -> String {
        let data = &self.data;
        format!(
            "metadata-v1:{:?}:{:?}:{:?}:{:?}:{:?}:{:?}",
            data.encoding,
            data.allocation_version,
            data.identity_codec,
            data.tables,
            data.capabilities,
            data.schema_revision
        )
    }
    /// Neutral metadata for retained templates; each operation must attach its own snapshot.
    pub fn compiler_template(&self) -> Self {
        let mut data = self.data.clone();
        data.visibility = SnapshotVisibility::Committed;
        data.compatibility_identity = self.compiler_key();
        Self::new(data)
    }
    pub fn data(&self) -> &StoreSnapshotData {
        &self.data
    }
}

#[derive(Debug, Clone)]
pub struct EvaluationCodec {
    snapshot: IdentityCodecSnapshot,
    by_type: HashMap<String, i64>,
    by_code: HashMap<i64, String>,
}

pub(crate) fn sorted_names(names: &[String]) -> Vec<String> {
    let mut names = names.to_vec();
    names.sort_by(|a, b| a.encode_utf16().cmp(b.encode_utf16()));
    names.dedup();
    names
}
pub(crate) fn validate(snapshot: &IdentityCodecSnapshot) -> Result<IdentityCodecSnapshot, String> {
    let mut entries = snapshot.entries().to_vec();
    entries.sort_by_key(|e| e.code);
    let mut names = HashSet::new();
    if !(FIRST_IDENTITY_CODE..=MAX_IDENTITY_CODE + 1).contains(&snapshot.next_code()) {
        return Err(String::from("Invalid identity codec allocator state"));
    }
    for (i, entry) in entries.iter().enumerate() {
        if entry.code != FIRST_IDENTITY_CODE + i as i64
            || entry.code > MAX_IDENTITY_CODE
            || !names.insert(&entry.type_name)
        {
            return Err(String::from("Invalid identity codec assignments"));
        }
        validate_identity_type(&entry.type_name)?;
    }
    if snapshot.next_code() != FIRST_IDENTITY_CODE + entries.len() as i64 {
        return Err(String::from("Identity assignments must be contiguous"));
    }
    Ok(IdentityCodecSnapshot::new(entries, snapshot.next_code()))
}
impl EvaluationCodec {
    pub fn from_snapshot(
        snapshot: &IdentityCodecSnapshot,
        identity_names: &[String],
    ) -> Result<Self, String> {
        let snapshot = validate(snapshot)?;
        let mut by_type = HashMap::new();
        let mut by_code = HashMap::new();
        for entry in snapshot.entries() {
            by_type.insert(entry.type_name.clone(), entry.code);
            by_code.insert(entry.code, entry.type_name.clone());
        }
        let missing = sorted_names(identity_names)
            .into_iter()
            .filter(|name| !by_type.contains_key(name))
            .collect::<Vec<_>>();
        for (i, name) in missing.into_iter().enumerate() {
            validate_identity_type(&name)?;
            let code = i64::try_from(i)
                .ok()
                .and_then(|offset| snapshot.next_code().checked_add(offset))
                .filter(|code| *code <= MAX_IDENTITY_CODE)
                .ok_or_else(|| String::from("Evaluation identity codec exhausted"))?;
            by_type.insert(name.clone(), code);
            by_code.insert(code, name);
        }
        Ok(Self {
            snapshot,
            by_type,
            by_code,
        })
    }
    pub fn snapshot(&self) -> &IdentityCodecSnapshot {
        &self.snapshot
    }
    /// Capture compatibility metadata without allocating persisted identity codes.
    pub fn identity_assignments(&self) -> std::collections::BTreeMap<String, i64> {
        self.by_type
            .iter()
            .map(|(name, code)| (name.clone(), *code))
            .collect()
    }
    pub fn type_code(&self, ty: &str) -> Result<i64, String> {
        match ty {
            "string" => Ok(1),
            "boolean" => Ok(2),
            "int" => Ok(3),
            _ => self.identity_code(ty),
        }
    }
    pub fn identity_code(&self, name: &str) -> Result<i64, String> {
        self.by_type
            .get(name)
            .copied()
            .ok_or_else(|| String::from("Unknown identity type"))
    }
    pub fn identity_type(&self, code: i64) -> Result<&str, String> {
        self.by_code
            .get(&code)
            .map(String::as_str)
            .ok_or_else(|| String::from("Unknown identity code"))
    }

    /// Decode a projected row, consuming an extra tag for each dynamic column.
    pub fn decode_row(&self, columns: &[String], raw: &[Value]) -> Result<Vec<GroundTerm>, String> {
        let mut cells = raw.iter();
        let mut terms = Vec::new();
        for ty in columns {
            let code = if ty.is_empty() {
                let Some(Value::Int64(code)) = cells.next() else {
                    return Err("Missing result type".into());
                };
                *code
            } else {
                self.type_code(ty)?
            };
            terms.push(self.decode(code, cells.next().ok_or("Missing result value")?.clone())?);
        }
        if cells.next().is_some() {
            return Err("Unexpected result value".into());
        }
        Ok(terms)
    }
    /// Decode proof edges in dependency order using this evaluation's assignments.
    pub fn witness(&self, rows: &[Vec<Value>]) -> Result<Option<Vec<crate::Fact>>, String> {
        crate::sqlite::decode_witness(rows, false, &|tag, value| {
            self.decode(tag.as_i64().ok_or("Invalid proof type")?, value)
        })
    }
    pub fn decode(&self, code: i64, value: Value) -> Result<GroundTerm, String> {
        let ty = match code {
            1 => "string",
            2 => "boolean",
            3 => "int",
            _ => self.identity_type(code)?,
        };
        crate::sqlite::decode_value(ty, value)
    }
}
fn validate_identity_type(name: &str) -> Result<(), String> {
    if name.is_empty()
        || matches!(
            name,
            "string" | "int" | "boolean" | "bool" | "primitive" | "null"
        )
    {
        return Err("Invalid identity type".into());
    }
    Ok(())
}
