use std::{borrow::Cow, collections::BTreeMap, fmt};

/// Scalar values supported by Verdict predicates.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Value {
    String(String),
    Boolean(bool),
    Int64(i64),
    /// Parallel input column for a batched statement.
    Array(Vec<Value>),
}

#[cfg(feature = "chrono")]
impl<T: chrono::TimeZone> ToVerdictTerm for chrono::DateTime<T> {
    fn to_verdict_term(&self) -> GroundTerm {
        GroundTerm::Constant(Value::Int64(self.timestamp_millis()))
    }
}
#[cfg(feature = "time")]
impl ToVerdictTerm for time::OffsetDateTime {
    fn to_verdict_term(&self) -> GroundTerm {
        GroundTerm::Constant(Value::Int64(
            self.unix_timestamp_nanos().div_euclid(1_000_000) as i64,
        ))
    }
}
#[cfg(feature = "jiff")]
impl ToVerdictTerm for jiff::Timestamp {
    fn to_verdict_term(&self) -> GroundTerm {
        GroundTerm::Constant(Value::Int64(self.as_millisecond()))
    }
}
#[cfg(feature = "chrono")]
impl FromVerdictTerm<'_> for chrono::DateTime<chrono::Utc> {
    fn from_verdict_term(term: &GroundTerm) -> Result<Self, RowError> {
        Self::from_timestamp_millis(i64::from_verdict_term(term)?)
            .ok_or_else(|| RowError::new("Invalid timestamp"))
    }
}
#[cfg(feature = "time")]
impl FromVerdictTerm<'_> for time::OffsetDateTime {
    fn from_verdict_term(term: &GroundTerm) -> Result<Self, RowError> {
        Self::from_unix_timestamp_nanos(i128::from(i64::from_verdict_term(term)?) * 1_000_000)
            .map_err(|e| RowError::new(e.to_string()))
    }
}
#[cfg(feature = "jiff")]
impl FromVerdictTerm<'_> for jiff::Timestamp {
    fn from_verdict_term(term: &GroundTerm) -> Result<Self, RowError> {
        Self::from_millisecond(i64::from_verdict_term(term)?)
            .map_err(|e| RowError::new(e.to_string()))
    }
}

/// A concrete argument with its scalar or entity type.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum GroundTerm {
    Constant(Value),
    Identity { type_name: String, id: String },
}

impl GroundTerm {
    /// Return the logical type, independent of the database's storage type.
    pub fn type_name(&self) -> &str {
        match self {
            Self::Constant(Value::Array(_)) => "array",
            Self::Constant(Value::String(_)) => "string",
            Self::Constant(Value::Int64(_)) => "int",
            Self::Constant(Value::Boolean(_)) => "boolean",
            Self::Identity { type_name, .. } => type_name,
        }
    }

    /// Decode a scalar or a string-backed entity identifier using its logical type.
    pub fn from_parts(ty: &str, val: Value) -> Result<Self, String> {
        match (ty, val) {
            ("string", v @ Value::String(_))
            | ("int", v @ Value::Int64(_))
            | ("boolean", v @ Value::Boolean(_)) => Ok(Self::Constant(v)),
            ("string" | "int" | "boolean" | "", _) => Err(format!("Invalid value for type {ty}")),
            (_, Value::String(id)) => Ok(Self::Identity {
                type_name: ty.into(),
                id,
            }),
            _ => Err(format!("Expected a string identifier for {ty}")),
        }
    }

    /// Return the payload without the entity type.
    pub fn value(&self) -> Value {
        match self {
            Self::Constant(value) => value.clone(),
            Self::Identity { id, .. } => Value::String(id.clone()),
        }
    }
}

/// A concrete argument or a named query variable.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum Term {
    Ground(GroundTerm),
    Variable {
        name: String,
        qualifier: Option<String>,
    },
}

/// A predicate and its ordered arguments.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct Predicate {
    pub name: String,
    pub terms: Vec<Term>,
}

/// A predicate instance with all arguments bound.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct Fact {
    pub name: String,
    pub terms: Vec<GroundTerm>,
}

/// An owned Verdict identity, qualified by its entity type.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Identity {
    pub type_name: String,
    pub id: String,
}

impl Identity {
    pub fn new(type_name: impl Into<String>, id: impl Into<String>) -> Self {
        Self {
            type_name: type_name.into(),
            id: id.into(),
        }
    }

    pub fn as_ref(&self) -> IdentityRef<'_> {
        IdentityRef::new(&self.type_name, &self.id)
    }
}

/// A typed identity backed by a string slice or an inline UUID buffer.
#[derive(Clone, Copy, Debug)]
pub struct IdentityRef<'a> {
    pub type_name: &'a str,
    id: IdentityText<'a>,
}

#[derive(Clone, Copy, Debug)]
enum IdentityText<'a> {
    Borrowed(&'a str),
    #[cfg(feature = "uuid")]
    Uuid([u8; 36]),
}

impl<'a> IdentityRef<'a> {
    pub fn new(type_name: &'a str, id: &'a str) -> Self {
        Self {
            type_name,
            id: IdentityText::Borrowed(id),
        }
    }

    #[cfg(feature = "uuid")]
    pub fn from_uuid(type_name: &'a str, uuid: uuid::Uuid) -> Self {
        let mut bytes = [0; 36];
        uuid.hyphenated().encode_lower(&mut bytes);
        Self {
            type_name,
            id: IdentityText::Uuid(bytes),
        }
    }

    pub fn id(&self) -> &str {
        match &self.id {
            IdentityText::Borrowed(id) => id,
            #[cfg(feature = "uuid")]
            IdentityText::Uuid(bytes) => {
                std::str::from_utf8(bytes).expect("UUID formatting emits ASCII")
            }
        }
    }

    pub fn into_owned(self) -> Identity {
        Identity::new(self.type_name, self.id())
    }
}

/// Converts an application ID into a typed identity for the identity macros.
#[doc(hidden)]
pub trait IdentityValue {
    fn identity_ref<'a>(&'a self, type_name: &'a str) -> IdentityRef<'a>;
}

impl IdentityValue for str {
    fn identity_ref<'a>(&'a self, type_name: &'a str) -> IdentityRef<'a> {
        IdentityRef::new(type_name, self)
    }
}

impl IdentityValue for String {
    fn identity_ref<'a>(&'a self, type_name: &'a str) -> IdentityRef<'a> {
        self.as_str().identity_ref(type_name)
    }
}

impl<T: IdentityValue + ?Sized> IdentityValue for &T {
    fn identity_ref<'a>(&'a self, type_name: &'a str) -> IdentityRef<'a> {
        (*self).identity_ref(type_name)
    }
}

#[cfg(feature = "uuid")]
impl IdentityValue for uuid::Uuid {
    fn identity_ref<'a>(&'a self, type_name: &'a str) -> IdentityRef<'a> {
        IdentityRef::from_uuid(type_name, *self)
    }
}

/// An application ID with a Verdict entity type.
pub trait VerdictId {
    fn entity_type(&self) -> &'static str;
    fn entity_id(&self) -> Cow<'_, str>;
}

impl<T: VerdictId + ?Sized> VerdictId for &T {
    fn entity_type(&self) -> &'static str {
        (*self).entity_type()
    }

    fn entity_id(&self) -> Cow<'_, str> {
        (*self).entity_id()
    }
}

/// Convert an application value to a concrete policy argument.
pub trait ToVerdictTerm {
    fn to_verdict_term(&self) -> GroundTerm;
}

impl ToVerdictTerm for Identity {
    fn to_verdict_term(&self) -> GroundTerm {
        GroundTerm::Identity {
            type_name: self.type_name.clone(),
            id: self.id.clone(),
        }
    }
}

impl ToVerdictTerm for IdentityRef<'_> {
    fn to_verdict_term(&self) -> GroundTerm {
        GroundTerm::Identity {
            type_name: self.type_name.into(),
            id: self.id().into(),
        }
    }
}

impl<T: VerdictId> ToVerdictTerm for T {
    fn to_verdict_term(&self) -> GroundTerm {
        GroundTerm::Identity {
            type_name: self.entity_type().into(),
            id: self.entity_id().into_owned(),
        }
    }
}

impl ToVerdictTerm for GroundTerm {
    fn to_verdict_term(&self) -> GroundTerm {
        self.clone()
    }
}

impl ToVerdictTerm for Value {
    fn to_verdict_term(&self) -> GroundTerm {
        GroundTerm::Constant(self.clone())
    }
}

impl ToVerdictTerm for str {
    fn to_verdict_term(&self) -> GroundTerm {
        GroundTerm::Constant(Value::String(self.into()))
    }
}

impl ToVerdictTerm for String {
    fn to_verdict_term(&self) -> GroundTerm {
        self.as_str().to_verdict_term()
    }
}

macro_rules! borrowed_term {
    ($($ty:ty),+ $(,)?) => {$(
        impl ToVerdictTerm for &$ty {
            fn to_verdict_term(&self) -> GroundTerm {
                <$ty as ToVerdictTerm>::to_verdict_term(self)
            }
        }
    )+};
}

borrowed_term!(str, String, Identity, IdentityRef<'_>, GroundTerm, Value);

impl ToVerdictTerm for bool {
    fn to_verdict_term(&self) -> GroundTerm {
        GroundTerm::Constant(Value::Boolean(*self))
    }
}

macro_rules! integer_term {
    ($($ty:ty),+) => {$(
        impl ToVerdictTerm for $ty {
            fn to_verdict_term(&self) -> GroundTerm {
                GroundTerm::Constant(Value::Int64(i64::from(*self)))
            }
        }
    )+};
}

integer_term!(i8, i16, i32, i64, u8, u16, u32);

/// Named bindings returned by a query. Projection order is carried by Query.
pub type BindingRow = BTreeMap<String, GroundTerm>;

/// A predicate invocation and its ordered output bindings.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Query {
    predicate: Predicate,
    projection: Vec<String>,
}

impl Query {
    pub fn new(predicate: Predicate, projection: Vec<String>) -> Self {
        Self {
            predicate,
            projection,
        }
    }

    pub fn predicate(&self) -> &Predicate {
        &self.predicate
    }

    pub fn projection(&self) -> &[String] {
        &self.projection
    }

    #[doc(hidden)]
    pub fn push_argument(&mut self, term: Term) {
        self.predicate.terms.push(term);
    }

    #[doc(hidden)]
    pub fn push_wildcard(&mut self) {
        self.push_argument(Term::Variable {
            name: format!("#{}", self.predicate.terms.len()),
            qualifier: None,
        });
    }

    #[doc(hidden)]
    pub fn push_projection(&mut self, name: &str) {
        if !self.projection.iter().any(|previous| previous == name) {
            self.projection.push(name.into());
        }
        self.push_argument(Term::Variable {
            name: name.into(),
            qualifier: None,
        });
    }
}

/// A failure to decode a query binding into an application type.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RowError {
    pub binding: Option<String>,
    pub message: String,
}

impl RowError {
    pub fn new(message: impl Into<String>) -> Self {
        Self {
            binding: None,
            message: message.into(),
        }
    }

    pub fn at(binding: &str, message: impl Into<String>) -> Self {
        Self {
            binding: Some(binding.into()),
            message: message.into(),
        }
    }
}

impl fmt::Display for RowError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if let Some(binding) = &self.binding {
            write!(f, "Binding '{binding}': ")?;
        }
        f.write_str(&self.message)
    }
}

impl std::error::Error for RowError {}

/// Decode a single binding. Row derives use this trait for each selected field.
pub trait FromVerdictTerm<'row>: Sized {
    fn from_verdict_term(value: &'row GroundTerm) -> Result<Self, RowError>;
}

/// Decode a query row using the names and order selected by the query.
pub trait FromVerdictRow<'row>: Sized {
    fn from_verdict_row(row: &'row BindingRow, projection: &[String]) -> Result<Self, RowError>;
}

impl<'row, T: FromVerdictTerm<'row>> FromVerdictRow<'row> for T {
    fn from_verdict_row(row: &'row BindingRow, projection: &[String]) -> Result<Self, RowError> {
        let [name] = projection else {
            return Err(RowError::new("Expected one projected binding"));
        };
        decode_binding(row, name)
    }
}

#[doc(hidden)]
pub fn decode_binding<'row, T: FromVerdictTerm<'row>>(
    row: &'row BindingRow,
    name: &str,
) -> Result<T, RowError> {
    let term = row
        .get(name)
        .ok_or_else(|| RowError::at(name, "Missing binding"))?;
    T::from_verdict_term(term).map_err(|error| RowError::at(name, error.message))
}

impl FromVerdictTerm<'_> for Identity {
    fn from_verdict_term(value: &GroundTerm) -> Result<Self, RowError> {
        match value {
            GroundTerm::Identity { type_name, id } => Ok(Self::new(type_name, id)),
            _ => Err(RowError::new("Expected an identity")),
        }
    }
}

macro_rules! scalar_from_term {
    ($ty:ty, $variant:ident, $expected:literal) => {
        impl FromVerdictTerm<'_> for $ty {
            fn from_verdict_term(term: &GroundTerm) -> Result<Self, RowError> {
                match term {
                    GroundTerm::Constant(Value::$variant(value)) => Ok(value.to_owned()),
                    _ => Err(RowError::new($expected)),
                }
            }
        }
    };
}

scalar_from_term!(String, String, "Expected a string");
scalar_from_term!(i64, Int64, "Expected an integer");
scalar_from_term!(bool, Boolean, "Expected a boolean");

#[cfg(feature = "uuid")]
impl FromVerdictTerm<'_> for uuid::Uuid {
    fn from_verdict_term(term: &GroundTerm) -> Result<Self, RowError> {
        let value = match term {
            GroundTerm::Identity { id, .. } | GroundTerm::Constant(Value::String(id)) => id,
            _ => return Err(RowError::new("Expected a UUID identity or string")),
        };
        value
            .parse()
            .map_err(|error: uuid::Error| RowError::new(error.to_string()))
    }
}

impl<T> FromVerdictTerm<'_> for T
where
    T: VerdictId + TryFrom<Identity>,
    T::Error: fmt::Display,
{
    fn from_verdict_term(term: &GroundTerm) -> Result<Self, RowError> {
        T::try_from(Identity::from_verdict_term(term)?)
            .map_err(|error| RowError::new(error.to_string()))
    }
}

macro_rules! tuple_row {
    ($($ty:ident => $name:ident),+) => {
        impl<'row, $($ty: FromVerdictTerm<'row>),+> FromVerdictRow<'row> for ($($ty,)+) {
            fn from_verdict_row(row: &'row BindingRow, projection: &[String]) -> Result<Self, RowError> {
                let [$($name),+] = projection else {
                    return Err(RowError::new("Projection count does not match tuple length"));
                };
                Ok(($(decode_binding::<$ty>(row, $name)?,)+))
            }
        }
    };
}

tuple_row!(A => first);
tuple_row!(A => first, B => second);
tuple_row!(A => first, B => second, C => third);

impl<'row> FromVerdictTerm<'row> for &'row str {
    fn from_verdict_term(term: &'row GroundTerm) -> Result<Self, RowError> {
        match term {
            GroundTerm::Constant(Value::String(value)) => Ok(value),
            _ => Err(RowError::new("Expected a string")),
        }
    }
}

impl FromVerdictTerm<'_> for GroundTerm {
    fn from_verdict_term(term: &GroundTerm) -> Result<Self, RowError> {
        Ok(term.clone())
    }
}

impl FromVerdictTerm<'_> for Value {
    fn from_verdict_term(term: &GroundTerm) -> Result<Self, RowError> {
        match term {
            GroundTerm::Constant(value) => Ok(value.clone()),
            _ => Err(RowError::new("Expected a scalar value")),
        }
    }
}
