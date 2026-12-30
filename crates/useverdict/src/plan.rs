//! Structured relational blocks and symbolic parameter origins for a compiled request.
mod mutual;
use crate::clause::{Atom, Clause, Definition, Mapping, Program, Relation, Term, Test};
use crate::{GroundTerm, Value};
use std::collections::{BTreeMap, BTreeSet};

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct DialectProfile {
    pub native_layouts: bool,
    pub compact_tags: bool,
    pub array_scans: bool,
    pub preserve_text_collation: bool,
    pub max_compound_terms: usize,
    pub max_storage_variants: usize,
    pub mutual_recursion: bool,
}
impl DialectProfile {
    pub const POSTGRES: Self = Self {
        array_scans: true,
        max_compound_terms: usize::MAX,
        ..Self::SQLITE
    };
    pub const SQLITE: Self = Self {
        native_layouts: true,
        compact_tags: false,
        array_scans: false,
        preserve_text_collation: true,
        max_compound_terms: 500,
        max_storage_variants: 8,
        mutual_recursion: false,
    };
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Argument {
    Bound(GroundTerm),
    Free(String),
    Outer(String),
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Mode {
    Check,
    Bindings,
    Proof,
}
#[derive(Clone, Debug)]
pub struct Request {
    pub predicate: String,
    pub args: Vec<Argument>,
    pub equalities: Vec<(usize, usize)>,
    pub context: Vec<(String, Vec<GroundTerm>)>,
    pub globals: BTreeMap<String, GroundTerm>,
    pub mode: Mode,
    pub candidates: Vec<GroundTerm>,
    pub outer: BTreeMap<usize, (String, String)>,
    pub traversal: Option<String>,
    pub correlated: bool,
    pub shared_action: bool,
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Origin {
    Argument(usize),
    Global(String),
    Context(usize, usize),
    Candidate(usize),
    Candidates,
    ContextColumn(Vec<usize>, usize),
}
impl Origin {
    pub fn resolve(&self, request: &Request) -> Option<Value> {
        match self {
            Self::Argument(i) => match request.args.get(*i)? {
                Argument::Bound(v) => Some(v.value()),
                _ => None,
            },
            Self::Global(key) => Some(request.globals.get(key)?.value()),
            Self::Context(i, j) => Some(request.context.get(*i)?.1.get(*j)?.value()),
            Self::Candidates => Some(Value::Array(
                request.candidates.iter().map(GroundTerm::value).collect(),
            )),
            Self::ContextColumn(rows, j) => Some(Value::Array(
                rows.iter()
                    .map(|i| request.context.get(*i)?.1.get(*j).map(GroundTerm::value))
                    .collect::<Option<_>>()?,
            )),
            Self::Candidate(i) => Some(request.candidates.get(*i)?.value()),
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SqlPlan {
    pub ctes: Vec<CTE>,
    pub body: Query,
    pub recursive: bool,
    pub params: Vec<Value>,
    pub origins: Vec<Origin>,
    pub columns: Vec<String>,
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CTE {
    pub name: String,
    pub columns: Vec<String>,
    pub body: Query,
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Query {
    Select(SelectBlock),
    Union { all: bool, arms: Vec<Query> },
    Values(Vec<Vec<Expr>>),
}
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct SelectBlock {
    pub projection: Vec<(Expr, String)>,
    pub from: Vec<Join>,
    pub tests: Vec<Expr>,
    pub distinct: bool,
    pub limit: Option<usize>,
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Join {
    pub source: Source,
    pub alias: String,
    pub on: Vec<Expr>,
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Source {
    Table(String),
    Derived(Box<Query>),
    JsonEach(Expr),
    Unnest(Vec<Expr>),
    Lateral(Box<Query>),
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Comparison {
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Storage {
    Text,
    Integer,
    Real,
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Expr {
    Tag(String),
    Negate(Box<Expr>),
    Column(String, String),
    Bind(usize),
    TypedBind(usize, String, bool),
    Native(Box<Expr>, String),
    Boolean(bool),
    Epoch(Box<Expr>, bool),
    Text(String),
    Integer(i64),
    Null,
    True,
    False,
    Star,
    Compare(Box<Expr>, Comparison, Box<Expr>),
    And(Vec<Expr>),
    Or(Vec<Expr>),
    Not(Box<Expr>),
    IsNull(Box<Expr>),
    In(Box<Expr>, Vec<Expr>),
    Exists(Box<Query>),
    Collate(Box<Expr>),
    Cast(Box<Expr>, Storage),
    JsonArray(Vec<Expr>),
    JsonExtract(Box<Expr>, usize),
    JsonConcat(Vec<Expr>),
    ProofContains(Box<Expr>, Box<Expr>),
    ProofAppend(Box<Expr>, Box<Expr>),
}

impl Expr {
    fn col(alias: &str, name: &str) -> Self {
        Self::Column(alias.into(), name.into())
    }
    fn compare(self, op: Comparison, other: Self) -> Self {
        if self == other && op == Comparison::Eq {
            return Self::True;
        }
        Self::Compare(Box::new(self), op, Box::new(other))
    }
    fn eq(self, other: Self) -> Self {
        self.compare(Comparison::Eq, other)
    }
    fn negate(self) -> Self {
        match self {
            Self::True => Self::False,
            Self::False => Self::True,
            _ => Self::Not(Box::new(self)),
        }
    }
    fn collate(self) -> Self {
        if matches!(self, Self::Collate(_)) {
            return self;
        }
        Self::Collate(Box::new(self))
    }
    fn present(self) -> Self {
        Self::IsNull(Box::new(self)).negate()
    }
}
impl SelectBlock {
    fn test(&mut self, expr: Expr) {
        if expr != Expr::True && !self.tests.contains(&expr) {
            self.tests.push(expr);
        }
    }
    fn join(&mut self, source: Source, alias: String) {
        self.from.push(Join {
            source,
            alias,
            on: vec![],
        });
    }
    fn project(&mut self, expr: Expr, name: &str) {
        self.projection.push((expr, name.into()));
    }
}

/// Correlate each recursive step with a single work-table row.
fn recursive_body(mut arms: Vec<Query>, name: &str) -> Query {
    let mut steps = Vec::new();
    arms.retain_mut(|arm| {
        let Query::Select(block) = arm else {
            return true;
        };
        let Some(i) = block
            .from
            .iter()
            .position(|j| matches!(&j.source,Source::Table(t) if t==name))
        else {
            return true;
        };
        let alias = block.from.remove(i).alias;
        for (expr, _) in &mut block.projection {
            crate::root::redirect(expr, &alias, "verdict_current");
        }
        for expr in &mut block.tests {
            crate::root::redirect(expr, &alias, "verdict_current");
        }
        steps.push(arm.clone());
        false
    });
    if steps.is_empty() {
        return compound(arms, false);
    }
    let mut hop = SelectBlock::default();
    hop.join(Source::Table(name.into()), "verdict_current".into());
    hop.join(
        Source::Lateral(Box::new(compound(steps, true))),
        "verdict_step".into(),
    );
    hop.project(Expr::Column("verdict_step".into(), "*".into()), "");
    compound(vec![compound(arms, false), Query::Select(hop)], false)
}
fn compound(mut arms: Vec<Query>, all: bool) -> Query {
    match arms.len() {
        0 => Query::Select(SelectBlock {
            projection: vec![(Expr::Integer(1), String::new())],
            tests: vec![Expr::False],
            ..Default::default()
        }),
        1 => arms.pop().unwrap(),
        _ => Query::Union { all, arms },
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct Slot {
    actions: Option<BTreeSet<String>>,
    tag: Expr,
    value: Expr,
}
impl Slot {
    fn typed(ty: &str, value: Expr) -> Self {
        Self {
            actions: None,
            tag: Expr::Tag(ty.into()),
            value,
        }
    }
    fn ty(&self) -> &str {
        if let Expr::Tag(ty) = &self.tag {
            ty
        } else {
            ""
        }
    }
    fn eq(&self, other: &Self) -> Expr {
        if !compatible(self.ty(), other.ty()) {
            return Expr::False;
        }
        if let Expr::Native(_, storage) = &other.value {
            if !matches!(self.value, Expr::Native(..)) && !self.ty().is_empty() {
                return Expr::Native(Box::new(self.value.clone()), storage.clone())
                    .eq(other.value.clone());
            }
        }
        if let Expr::Native(left, storage) = &self.value {
            let right = if matches!(other.value, Expr::Native(..)) {
                other.value.clone()
            } else {
                Expr::Native(Box::new(other.value.clone()), storage.clone())
            };
            return Expr::Native(left.clone(), storage.clone()).eq(right);
        }
        let value = if self.ty() == "int"
            || self.ty() == "boolean"
            || matches!(other.value, Expr::Native(..))
        {
            self.value.clone()
        } else {
            self.value.clone().collate()
        };
        let test = value.eq(other.value.clone());
        if self.tag == other.tag {
            test
        } else {
            Expr::And(vec![self.tag.clone().eq(other.tag.clone()), test])
        }
    }
    fn restrict(&self, ty: &str, profile: DialectProfile) -> Expr {
        if ty == "primitive" {
            if self.ty().is_empty() {
                if !profile.compact_tags {
                    return Expr::In(
                        Box::new(self.tag.clone()),
                        ["string", "int", "boolean"]
                            .into_iter()
                            .map(|ty| Expr::Tag(ty.into()))
                            .collect(),
                    );
                }
                return self
                    .tag
                    .clone()
                    .compare(
                        Comparison::Ge,
                        Expr::Integer(crate::compact::FIRST_IDENTITY_CODE),
                    )
                    .negate();
            }
            return if primitive(self.ty()) {
                Expr::True
            } else {
                Expr::False
            };
        }
        if ty.is_empty() || ty == "any" || ty == self.ty() {
            return Expr::True;
        }
        if self.ty().is_empty() {
            self.tag.clone().eq(Expr::Tag(ty.into()))
        } else {
            Expr::False
        }
    }
}

fn primitive(ty: &str) -> bool {
    matches!(ty, "string" | "int" | "boolean")
}
fn concrete(ty: &str) -> bool {
    !matches!(ty, "" | "any" | "primitive")
}
fn compatible(a: &str, b: &str) -> bool {
    a == b
        || a.is_empty()
        || b.is_empty()
        || a == "any"
        || b == "any"
        || (a == "primitive" && primitive(b))
        || (b == "primitive" && primitive(a))
}

fn comparison(op: &str) -> Result<Comparison, String> {
    Ok(match op {
        "=" | "==" => Comparison::Eq,
        "!=" | "<>" => Comparison::Ne,
        "<" => Comparison::Lt,
        "<=" => Comparison::Le,
        ">" => Comparison::Gt,
        ">=" => Comparison::Ge,
        _ => return Err(format!("Unknown comparison {op}")),
    })
}
fn literal(ty: &str, value: &str) -> Result<Slot, String> {
    let expr = match ty {
        "int" => Expr::Integer(value.parse::<i64>().map_err(|_| "Invalid integer")?),
        "boolean" => Expr::Boolean(value == "true"),
        "null" => Expr::Null,
        _ => Expr::Text(value.into()),
    };
    Ok(Slot::typed(ty, expr))
}

type Env = BTreeMap<String, Slot>;
type Demand = Vec<Option<Slot>>;
type Arm = (SelectBlock, Vec<Slot>, Vec<Expr>, Option<Expr>);

#[derive(Clone)]
struct Layout {
    types: Vec<String>,
    uuid: Vec<bool>,
    pg: bool,
    live: Vec<bool>,
    proof: bool,
    path: bool,
}
impl Layout {
    fn columns(&self) -> Vec<String> {
        let mut cols = vec![];
        for (i, ty) in self.types.iter().enumerate() {
            if !self.live[i] {
                continue;
            }
            if ty.is_empty() {
                cols.push(format!("t{i}_tag"));
            }
            cols.push(format!("t{i}_value"));
        }
        if cols.is_empty() {
            cols.push("unit".into());
        }
        if self.proof {
            cols.push("proof".into());
        }
        if self.path {
            cols.push("path".into());
        }
        cols
    }
    fn slots(&self, alias: &str) -> Vec<Slot> {
        self.types
            .iter()
            .enumerate()
            .map(|(i, ty)| Slot {
                actions: None,
                tag: if ty.is_empty() {
                    Expr::col(alias, &format!("t{i}_tag"))
                } else {
                    Expr::Tag(ty.clone())
                },
                value: if self.uuid[i] {
                    Expr::Native(
                        Box::new(Expr::col(alias, &format!("t{i}_value"))),
                        "uuid".into(),
                    )
                } else {
                    Expr::col(alias, &format!("t{i}_value"))
                },
            })
            .collect()
    }
    fn project(&self, block: &mut SelectBlock, slots: &[Slot]) {
        for (i, slot) in slots.iter().enumerate() {
            if !self.live[i] {
                continue;
            }
            if self.types[i].is_empty() {
                block.project(slot.tag.clone(), &format!("t{i}_tag"));
            }
            let mut value = slot.value.clone();
            if self.uuid[i] && !matches!(value, Expr::Native(..)) {
                value = Expr::Native(Box::new(value), "uuid".into());
            }
            if self.pg && !self.uuid[i] && matches!(value, Expr::Native(..)) {
                value = Expr::Cast(Box::new(value), Storage::Text);
            }
            if self.pg && self.types[i].is_empty() && matches!(slot.ty(), "boolean" | "int") {
                value = Expr::Cast(Box::new(value), Storage::Text);
            }
            block.project(value, &format!("t{i}_value"));
        }
        if block.projection.is_empty() {
            block.project(Expr::Integer(1), "unit");
        }
    }
}

#[derive(Clone)]
struct Input {
    source: Source,
    layout: Layout,
}
struct Planner<'a> {
    store: Option<&'a crate::compact::StoreSnapshot>,
    program: &'a Program,
    request: &'a Request,
    profile: DialectProfile,
    ctes: Vec<CTE>,
    origins: Vec<Origin>,
    next_alias: usize,
    uses: BTreeMap<Relation, usize>,
    inputs: BTreeMap<Relation, Input>,
    demands: BTreeMap<Relation, Demand>,
    visiting: BTreeSet<Relation>,
    reverse: BTreeMap<Relation, Clause>,
    actor_gate: Option<Relation>,
}

impl Planner<'_> {
    fn cte_name(&mut self, recursive: bool) -> String {
        loop {
            let name = format!(
                "verdict_{}_{}",
                if recursive { "walk" } else { "rel" },
                self.next_alias
            );
            self.next_alias += 1;
            if self
                .request
                .outer
                .values()
                .any(|(alias, _)| alias.eq_ignore_ascii_case(&name))
            {
                continue;
            }
            if !self
                .program
                .definitions
                .values()
                .flat_map(|d| &d.mappings)
                .any(|m| m.table.eq_ignore_ascii_case(&name))
            {
                return name;
            }
        }
    }
    fn alias(&mut self) -> String {
        loop {
            self.next_alias += 1;
            let alias = format!("v{}", self.next_alias);
            if !self
                .request
                .outer
                .values()
                .any(|(name, _)| name.eq_ignore_ascii_case(&alias))
            {
                return alias;
            }
        }
    }
    fn uuid_type(&self, ty: &str) -> bool {
        if !self.profile.array_scans || !concrete(ty) || primitive(ty) {
            return false;
        }
        let mut found = false;
        for m in self.program.definitions.values().flat_map(|d| &d.mappings) {
            for (logical, (name, storage)) in m.types.iter().zip(&m.columns) {
                if logical == ty && !name.is_empty() {
                    if storage != "uuid" {
                        return false;
                    }
                    found = true;
                }
            }
        }
        found
    }
    fn bind(&mut self, origin: Origin, ty: &str) -> Slot {
        let i = self
            .origins
            .iter()
            .position(|o| o == &origin)
            .unwrap_or_else(|| {
                self.origins.push(origin);
                self.origins.len() - 1
            });
        let array = matches!(
            self.origins[i],
            Origin::Candidates | Origin::ContextColumn(..)
        );
        let value = if self.profile.array_scans {
            Expr::TypedBind(
                i + 1,
                match ty {
                    "int" => "bigint",
                    "boolean" => "boolean",
                    _ => "text",
                }
                .into(),
                array,
            )
        } else {
            Expr::Bind(i + 1)
        };
        let value = if self.uuid_type(ty) && !array {
            Expr::Native(Box::new(value), "uuid".into())
        } else {
            value
        };
        Slot::typed(ty, value)
    }
    fn term(&mut self, term: &Term, env: &Env) -> Result<Slot, String> {
        match term {
            Term::Var(name) => env
                .get(name)
                .cloned()
                .ok_or_else(|| format!("Unbound variable {name}")),
            Term::Global(name) => {
                let ty = self
                    .request
                    .globals
                    .get(name)
                    .map(GroundTerm::type_name)
                    .ok_or_else(|| format!("Unknown global {name}"))?;
                Ok(self.bind(Origin::Global(name.clone()), ty))
            }

            Term::Literal(ty, value) => literal(ty, value),
            Term::Wildcard => Err("Wildcard has no value".into()),
        }
    }
    fn query_arg(&mut self, i: usize) -> Result<Option<Slot>, String> {
        Ok(match &self.request.args[i] {
            Argument::Bound(v) => Some(self.bind(Origin::Argument(i), v.type_name())),
            Argument::Outer(ty) => {
                let (alias, col) = self.request.outer.get(&i).ok_or("Missing outer column")?;
                let value = Expr::col(alias, col);
                Some(Slot::typed(
                    ty,
                    if self.uuid_type(ty) {
                        Expr::Native(Box::new(value), "uuid".into())
                    } else {
                        value
                    },
                ))
            }
            Argument::Free(_) => None,
        })
    }
    fn where_expr(&mut self, filter: &crate::clause::Where, alias: &str) -> Result<Expr, String> {
        use crate::clause::Where;
        Ok(match filter {
            Where::And(a, b) => {
                Expr::And(vec![self.where_expr(a, alias)?, self.where_expr(b, alias)?])
            }
            Where::Or(a, b) => {
                Expr::Or(vec![self.where_expr(a, alias)?, self.where_expr(b, alias)?])
            }
            Where::Compare(column, op, term) => self.where_test(alias, column, op, term)?,
        })
    }
    fn where_test(
        &mut self,
        alias: &str,
        column: &str,
        op: &str,
        term: &Term,
    ) -> Result<Expr, String> {
        let left = Expr::col(alias, column);
        let right = self.term(term, &Env::new())?;
        let op = comparison(op)?;
        if right.value == Expr::Null {
            return Ok(if op == Comparison::Eq {
                Expr::IsNull(Box::new(left))
            } else {
                left.present()
            });
        }
        let left = if right.ty() == "string" {
            left.collate()
        } else {
            left
        };
        // Keep a row filter separate from the key chosen for an edge probe.
        if op == Comparison::Eq {
            return Ok(left.compare(Comparison::Ne, right.value).negate());
        }
        Ok(left.compare(op, right.value))
    }
    /// Keep nullable scans on a native index range when the key comes
    /// from a join rather than a directly bound parameter.
    fn range_position(&self, id: &Relation) -> Option<usize> {
        if let Some(i) = self.demands.get(id).and_then(|d| {
            d.iter()
                .position(|x| x.as_ref().is_some_and(|s| s.value != Expr::Null))
        }) {
            return Some(i);
        }
        for (rel, def) in &self.program.definitions {
            if !self.demands.contains_key(rel) {
                continue;
            }
            if let Some(step) = def.linear_step() {
                if step.edge == *id {
                    return Some(1 - step.from);
                }
            }
        }
        for (rel, def) in &self.program.definitions {
            if !self.demands.contains_key(rel) {
                continue;
            }
            for clause in &def.clauses {
                if !accepts(&clause.head, &self.demands[rel]) {
                    continue;
                }
                for (atom, _) in clause.inputs().filter(|(a, _)| a.relation == *id) {
                    for (i, t) in atom.terms.iter().enumerate() {
                        if t.variable().is_some()
                            && clause
                                .joins
                                .iter()
                                .any(|j| !std::ptr::eq(j, atom) && j.terms.contains(t))
                        {
                            return Some(i);
                        }
                    }
                }
            }
        }
        Some(0)
    }
    fn mapped(
        &mut self,
        id: &Relation,
        mapping: &Mapping,
    ) -> Result<(SelectBlock, Vec<Slot>), String> {
        let alias = self.alias();
        let mut block = SelectBlock::default();
        let range = self.range_position(id);
        block.join(Source::Table(mapping.table.clone()), alias.clone());
        let mut slots = vec![];
        for (i, (name, storage)) in mapping.columns.iter().enumerate() {
            let ty = &mapping.types[i];
            let value = Expr::col(&alias, name);
            if let Some(lit) = &mapping.literals[i] {
                let slot = self.term(lit, &Env::new())?;
                if !name.is_empty() {
                    block.test(Slot::typed(ty, value).eq(&slot));
                }
                slots.push(slot);
            } else {
                if range == Some(i)
                    && (!self.profile.array_scans
                        || matches!(storage.as_str(), "text" | "bigint" | "integer"))
                {
                    let min = if storage == "text" {
                        Expr::Text(String::new())
                    } else {
                        Expr::Integer(i64::MIN)
                    };
                    block.test(value.clone().compare(Comparison::Ge, min));
                } else {
                    block.test(value.clone().present());
                }
                let value = if self.profile.array_scans {
                    match storage.as_str() {
                        "uuid" => Expr::Native(Box::new(value), storage.clone()),
                        "timestamptz:s" | "timestamptz:ms" => {
                            Expr::Epoch(Box::new(value), storage.ends_with("ms"))
                        }
                        _ => value,
                    }
                } else {
                    value
                };
                let value = if self.profile.preserve_text_collation && storage == "text" {
                    value.collate()
                } else {
                    value
                };
                slots.push(Slot::typed(ty, value));
            }
        }
        if let Some(filter) = &mapping.where_expr {
            block.test(self.where_expr(filter, &alias)?);
        } else {
            for (column, op, term) in &mapping.filters {
                block.test(self.where_test(&alias, column, op, term)?);
            }
        }
        Ok((block, slots))
    }
    fn split(&mut self, id: &Relation, def: &Definition) -> (SelectBlock, Vec<Slot>) {
        let alias = self.alias();
        let mut block = SelectBlock::default();
        let table = self.store.and_then(|store| {
            store.data().tables.iter().find(|table| {
                table.predicate.name == predicate_name(id) && table.predicate.arity == id.1
            })
        });
        if let Some(table) = table {
            block.join(Source::Table(table.table.clone()), alias.clone());
        } else if self.store.is_some() {
            block.test(Expr::False);
        } else {
            block.join(Source::Table("verdict_facts".into()), alias.clone());
            block
                .test(Expr::col(&alias, "predicate").eq(Expr::Text(predicate_name(id).to_owned())));
            if id.1 < 3 {
                block.test(Expr::IsNull(Box::new(Expr::col(
                    &alias,
                    &format!("t{}_typeCode", id.1),
                ))));
            }
        }
        let slots = (0..id.1)
            .map(|i| {
                let (tag, value) = if let Some(table) = table {
                    let columns = &table.terms[i];
                    (
                        Expr::col(&alias, &columns.type_code),
                        Expr::col(&alias, &columns.value),
                    )
                } else if self.store.is_some() {
                    (Expr::Null, Expr::Null)
                } else {
                    (
                        Expr::col(&alias, &format!("t{i}_typeCode")),
                        Expr::col(&alias, &format!("t{i}_value")),
                    )
                };
                let ty = &def.types[i];
                if ty.is_empty() {
                    Slot {
                        tag,
                        value,
                        actions: None,
                    }
                } else {
                    block.test(tag.eq(Expr::Tag(ty.clone())));
                    Slot::typed(ty, value)
                }
            })
            .collect();
        (block, slots)
    }
}

/// A closure's seed relation reads the original predicate's facts.
fn predicate_name(id: &Relation) -> &str {
    id.0.strip_prefix("#edge_").unwrap_or(&id.0)
}

fn accepts(atom: &Atom, demand: &Demand) -> bool {
    atom.terms
        .iter()
        .zip(&atom.types)
        .zip(demand)
        .all(|((term, ty), value)| {
            let Some(value) = value else { return true };
            if let Term::Literal(ty, action) = term {
                if value.actions.as_ref().is_some_and(BTreeSet::is_empty)
                    || ty == "string"
                        && value
                            .actions
                            .as_ref()
                            .is_some_and(|set| !set.contains(action))
                {
                    return false;
                }
            }
            if !compatible(ty, value.ty()) {
                return false;
            }
            if let Term::Literal(ty, text) = term {
                if matches!(
                    value.value,
                    Expr::Integer(_) | Expr::Boolean(_) | Expr::Text(_)
                ) {
                    return literal(ty, text).is_ok_and(|slot| slot.value == value.value);
                }
            }
            true
        })
}

fn propagate(clause: &Clause, demand: &Demand, atom: &Atom) -> Demand {
    atom.terms
        .iter()
        .map(|term| {
            if let Term::Literal(ty, v) = term {
                return literal(ty, v).ok();
            }
            if let Term::Var(name) = term {
                let i = clause
                    .head
                    .terms
                    .iter()
                    .position(|t| t.variable() == Some(name))?;
                if clause.recursive
                    && clause.joins.iter().any(|j| {
                        j.relation == clause.head.relation && j.terms[i] != clause.head.terms[i]
                    })
                {
                    return None;
                }
                return demand[i].clone();
            }
            None
        })
        .collect()
}

impl Planner<'_> {
    /// A strict closure may start at the demanded destination and extend
    /// the opposite endpoint. Preserve the original head column order.
    fn reverse_step(&self, id: &Relation, def: &Definition, demand: &Demand) -> Option<Clause> {
        let step = def.linear_step()?;
        if self.request.mode == Mode::Proof || !def.strict_closure(&step) {
            return None;
        }
        let fixed = 1 - step.moving;
        if demand[step.moving]
            .as_ref()
            .is_none_or(|slot| slot.value == Expr::Null)
            || demand[fixed]
                .as_ref()
                .is_some_and(|slot| slot.value != Expr::Null)
        {
            return None;
        }
        let mut rule = step.rule;
        let prev = rule.joins.iter().find(|a| a.relation == *id)?.terms[step.moving].clone();
        for atom in &mut rule.joins {
            if atom.relation == *id {
                atom.terms[fixed] = prev.clone();
                atom.terms[step.moving] = rule.head.terms[step.moving].clone();
            } else {
                atom.terms[step.from] = prev.clone();
                atom.terms[1 - step.from] = rule.head.terms[fixed].clone();
            }
        }
        Some(rule)
    }
    /// A reverse walk needs a single native endpoint shared by the edge and
    /// every contributing producer. Otherwise use the ordinary recursive rule.
    fn reverse_target(&self, def: &Definition, demand: &Demand) -> Option<usize> {
        self.request.traversal.as_ref()?;
        let step = def.linear_step()?;
        if def.strict_closure(&step) || self.request.mode == Mode::Proof {
            return None;
        }
        let key = demand[step.moving].as_ref()?;
        if key.value == Expr::Null || !concrete(key.ty()) || def.types[step.moving] != key.ty() {
            return None;
        }
        let edge = &self.program.definitions[&step.edge];
        if edge.types.iter().any(|ty| ty != key.ty()) {
            return None;
        }
        if step.rule.joins.iter().any(|atom| {
            atom.types.iter().enumerate().any(|(i, ty)| {
                !ty.is_empty() && ty != &self.program.definitions[&atom.relation].types[i]
            })
        }) {
            return None;
        }
        Some(step.moving)
    }

    fn collect_demands(&mut self, root: &Relation, demand: Demand) {
        let mut work = vec![(root.clone(), demand)];
        while let Some((id, mut demand)) = work.pop() {
            if let Some(prev) = self.demands.get(&id) {
                for (slot, old) in demand.iter_mut().zip(prev) {
                    if slot != old {
                        *slot = None;
                    }
                }
                if *prev == demand {
                    continue;
                }
            }
            self.demands.insert(id.clone(), demand.clone());
            let Some(def) = self.program.definitions.get(&id) else {
                continue;
            };
            let reverse = self.reverse_step(&id, def, &demand);
            let reverse_target = self.reverse_target(def, &demand);
            if let Some(rule) = &reverse {
                self.reverse.insert(id.clone(), rule.clone());
            } else {
                self.reverse.remove(&id);
            }
            for clause in &def.clauses {
                let clause = if clause.recursive {
                    reverse.as_ref().unwrap_or(clause)
                } else {
                    clause
                };
                if !accepts(&clause.head, &demand) {
                    continue;
                }
                for (atom, _) in clause.inputs() {
                    if atom.relation == id && (!clause.recursive || reverse_target.is_some()) {
                        continue;
                    }
                    let mut pushed = demand.clone();
                    if let Some(pos) = reverse_target {
                        pushed[pos] = None;
                    }
                    work.push((atom.relation.clone(), propagate(clause, &pushed, atom)));
                }
            }
        }
        self.uses.clear();
        for (id, demand) in &self.demands {
            let Some(def) = self.program.definitions.get(id) else {
                continue;
            };
            for clause in &def.clauses {
                if accepts(&clause.head, demand) {
                    for (atom, _) in clause.inputs() {
                        *self.uses.entry(atom.relation.clone()).or_default() += 1;
                    }
                }
            }
        }
    }
    /// A wildcard can drop a column only when all callers ignore it.
    /// Keep row guards and multiplicities even when no values survive.
    fn live_columns(&self, id: &Relation, recursive: bool, proof: bool) -> Vec<bool> {
        let mut live = vec![true; id.1];
        if recursive
            || proof
            || id.0 == self.request.predicate
            || matches!(id.0.as_str(), "allow" | "deny")
        {
            return live;
        }
        let mut calls = self
            .program
            .definitions
            .values()
            .flat_map(|d| &d.clauses)
            .flat_map(Clause::inputs)
            .filter(|(a, _)| a.relation == *id)
            .peekable();
        if calls.peek().is_none() {
            return live;
        }
        live.fill(false);
        for (atom, _) in calls {
            for (i, term) in atom.terms.iter().enumerate() {
                if term != &Term::Wildcard
                    || (!atom.types[i].is_empty()
                        && atom.types[i] != self.program.definitions[id].types[i])
                {
                    live[i] = true;
                }
            }
        }
        live
    }
    /// A forwarding chain with no matching head or live stored alternative
    /// is empty. Cyclic or shared paths remain conservative.
    fn no_producer(&self, id: &Relation, seen: &mut BTreeSet<Relation>) -> bool {
        if !seen.insert(id.clone()) {
            return false;
        }
        let Some(def) = self.program.definitions.get(id) else {
            return false;
        };
        let Some(demand) = self.demands.get(id) else {
            return false;
        };
        if !def.mappings.is_empty()
            || self
                .request
                .context
                .iter()
                .any(|(name, row)| name == predicate_name(id) && row.len() == id.1)
            || (def.declared
                && self.store.is_none_or(|store| {
                    store.data().tables.iter().any(|t| {
                        t.predicate.name == predicate_name(id) && t.predicate.arity == id.1
                    })
                }))
        {
            return false;
        }
        def.clauses
            .iter()
            .filter(|c| accepts(&c.head, demand))
            .all(|c| {
                c.joins
                    .iter()
                    .any(|atom| self.no_producer(&atom.relation, seen))
            })
    }
    fn input(&mut self, id: &Relation) -> Result<Input, String> {
        if let Some(input) = self.inputs.get(id) {
            return Ok(input.clone());
        }
        let def = self
            .program
            .definitions
            .get(id)
            .ok_or_else(|| format!("Unknown relation {}", id.0))?;
        let demand = self
            .demands
            .get(id)
            .cloned()
            .unwrap_or_else(|| vec![None; id.1]);
        let recursive = def
            .clauses
            .iter()
            .any(|c| c.recursive && accepts(&c.head, &demand));
        if recursive {
            if let Some(input) = self.mutual(id)? {
                return Ok(input);
            }
            if def
                .clauses
                .iter()
                .any(|c| c.joins.iter().filter(|a| a.relation == *id).count() > 1)
            {
                return Err("nonlinear-recursion".into());
            }
        }
        let proof = self.request.mode == Mode::Proof;
        let mut types = def.types.clone();
        for ty in &mut types {
            if !concrete(ty) {
                ty.clear();
            }
        }
        for (i, ty) in types.iter_mut().enumerate() {
            if ty.is_empty() {
                if let Some(slot) = &demand[i] {
                    if concrete(slot.ty()) {
                        *ty = slot.ty().into();
                    }
                }
            }
        }
        let layout = Layout {
            uuid: types.iter().map(|ty| self.uuid_type(ty)).collect(),
            pg: self.profile.array_scans,
            types,
            live: self.live_columns(id, recursive, proof),
            proof,
            path: recursive && proof,
        };
        let shared = self.uses.get(id).copied().unwrap_or(0) > 1;
        let name = self.cte_name(recursive);
        let source = Source::Table(name.clone());
        if recursive {
            self.inputs.insert(
                id.clone(),
                Input {
                    source: source.clone(),
                    layout: layout.clone(),
                },
            );
        }
        if !self.visiting.insert(id.clone()) {
            return Err(format!("Unsupported recursive call to {}", id.0));
        }
        let mut arms = vec![];
        let mut seed_demand = demand.clone();
        if let Some(pos) = self.reverse_target(def, &demand) {
            seed_demand[pos] = None;
        }
        for mapping in &def.mappings {
            if !mapping
                .types
                .iter()
                .zip(&demand)
                .all(|(ty, d)| d.as_ref().is_none_or(|s| compatible(ty, s.ty())))
            {
                continue;
            }
            let (block, slots) = self.mapped(id, mapping)?;
            arms.push(self.finish(id, &layout, block, slots, &seed_demand, (vec![], None)));
        }
        if def.declared
            && self.program.database.is_none()
            && def.mappings.is_empty()
            && self.store.is_none_or(|store| {
                store
                    .data()
                    .tables
                    .iter()
                    .any(|t| t.predicate.name == predicate_name(id) && t.predicate.arity == id.1)
            })
        {
            let (block, slots) = self.split(id, def);
            let children = vec![];
            arms.push(self.finish(id, &layout, block, slots, &seed_demand, (children, None)));
        }
        if def.context || (def.declared && self.program.database.is_none()) {
            if self.profile.array_scans {
                let mut groups = BTreeMap::<Vec<&str>, Vec<usize>>::new();
                for (i, (name, row)) in self.request.context.iter().enumerate() {
                    if name == predicate_name(id) && row.len() == id.1 {
                        groups
                            .entry(row.iter().map(GroundTerm::type_name).collect())
                            .or_default()
                            .push(i);
                    }
                }
                for (types, rows) in groups {
                    let alias = self.alias();
                    let mut block = SelectBlock::default();
                    let arrays = types
                        .iter()
                        .enumerate()
                        .map(|(j, ty)| self.bind(Origin::ContextColumn(rows.clone(), j), ty).value)
                        .collect();
                    block.join(Source::Unnest(arrays), alias.clone());
                    let slots = types
                        .iter()
                        .enumerate()
                        .map(|(j, ty)| Slot::typed(ty, Expr::col(&alias, &format!("c{j}"))))
                        .collect();
                    arms.push(self.finish(id, &layout, block, slots, &seed_demand, (vec![], None)));
                }
            } else {
                for (i, (name, row)) in self.request.context.iter().enumerate() {
                    if name != predicate_name(id) || row.len() != id.1 {
                        continue;
                    }
                    let slots = row
                        .iter()
                        .enumerate()
                        .map(|(j, v)| self.bind(Origin::Context(i, j), v.type_name()))
                        .collect();
                    arms.push(self.finish(
                        id,
                        &layout,
                        SelectBlock::default(),
                        slots,
                        &seed_demand,
                        (vec![], None),
                    ));
                }
            }
        }
        for step in [false, true] {
            if step {
                if let Some(step) = def.linear_step().filter(|_| recursive && !proof) {
                    if let Some(reverse) =
                        self.reverse_walk(&step, &demand, &layout, &name, &arms)?
                    {
                        self.visiting.remove(id);
                        self.inputs.insert(id.clone(), reverse.clone());
                        return Ok(reverse);
                    }
                    if !self.reverse.contains_key(id)
                        && !demand
                            .iter()
                            .any(|slot| slot.as_ref().is_some_and(|s| s.value != Expr::Null))
                        && self.uses.get(id) == Some(&2)
                    {
                        let seeds = self.program.walk_seeds(id, &step);
                        if !seeds.is_empty()
                            && seeds.iter().all(|s| {
                                s.joins
                                    .iter()
                                    .all(|a| self.demands.contains_key(&a.relation))
                            })
                        {
                            self.restrict_seeds(&mut arms, &layout, &seeds)?;
                        }
                    }
                }
            }
            let mut clauses = def.clauses.iter().collect::<Vec<_>>();
            if proof {
                clauses.sort_by_key(|c|c.tests.iter().any(|t|matches!(t,Test::Not(a) if !self.program.definitions[&a.relation].clauses.is_empty())));
            }
            for clause in clauses {
                let is_step = clause.joins.iter().any(|a| a.relation == *id);
                if step != is_step || !accepts(&clause.head, &demand) {
                    continue;
                }
                let reversed = self.reverse.get(id).cloned();
                let clause = if clause.recursive {
                    reversed.as_ref().unwrap_or(clause)
                } else {
                    clause
                };
                let (block, slots, children, path) = self.clause(clause, &demand)?;
                if !is_step && !proof && !recursive {
                    for branch in self.split_storage(block) {
                        arms.push(self.finish(
                            id,
                            &layout,
                            branch,
                            slots.clone(),
                            &demand,
                            (vec![], None),
                        ));
                    }
                } else {
                    arms.push(self.finish(
                        id,
                        &layout,
                        block,
                        slots,
                        &seed_demand,
                        (children, path),
                    ));
                }
            }
        }
        self.visiting.remove(id);
        if arms.is_empty() {
            let mut block = SelectBlock::default();
            for col in layout.columns() {
                let value = layout
                    .types
                    .iter()
                    .enumerate()
                    .find_map(|(i, ty)| {
                        if col != format!("t{i}_value") || !layout.pg {
                            return None;
                        }
                        let storage = if layout.uuid[i] {
                            "uuid"
                        } else {
                            match ty.as_str() {
                                "int" => "bigint",
                                "boolean" => "boolean",
                                _ => "text",
                            }
                        };
                        Some(Expr::Native(Box::new(Expr::Null), storage.into()))
                    })
                    .unwrap_or(Expr::Null);
                block.project(value, &col);
            }
            block.test(Expr::False);
            arms.push(Query::Select(block));
        }
        let body = if recursive && self.profile.array_scans {
            recursive_body(arms, &name)
        } else {
            compound(
                arms,
                !recursive
                    && !def
                        .clauses
                        .iter()
                        .any(|c| c.joins.iter().any(|a| a.relation == *id))
                    && !(def.clauses.is_empty() && def.declared),
            )
        };
        let source = if recursive || (shared && !def.clauses.is_empty()) {
            self.ctes.push(CTE {
                name,
                columns: layout.columns(),
                body,
            });
            source
        } else {
            Source::Derived(Box::new(body))
        };
        let input = Input { source, layout };
        self.inputs.insert(id.clone(), input.clone());
        Ok(input)
    }
    /// Keep distinct native storage variants in separate positive arms.
    /// A shared or recursive producer retains its common row layout.
    fn split_storage(&self, block: SelectBlock) -> Vec<SelectBlock> {
        let mut variants = vec![block];
        for index in 0..variants[0].from.len() {
            let Source::Derived(query) = &variants[0].from[index].source else {
                continue;
            };
            let Query::Union { all: true, arms } = query.as_ref() else {
                continue;
            };
            if arms.len() * variants.len() > self.profile.max_storage_variants {
                continue;
            }
            let typed=arms.iter().any(|q|matches!(q,Query::Select(block) if block.projection.iter().any(|(_,name)|name.ends_with("_tag"))));
            if !typed {
                continue;
            }
            let arms = arms.clone();
            variants = variants
                .into_iter()
                .flat_map(|block| {
                    arms.iter().map(move |arm| {
                        let mut branch = block.clone();
                        branch.from[index].source = Source::Derived(Box::new(arm.clone()));
                        branch
                    })
                })
                .collect();
        }
        variants
    }

    /// Seed a forward walk from independent caller joins. A disjunction of
    /// probes retains every reachable key without multiplying seed rows.
    fn restrict_seeds(
        &mut self,
        arms: &mut Vec<Query>,
        layout: &Layout,
        seeds: &[crate::clause::SeedJoin],
    ) -> Result<(), String> {
        if arms.is_empty() {
            return Ok(());
        }
        let alias = self.alias();
        let slots = layout.slots(&alias);
        let mut probes = vec![];
        for seed in seeds {
            let mut block = SelectBlock::default();
            let mut env = Env::new();
            for atom in &seed.joins {
                self.join_atom(atom, &mut block, &mut env)?;
            }
            for (pos, name) in &seed.keys {
                block.test(slots[*pos].eq(&env[name]));
            }
            block.project(Expr::Integer(1), "");
            probes.push(Expr::Exists(Box::new(Query::Select(block))));
        }
        let mut block = SelectBlock::default();
        block.join(
            Source::Derived(Box::new(compound(std::mem::take(arms), true))),
            alias,
        );
        block.test(Expr::Or(probes));
        layout.project(&mut block, &slots);
        arms.push(Query::Select(block));
        Ok(())
    }

    /// A bound moving endpoint can walk back to the original grant rows.
    /// The grant itself is a valid zero-hop result for non-strict walks.
    fn reverse_walk(
        &mut self,
        step: &crate::clause::LinearStep,
        demand: &Demand,
        layout: &Layout,
        name: &str,
        arms: &[Query],
    ) -> Result<Option<Input>, String> {
        let Some(key) = demand[step.moving].as_ref() else {
            return Ok(None);
        };
        if self
            .reverse_target(&self.program.definitions[&step.rule.head.relation], demand)
            .is_none()
            || key.value == Expr::Null
            || self.reverse.contains_key(&step.rule.head.relation)
            || arms.is_empty()
            || !concrete(key.ty())
            || layout.types[step.moving] != key.ty()
        {
            return Ok(None);
        }
        let mut seed = SelectBlock::default();
        seed.project(key.value.clone(), "node");
        seed.test(key.value.clone().present());
        let edge = self.input(&step.edge)?;
        let edge_alias = self.alias();
        let edge_slots = edge.layout.slots(&edge_alias);
        let path = self.alias();
        let node = Slot::typed(key.ty(), Expr::col(&path, "node"));
        let mut hop = SelectBlock::default();
        hop.join(Source::Table(name.into()), path);
        hop.join(edge.source, edge_alias);
        hop.test(edge_slots[step.from].eq(&node));
        hop.project(edge_slots[1 - step.from].value.clone(), "node");
        self.ctes.push(CTE {
            name: name.into(),
            columns: vec!["node".into()],
            body: compound(vec![Query::Select(seed), Query::Select(hop)], false),
        });
        let mut grants = SelectBlock::default();
        let alias = self.alias();
        let mut slots = layout.slots(&alias);
        grants.join(
            Source::Derived(Box::new(compound(arms.to_vec(), true))),
            alias,
        );
        let path = self.alias();
        grants.join(Source::Table(name.into()), path.clone());
        grants.test(slots[step.moving].eq(&Slot::typed(key.ty(), Expr::col(&path, "node"))));
        slots[step.moving] = key.clone();
        layout.project(&mut grants, &slots);
        grants.distinct = true;
        Ok(Some(Input {
            source: Source::Derived(Box::new(Query::Select(grants))),
            layout: layout.clone(),
        }))
    }

    fn finish(
        &self,
        id: &Relation,
        layout: &Layout,
        mut block: SelectBlock,
        slots: Vec<Slot>,
        demand: &Demand,
        proof: (Vec<Expr>, Option<Expr>),
    ) -> Query {
        for (i, slot) in slots.iter().enumerate() {
            if let Some(bound) = &demand[i] {
                if bound.value == Expr::Null {
                    block.test(slot.restrict(bound.ty(), self.profile));
                } else if slot.value != Expr::Null {
                    block.test(slot.eq(bound));
                }
            }
        }
        layout.project(&mut block, &slots);
        if layout.proof {
            let mut values = vec![Expr::Text(predicate_name(id).to_owned())];
            for slot in &slots {
                values.push(slot.tag.clone());
                values.push(slot.value.clone());
            }
            let key = Expr::JsonArray(values);
            let (children, path) = proof;
            let mut tree = vec![key.clone()];
            tree.extend(children);
            block.project(Expr::JsonConcat(tree), "proof");
            if layout.path {
                if let Some(path) = path {
                    block.test(
                        Expr::ProofContains(Box::new(path.clone()), Box::new(key.clone())).negate(),
                    );
                    block.project(Expr::ProofAppend(Box::new(path), Box::new(key)), "path");
                } else {
                    block.project(
                        Expr::JsonArray(vec![Expr::Cast(Box::new(key), Storage::Text)]),
                        "path",
                    );
                }
            }
        }
        Query::Select(block)
    }
}

impl Planner<'_> {
    /// Literal and type restrictions can break a syntactic self edge. Expand
    /// just its compatible producers so the SQL does not introduce a cycle.
    fn acyclic_call(&mut self, atom: &Atom) -> Result<Input, String> {
        let id = &atom.relation;
        let def = &self.program.definitions[id];
        let layout = Layout {
            uuid: def.types.iter().map(|ty| self.uuid_type(ty)).collect(),
            pg: self.profile.array_scans,
            types: def.types.clone(),
            live: vec![true; id.1],
            proof: self.request.mode == Mode::Proof,
            path: false,
        };
        let demand = atom
            .terms
            .iter()
            .zip(&atom.types)
            .map(|(term, ty)| match term {
                Term::Literal(ty, value) => literal(ty, value).ok(),
                _ if !ty.is_empty() => Some(Slot::typed(ty, Expr::Null)),
                _ => None,
            })
            .collect::<Demand>();
        let mut arms = vec![];
        for mapping in &def.mappings {
            if !mapping
                .types
                .iter()
                .zip(&atom.types)
                .all(|(a, b)| compatible(a, b))
            {
                continue;
            }
            let (block, slots) = self.mapped(id, mapping)?;
            arms.push(self.finish(id, &layout, block, slots, &vec![None; id.1], (vec![], None)));
        }
        if def.declared
            && self.store.is_some_and(|store| {
                store
                    .data()
                    .tables
                    .iter()
                    .any(|t| t.predicate.name == predicate_name(id) && t.predicate.arity == id.1)
            })
        {
            let (block, slots) = self.split(id, def);
            let children = vec![];
            arms.push(self.finish(id, &layout, block, slots, &demand, (children, None)));
        }
        for (i, (name, row)) in self.request.context.iter().enumerate() {
            if name == predicate_name(id) && row.len() == id.1 {
                let slots = row
                    .iter()
                    .enumerate()
                    .map(|(j, v)| self.bind(Origin::Context(i, j), v.type_name()))
                    .collect();
                arms.push(self.finish(
                    id,
                    &layout,
                    SelectBlock::default(),
                    slots,
                    &demand,
                    (vec![], None),
                ));
            }
        }
        for clause in &def.clauses {
            if !crate::clause::compatible(atom, &clause.head) {
                continue;
            }
            if clause.recursive {
                return Err(format!("Unresolved recursion in {}", id.0));
            }
            let (block, slots, children, path) = self.clause(clause, &demand)?;
            arms.push(self.finish(
                id,
                &layout,
                block,
                slots,
                &vec![None; id.1],
                (children, path),
            ));
        }
        if arms.is_empty() {
            let mut block = SelectBlock::default();
            for col in layout.columns() {
                let value = layout
                    .types
                    .iter()
                    .enumerate()
                    .find_map(|(i, ty)| {
                        if col != format!("t{i}_value") || !layout.pg {
                            return None;
                        }
                        let storage = if layout.uuid[i] {
                            "uuid"
                        } else {
                            match ty.as_str() {
                                "int" => "bigint",
                                "boolean" => "boolean",
                                _ => "text",
                            }
                        };
                        Some(Expr::Native(Box::new(Expr::Null), storage.into()))
                    })
                    .unwrap_or(Expr::Null);
                block.project(value, &col);
            }
            block.test(Expr::False);
            arms.push(Query::Select(block));
        }
        Ok(Input {
            source: Source::Derived(Box::new(compound(arms, true))),
            layout,
        })
    }
    fn join_atom(
        &mut self,
        atom: &Atom,
        block: &mut SelectBlock,
        env: &mut Env,
    ) -> Result<(Option<Expr>, Option<Expr>), String> {
        let specialize = self.program.definitions[&atom.relation]
            .clauses
            .iter()
            .any(|c| {
                c.unbound
                    .iter()
                    .any(|&i| matches!(atom.terms[i], Term::Literal(..)))
            })
            && !self.program.definitions[&atom.relation]
                .clauses
                .iter()
                .any(|c| c.recursive);
        let recursive_call = self.visiting.contains(&atom.relation)
            && self.program.definitions[&atom.relation]
                .clauses
                .iter()
                .any(|c| c.recursive && crate::clause::compatible(atom, &c.head));
        let input = if recursive_call && !self.inputs.contains_key(&atom.relation) {
            let saved = self.demands.remove(&atom.relation);
            self.visiting.remove(&atom.relation);
            let inner = self.input(&atom.relation)?;
            self.visiting.insert(atom.relation.clone());
            if let Some(d) = saved {
                self.demands.insert(atom.relation.clone(), d);
            }
            inner
        } else if specialize
            || (self.visiting.contains(&atom.relation) && !self.inputs.contains_key(&atom.relation))
        {
            self.acyclic_call(atom)?
        } else {
            self.input(&atom.relation)?
        };
        let alias = self.alias();
        let slots = input.layout.slots(&alias);
        block.join(input.source, alias.clone());
        for (i, term) in atom.terms.iter().enumerate() {
            let slot = &slots[i];
            block.test(slot.restrict(&atom.types[i], self.profile));
            match term {
                Term::Wildcard => (),
                Term::Var(name) if !env.contains_key(name) => {
                    env.insert(name.clone(), slot.clone());
                }
                _ => {
                    let mut rhs = self.term(term, env)?;
                    if self.profile.array_scans
                        && slot.ty().is_empty()
                        && matches!(rhs.ty(), "int" | "boolean")
                    {
                        rhs.value = Expr::Cast(Box::new(rhs.value), Storage::Text);
                    }
                    block.test(slot.eq(&rhs))
                }
            }
        }
        Ok((
            input.layout.proof.then(|| Expr::col(&alias, "proof")),
            input.layout.path.then(|| Expr::col(&alias, "path")),
        ))
    }
    fn clause(&mut self, clause: &Clause, demand: &Demand) -> Result<Arm, String> {
        let mut block = SelectBlock::default();
        let mut env = Env::new();
        for &i in &clause.unbound {
            if let (Term::Var(v), Some(slot)) = (&clause.head.terms[i], &demand[i]) {
                env.insert(v.clone(), slot.clone());
            }
        }
        let mut children = vec![];
        let mut path = None;
        for atom in &clause.joins {
            if clause.head.relation.0 == "allow" && self.actor_gate.as_ref() == Some(&atom.relation)
            {
                continue;
            }
            let (child, route) = self.join_atom(atom, &mut block, &mut env)?;
            children.extend(child);
            if atom.relation == clause.head.relation {
                path = route;
            }
        }
        for (name, term) in &clause.equalities {
            let value = self.term(term, &env)?;
            env.insert(name.clone(), value);
        }
        for test in &clause.tests {
            match test {
                Test::Not(atom) => {
                    let mut anti = SelectBlock::default();
                    self.join_atom(atom, &mut anti, &mut env.clone())?;
                    anti.project(Expr::Integer(1), "");
                    block.test(Expr::Exists(Box::new(Query::Select(anti))).negate());
                }
                Test::Compare(left, op, right) => {
                    let l = self.term(left, &env)?;
                    let r = self.term(right, &env)?;
                    let cmp = comparison(op)?;
                    let expr = match cmp {
                        Comparison::Eq => l.eq(&r),
                        Comparison::Ne => l.eq(&r).negate(),
                        _ if !compatible(l.ty(), r.ty()) => Expr::False,
                        _ => {
                            // Dynamic columns may carry identity tags alongside primitives.
                            block.test(l.restrict("primitive", self.profile));
                            block.test(r.restrict("primitive", self.profile));
                            let value = if l.ty() != "int" && l.ty() != "boolean" {
                                l.value.collate()
                            } else {
                                l.value
                            };
                            let test = value.compare(cmp, r.value);
                            if l.tag == r.tag {
                                test
                            } else {
                                Expr::And(vec![l.tag.eq(r.tag), test])
                            }
                        }
                    };
                    block.test(expr);
                }
            }
        }
        for (term, values) in &clause.literal_filters {
            let slot = self.term(term, &env)?;
            let mut options = BTreeMap::<String, Vec<Expr>>::new();
            for v in values {
                let v = self.term(v, &env)?;
                if compatible(slot.ty(), v.ty()) {
                    options.entry(v.ty().into()).or_default().push(v.value);
                }
            }
            let mut arms = vec![];
            for (ty, values) in options {
                let expr = Expr::In(Box::new(slot.value.clone()), values);
                let guard = slot.restrict(&ty, self.profile);
                arms.push(if guard == Expr::True {
                    expr
                } else {
                    Expr::And(vec![guard, expr])
                });
            }
            block.test(match arms.len() {
                0 => Expr::False,
                1 => arms.pop().unwrap(),
                _ => Expr::Or(arms),
            });
        }
        let mut slots = vec![];
        for (i, term) in clause.head.terms.iter().enumerate() {
            let slot = if clause.unbound.contains(&i) {
                demand[i]
                    .clone()
                    .unwrap_or_else(|| Slot::typed(&clause.head.types[i], Expr::Null))
            } else {
                self.term(term, &env)?
            };
            block.test(slot.restrict(&clause.head.types[i], self.profile));
            slots.push(slot);
        }
        Ok((block, slots, children, path))
    }
    /// Distribute a bounded positive union under EXISTS; anti-joins remain
    /// whole probes so a match in any denied arm still overrides every grant.
    fn membership(&self, block: SelectBlock) -> Expr {
        if let Some(Join {
            source: Source::Derived(query),
            ..
        }) = block.from.first()
        {
            if let Query::Union { all: true, arms } = query.as_ref() {
                if arms.len() <= self.profile.max_storage_variants {
                    return Expr::Or(
                        arms.iter()
                            .map(|q| {
                                let mut arm = block.clone();
                                arm.from[0].source = Source::Derived(Box::new(q.clone()));
                                Expr::Exists(Box::new(Query::Select(arm)))
                            })
                            .collect(),
                    );
                }
            }
        }
        Expr::Exists(Box::new(Query::Select(block)))
    }

    /// Pull a common unary actor test out of all grant arms. A second use
    /// of the actor in each arm keeps the rule range-restricted after removal.
    fn actor_gate(&self, id: &Relation, demand: &Demand) -> Option<Relation> {
        if self.request.predicate != "authorize"
            || self.request.mode != Mode::Check
            || !matches!(self.request.args.first(), Some(Argument::Bound(_)))
        {
            return None;
        }
        let def = self.program.definitions.get(id)?;
        if def.declared || def.context || !def.mappings.is_empty() {
            return None;
        }
        let mut clauses = def.clauses.iter().filter(|c| accepts(&c.head, demand));
        let first = clauses.next()?;
        if first.recursive {
            return None;
        }
        let is_gate = |atom: &Atom, c: &Clause| {
            atom.terms.len() == 1
                && atom.terms[0].variable().is_some()
                && atom.terms[0] == c.head.terms[0]
                && c.joins.iter().any(|other| {
                    other.relation != atom.relation && other.terms.contains(&atom.terms[0])
                })
        };
        let mut candidates = first
            .joins
            .iter()
            .filter(|a| is_gate(a, first))
            .collect::<Vec<_>>();
        for clause in clauses {
            if clause.recursive {
                return None;
            }
            candidates.retain(|a| {
                clause.joins.iter().any(|other| {
                    other.relation == a.relation && a.types == other.types && is_gate(other, clause)
                })
            });
        }
        let gate = candidates.first()?;
        if self.uses.get(&gate.relation).copied().unwrap_or(0)
            != def
                .clauses
                .iter()
                .filter(|c| accepts(&c.head, demand))
                .count()
        {
            return None;
        }
        Some(gate.relation.clone())
    }

    fn root(
        &mut self,
        id: &Relation,
        deny: Option<&Relation>,
        args: &Demand,
    ) -> Result<(Query, Vec<String>), String> {
        self.actor_gate = self.actor_gate(id, &self.demands[id]);
        let gate = if let Some(relation) = self.actor_gate.clone() {
            self.uses.insert(relation.clone(), 1);
            let input = self.input(&relation)?;
            let alias = self.alias();
            let mut block = SelectBlock::default();
            block.join(input.source, alias.clone());
            block.project(Expr::Integer(1), "");
            block.test(input.layout.slots(&alias)[0].eq(args[0].as_ref().ok_or("Missing actor")?));
            Some(Expr::Exists(Box::new(Query::Select(block))))
        } else {
            None
        };
        let input = self.input(id)?;
        let alias = self.alias();
        let slots = input.layout.slots(&alias);
        let mut block = SelectBlock::default();
        block.join(input.source, alias.clone());
        let mut columns = vec![];
        for (i, slot) in slots.iter().enumerate() {
            if let Some(bound) = &args[i] {
                if matches!(self.request.args[i], Argument::Outer(_)) {
                    block.test(bound.value.clone().present());
                    if self.program.definitions[id]
                        .clauses
                        .iter()
                        .any(|c| c.unbound.contains(&i))
                    {
                        block.test(Expr::Or(vec![
                            Expr::And(vec![
                                Expr::IsNull(Box::new(slot.value.clone())),
                                slot.restrict(bound.ty(), self.profile),
                            ]),
                            slot.eq(bound),
                        ]));
                    } else {
                        block.test(slot.eq(bound));
                    }
                } else {
                    block.test(slot.eq(bound));
                }
            }
            if let Argument::Free(ty) = &self.request.args[i] {
                let ty = if ty == "bool" { "boolean" } else { ty.as_str() };
                block.test(slot.restrict(ty, self.profile));
                if !self.request.candidates.is_empty() {
                    if self.profile.array_scans {
                        let candidate = self.bind(Origin::Candidates, ty);
                        let alias = self.alias();
                        block.join(Source::Unnest(vec![candidate.value]), alias.clone());
                        block.test(slot.eq(&Slot::typed(ty, Expr::col(&alias, "c0"))));
                    } else {
                        let mut candidates = vec![];
                        for (j, value) in self.request.candidates.iter().enumerate() {
                            let candidate = self.bind(Origin::Candidate(j), value.type_name());
                            candidates.push(slot.eq(&candidate));
                        }
                        block.test(Expr::Or(candidates));
                    }
                }
                if self.request.mode == Mode::Bindings {
                    if self.request.equalities.iter().any(|(_, right)| *right == i) {
                        continue;
                    }
                    let ty = if !concrete(ty) {
                        slot.ty().to_owned()
                    } else {
                        ty.to_owned()
                    };
                    if ty.is_empty() {
                        block.project(slot.tag.clone(), &format!("t{i}_tag"));
                    }
                    let value = slot.value.clone();
                    block.project(value, &format!("t{i}_value"));
                    columns.push(ty);
                }
            }
        }
        for &(left, right) in &self.request.equalities {
            let a = slots.get(left).ok_or("Invalid binding equality")?;
            let b = slots.get(right).ok_or("Invalid binding equality")?;
            block.test(a.eq(b));
        }
        if let Some(deny) = deny {
            let input = self.input(deny)?;
            let alias = self.alias();
            let mut anti = SelectBlock::default();
            anti.join(input.source, alias.clone());
            for (i, slot) in input.layout.slots(&alias).iter().enumerate() {
                let test = slot.eq(&slots[i]);
                anti.test(Expr::Or(vec![
                    Expr::IsNull(Box::new(slot.value.clone())),
                    test,
                ]));
            }
            anti.project(Expr::Integer(1), "");
            block.test(Expr::Exists(Box::new(Query::Select(anti))).negate());
        }
        if self.request.mode == Mode::Proof {
            block.project(Expr::col(&alias, "proof"), "proof");
        }
        if block.projection.is_empty() {
            block.project(Expr::Integer(1), "");
        }
        match self.request.mode {
            Mode::Check => {
                let membership = self.membership(block);
                let result = if let Some(gate) = gate {
                    Expr::And(vec![gate, membership])
                } else {
                    membership
                };
                return Ok((
                    Query::Select(SelectBlock {
                        projection: vec![(result, String::new())],
                        ..Default::default()
                    }),
                    columns,
                ));
            }
            Mode::Bindings => {
                block.distinct =
                    self.request.predicate == "authorize" || !self.request.candidates.is_empty()
            }
            Mode::Proof => block.limit = Some(1),
        }
        Ok((Query::Select(block), columns))
    }
}

/// Policy-owned literals may specialize an action without embedding request data.
pub(crate) fn known_action(program: &Program, action: &str) -> bool {
    program
        .definitions
        .values()
        .flat_map(|d| &d.clauses)
        .any(|clause| {
            clause
                .head
                .terms
                .iter()
                .any(|t| matches!(t,Term::Literal(ty,v) if ty=="string" && v==action))
        })
}

fn empty(request: &Request) -> SqlPlan {
    let mut block = SelectBlock::default();
    let columns = request
        .args
        .iter()
        .enumerate()
        .filter_map(|(i, a)| match a {
            Argument::Free(ty) if !request.equalities.iter().any(|(_, right)| *right == i) => {
                Some(ty.clone())
            }
            _ => None,
        })
        .collect::<Vec<_>>();
    if request.mode != Mode::Check {
        block.test(Expr::False);
        for ty in &columns {
            if !concrete(ty) {
                block.project(Expr::Null, "");
            }
            block.project(Expr::Null, "");
        }
    }
    if block.projection.is_empty() {
        block.project(Expr::False, "");
    }
    SqlPlan {
        ctes: vec![],
        body: Query::Select(block),
        recursive: false,
        params: vec![],
        origins: vec![],
        columns,
    }
}

fn propagated_demand(request: &Request, demand: Demand) -> Demand {
    let mut propagated = demand;
    for (i, arg) in request.args.iter().enumerate() {
        if let Argument::Free(ty) = arg {
            if !ty.is_empty() {
                propagated[i] = Some(Slot::typed(
                    if ty == "bool" { "boolean" } else { ty },
                    Expr::Null,
                ));
            }
        }
    }
    for (i, arg) in request.args.iter().enumerate() {
        if let Argument::Outer(ty) = arg {
            let selected = matches!(
                (request.traversal.as_deref(), i),
                (Some("actor"), 0) | (Some("resource"), 2)
            );
            if !selected {
                propagated[i] = Some(Slot::typed(ty, Expr::Null));
            }
        }
    }
    propagated
}

impl<'a> Planner<'a> {
    fn new(
        program: &'a Program,
        request: &'a Request,
        profile: DialectProfile,
        namespace: usize,
    ) -> Self {
        Self {
            store: None,
            program,
            request,
            profile,
            ctes: vec![],
            origins: vec![],
            next_alias: namespace,
            uses: BTreeMap::new(),
            inputs: BTreeMap::new(),
            demands: BTreeMap::new(),
            visiting: BTreeSet::new(),
            reverse: BTreeMap::new(),
            actor_gate: None,
        }
    }

    // Use the same type and literal propagation as the final plan. A helper
    // can forward the action through several calls before selecting a walk.
    fn topology(&self, demand: Demand) -> BTreeSet<(Relation, bool)> {
        let mut probe = Self::new(self.program, self.request, self.profile, 0);
        probe.collect_demands(&("allow".into(), 3), demand.clone());
        if self.program.definitions.contains_key(&("deny".into(), 3)) {
            probe.collect_demands(&("deny".into(), 3), demand);
        }
        probe
            .demands
            .iter()
            .filter_map(|(id, demand)| {
                let def = self.program.definitions.get(id)?;
                let recursive = def
                    .clauses
                    .iter()
                    .any(|c| c.recursive && accepts(&c.head, demand));
                let hoisted =
                    !def.clauses.is_empty() && probe.uses.get(id).is_some_and(|uses| *uses > 1);
                (recursive || hoisted).then(|| (id.clone(), recursive))
            })
            .collect()
    }

    fn action_group(&self, demand: &Demand) -> Option<BTreeSet<String>> {
        if !self.request.shared_action || self.request.predicate != "authorize" {
            return None;
        }
        let [
            _,
            Argument::Bound(GroundTerm::Constant(Value::String(action))),
            _,
        ] = self.request.args.as_slice()
        else {
            return None;
        };
        let candidates = self
            .program
            .definitions
            .values()
            .flat_map(|def| &def.clauses)
            .flat_map(|clause| &clause.head.terms)
            .filter_map(|term| match term {
                Term::Literal(ty, value) if ty == "string" => Some(value),
                _ => None,
            })
            .collect::<BTreeSet<_>>();
        if candidates.is_empty() {
            return None;
        }
        // Unknown actions can match variable heads, but cannot match a
        // policy literal. Keep the request value out of the plan and cache.
        if !candidates.contains(action) {
            return Some(BTreeSet::new());
        }
        let topology = |name: &str| {
            let mut scoped = demand.clone();
            scoped[1] = Some(Slot::typed("string", Expr::Text(name.into())));
            self.topology(scoped)
        };
        let target = topology(action);
        let group = candidates
            .into_iter()
            .filter(|name| topology(name) == target)
            .cloned()
            .collect::<BTreeSet<_>>();
        // Combining otherwise compatible branches may introduce a second
        // reference to a producer or widen a literal-constrained self edge.
        let mut merged = demand.clone();
        merged[1].as_mut().unwrap().actions = Some(group.clone());
        if self.topology(merged) != target {
            return Some([action.clone()].into());
        }
        Some(group)
    }
}

pub fn build(
    program: &Program,
    request: &Request,
    profile: DialectProfile,
) -> Result<SqlPlan, String> {
    build_scoped(program, request, profile, 0)
}

pub(crate) fn build_scoped(
    program: &Program,
    request: &Request,
    profile: DialectProfile,
    namespace: usize,
) -> Result<SqlPlan, String> {
    build_grouped(program, request, profile, namespace).map(|(plan, _)| plan)
}

pub(crate) fn build_grouped(
    program: &Program,
    request: &Request,
    profile: DialectProfile,
    namespace: usize,
) -> Result<(SqlPlan, Option<BTreeSet<String>>), String> {
    build_for_store(program, request, profile, namespace, None)
}

/// Plan a compact split store and retain the evaluation-local type mapping.
pub fn build_split(
    program: &Program,
    request: &Request,
    store: &crate::compact::StoreSnapshot,
) -> Result<(SqlPlan, crate::compact::EvaluationCodec), String> {
    if store
        .data()
        .tables
        .iter()
        .any(|t| t.terms.len() != t.predicate.arity)
    {
        return Err("Invalid predicate table arity".into());
    }
    let (mut plan, _) = build_for_store(
        program,
        request,
        DialectProfile {
            compact_tags: true,
            ..DialectProfile::SQLITE
        },
        0,
        Some(store),
    )?;
    let codec = plan.resolve_tags(&store.data().identity_codec, request)?;
    Ok((plan, codec))
}

/// Plan against a unified SQLite fact table using its identity assignments.
/// Retain the returned codec to decode dynamic bindings and proof witnesses.
pub fn build_unified(
    program: &Program,
    request: &Request,
    profile: DialectProfile,
    snapshot: &crate::compact::IdentityCodecSnapshot,
) -> Result<(SqlPlan, crate::compact::EvaluationCodec), String> {
    if profile.array_scans {
        return Err("Unified compact planning requires SQLite".into());
    }
    let (mut plan, _) = build_for_store(
        program,
        request,
        DialectProfile {
            compact_tags: true,
            ..profile
        },
        0,
        None,
    )?;
    let codec = plan.resolve_tags(snapshot, request)?;
    Ok((plan, codec))
}

pub(crate) fn build_for_store<'a>(
    program: &'a Program,
    request: &'a Request,
    profile: DialectProfile,
    namespace: usize,
    store: Option<&'a crate::compact::StoreSnapshot>,
) -> Result<(SqlPlan, Option<BTreeSet<String>>), String> {
    let mut planner = Planner::new(program, request, profile, namespace);
    planner.store = store;
    let auth = request.predicate == "authorize";
    let id = (
        if auth {
            "allow".into()
        } else {
            request.predicate.clone()
        },
        request.args.len(),
    );
    let deny = ("deny".into(), id.1);
    let deny = (auth && program.definitions.contains_key(&deny)).then_some(deny);
    let mut demand = vec![];
    for (i, arg) in request.args.iter().enumerate() {
        let mut slot = None;
        // Callers query allow directly. Use the same finite head
        // literal class as the cache, while leaving the root bind intact.
        if id.0 == "allow" && !auth && i == 1 && id.1 == 3 {
            if let Argument::Bound(value) = arg {
                let literal_value = match value.value() {
                    Value::Int64(n) => Some(Expr::Integer(n)),
                    Value::String(s) => Some(Expr::Text(s)),
                    Value::Boolean(b) => Some(Expr::Boolean(b)),
                    Value::Array(_) => None,
                };
                if let Some(literal_value) = literal_value {
                    if program.definitions.values().flat_map(|d|&d.clauses).flat_map(|c|&c.head.terms).any(|t|matches!(t,Term::Literal(ty,v) if ty==value.type_name() && literal(ty,v).is_ok_and(|s|s.value==literal_value))){
                        slot=Some(Slot::typed(value.type_name(),literal_value));
                    }
                }
            }
        }
        if auth && !request.shared_action && i == 1 && id.1 == 3 {
            if let Argument::Bound(GroundTerm::Constant(Value::String(action))) = arg {
                if known_action(program, action) {
                    slot = Some(Slot::typed("string", Expr::Text(action.clone())));
                } else if program.definitions.get(&id).is_none_or(|d| {
                    d.mappings.is_empty()
                        && !d.declared
                        && d.clauses
                            .iter()
                            .all(|c| matches!(c.head.terms[1], Term::Literal(..)))
                }) {
                    return Ok((empty(request), None));
                }
            }
        }
        let mut slot = match slot {
            Some(v) => Some(v),
            None => planner.query_arg(i)?,
        };
        if id.0 == "allow" && i == 1 && id.1 == 3 {
            if let Some(slot) = &mut slot {
                if !request.shared_action
                    && matches!(slot.value, Expr::Bind(_) | Expr::TypedBind(..))
                {
                    slot.actions = Some(BTreeSet::new());
                }
            }
        }
        demand.push(slot);
    }
    let mut propagated = propagated_demand(request, demand.clone());
    if id.0 == "allow" && !auth && id.1 == 3 {
        demand[1] = planner.query_arg(1)?;
    }
    let group = planner.action_group(&propagated);
    if let Some(actions) = &group {
        let slot = propagated[1].as_mut().unwrap();
        if actions.len() == 1 {
            slot.value = Expr::Text(actions.first().unwrap().clone());
        } else {
            slot.actions = Some(actions.clone());
        }
    }
    if auth
        && (deny.is_none() || !profile.array_scans)
        && program.definitions.get(&id).is_none_or(|d| {
            d.mappings.is_empty()
                && !d.declared
                && d.clauses.iter().all(|c| !accepts(&c.head, &propagated))
        })
    {
        return Ok((empty(request), group));
    }
    planner.collect_demands(&id, propagated.clone());
    if let Some(deny) = &deny {
        planner.collect_demands(deny, propagated);
    }
    // A mapped denial can depend on a recursive relation even when the
    // requested action has no grant. Preserve that dependency in PostgreSQL.
    if id.0 == "allow"
        && (!profile.array_scans || deny.is_none())
        && planner.no_producer(&id, &mut BTreeSet::new())
    {
        return Ok((empty(request), group));
    }
    let (mut body, columns) = planner.root(&id, deny.as_ref(), &demand)?;
    let recursive = planner
        .ctes
        .iter()
        .any(|c| c.name.starts_with("verdict_walk_"));
    let mut origins = Vec::new();
    let mut map = BTreeMap::new();
    let mut compact = |expr: &mut Expr| {
        let (Expr::Bind(slot) | Expr::TypedBind(slot, ..)) = expr else {
            return;
        };
        *slot = *map.entry(*slot).or_insert_with(|| {
            origins.push(planner.origins[*slot - 1].clone());
            origins.len()
        });
    };
    for cte in &mut planner.ctes {
        cte.body.visit_leaves(&mut compact);
    }
    body.visit_leaves(&mut compact);
    planner.origins = origins;
    let params = planner
        .origins
        .iter()
        .map(|o| {
            o.resolve(request)
                .ok_or_else(|| format!("Missing input {o:?}"))
        })
        .collect::<Result<Vec<_>, _>>()?;
    Ok((
        SqlPlan {
            ctes: planner.ctes,
            body,
            recursive,
            params,
            origins: planner.origins,
            columns,
        },
        group,
    ))
}

impl SqlPlan {
    /// Resolve the logical types that survive pruning against one evaluation-local
    /// mapping. Request types also participate when a specialized slot loses its tag.
    pub(crate) fn resolve_tags(
        &mut self,
        snapshot: &crate::compact::IdentityCodecSnapshot,
        request: &Request,
    ) -> Result<crate::compact::EvaluationCodec, String> {
        let mut names = BTreeSet::new();
        let mut collect = |ty: &str| {
            if concrete(ty) && !primitive(ty) && ty != "null" && !names.contains(ty) {
                names.insert(ty.to_owned());
            }
        };
        for ty in &self.columns {
            collect(ty);
        }
        for arg in &request.args {
            match arg {
                Argument::Bound(term) => collect(term.type_name()),
                Argument::Free(ty) if ty == "bool" => (),
                Argument::Free(ty) | Argument::Outer(ty) => collect(ty),
            }
        }
        for term in request
            .context
            .iter()
            .flat_map(|(_, row)| row)
            .chain(request.globals.values())
            .chain(&request.candidates)
        {
            collect(term.type_name());
        }
        self.visit_leaves(&mut |expr| {
            if let Expr::Tag(ty) = expr {
                collect(ty);
            }
        });
        let codec = crate::compact::EvaluationCodec::from_snapshot(
            snapshot,
            &names.into_iter().collect::<Vec<_>>(),
        )?;
        let mut result = Ok(());
        self.visit_leaves(&mut |expr| {
            if let Expr::Tag(ty) = expr {
                if !concrete(ty) {
                    *expr = Expr::Null;
                    return;
                }
                match codec.type_code(ty) {
                    Ok(code) => *expr = Expr::Integer(code),
                    Err(error) => result = Err(error),
                }
            }
        });
        result?;
        Ok(codec)
    }

    fn visit_leaves(&mut self, visitor: &mut impl FnMut(&mut Expr)) {
        for cte in &mut self.ctes {
            cte.body.visit_leaves(visitor);
        }
        self.body.visit_leaves(visitor);
    }

    /// Shift parameter indexes when embedding this plan in a larger statement.
    pub fn offset_binds(&mut self, offset: usize) {
        self.visit_leaves(&mut |expr| {
            if let Expr::Bind(slot) | Expr::TypedBind(slot, ..) = expr {
                *slot += offset;
            }
        });
    }
}

impl Query {
    fn visit_leaves(&mut self, visitor: &mut impl FnMut(&mut Expr)) {
        match self {
            Self::Select(block) => {
                for (e, _) in &mut block.projection {
                    e.visit_leaves(visitor);
                }
                for join in &mut block.from {
                    match &mut join.source {
                        Source::Table(_) => (),
                        Source::Derived(q) => q.visit_leaves(visitor),
                        Source::JsonEach(e) => e.visit_leaves(visitor),
                        Source::Lateral(q) => q.visit_leaves(visitor),
                        Source::Unnest(es) => {
                            for e in es {
                                e.visit_leaves(visitor)
                            }
                        }
                    }
                    for e in &mut join.on {
                        e.visit_leaves(visitor);
                    }
                }
                for e in &mut block.tests {
                    e.visit_leaves(visitor);
                }
            }
            Self::Union { arms, .. } => {
                for q in arms {
                    q.visit_leaves(visitor);
                }
            }
            Self::Values(rows) => {
                for e in rows.iter_mut().flatten() {
                    e.visit_leaves(visitor);
                }
            }
        }
    }
}

impl Expr {
    fn visit_leaves(&mut self, visitor: &mut impl FnMut(&mut Expr)) {
        match self {
            Self::Bind(_) | Self::TypedBind(..) | Self::Tag(_) => visitor(self),
            Self::Negate(e) | Self::Native(e, _) | Self::Epoch(e, _) => e.visit_leaves(visitor),
            Self::Compare(a, _, b) | Self::ProofContains(a, b) | Self::ProofAppend(a, b) => {
                a.visit_leaves(visitor);
                b.visit_leaves(visitor);
            }
            Self::And(xs) | Self::Or(xs) | Self::JsonArray(xs) | Self::JsonConcat(xs) => {
                for x in xs {
                    x.visit_leaves(visitor);
                }
            }
            Self::In(x, xs) => {
                x.visit_leaves(visitor);
                for item in xs {
                    item.visit_leaves(visitor);
                }
            }
            Self::Exists(q) => q.visit_leaves(visitor),
            Self::Collate(x)
            | Self::Cast(x, _)
            | Self::Not(x)
            | Self::IsNull(x)
            | Self::JsonExtract(x, _) => x.visit_leaves(visitor),
            Self::True
            | Self::False
            | Self::Star
            | Self::Null
            | Self::Column(..)
            | Self::Text(_)
            | Self::Boolean(_)
            | Self::Integer(_) => (),
        }
    }
}
