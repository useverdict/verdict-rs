//! Structured relational blocks and symbolic parameter origins for a compiled request.
mod deduction;
mod guard;
mod invariant;
mod mutual;
mod planner;
mod proof;
mod specialize;
mod storage;
use crate::clause::{Atom, Clause, Definition, Mapping, Program, Relation, Term, Test};
use crate::{GroundTerm, Value};
use planner::{accepts, predicate_name};
use proof::proof_fact;
use std::cell::RefCell;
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
    /// A typed context array independent of the order and count of input rows.
    ContextArray(String, Vec<String>, usize),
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
            Self::ContextArray(predicate, types, j) => Some(Value::Array(
                request
                    .context
                    .iter()
                    .filter(|(name, row)| {
                        name == predicate
                            && row
                                .iter()
                                .map(GroundTerm::type_name)
                                .eq(types.iter().map(String::as_str))
                    })
                    .map(|(_, row)| row[*j].value())
                    .collect(),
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
    pub(crate) nodes: Vec<Tree>,
    pub(crate) mapped_sources: BTreeSet<Node>,
    pub(crate) share_tables: bool,
    pub(crate) ctes: Vec<CTE>,
    pub(crate) body: Node,
    pub recursive: bool,
    pub params: Vec<Value>,
    pub origins: Vec<Origin>,
    pub columns: Vec<String>,
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CTE {
    pub name: String,
    pub columns: Vec<String>,
    pub body: Node,
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Query<T = Expr> {
    Select(SelectBlock<T>),
    Union { all: bool, arms: Vec<Node> },
    Values(Vec<Vec<T>>),
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SelectBlock<T = Expr> {
    pub projection: Vec<(T, String)>,
    pub from: Vec<Join<T>>,
    pub tests: Vec<T>,
    pub distinct: bool,
    pub limit: Option<usize>,
}
impl<T> Default for SelectBlock<T> {
    fn default() -> Self {
        Self {
            projection: Vec::new(),
            from: Vec::new(),
            tests: Vec::new(),
            distinct: false,
            limit: None,
        }
    }
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Join<T = Expr> {
    pub source: Source<T>,
    pub alias: String,
    pub on: Vec<T>,
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Source<T = Expr> {
    Table(String),
    Derived(Node),
    JsonEach(T),
    Unnest(Vec<T>),
    Lateral(Node),
}

impl<T> Query<T> {
    /// Freeze a working branch into scalar IDs or open just its immediate
    /// fields for another lowering step. Child queries stay shared.
    fn map<U>(self, mut field: impl FnMut(T) -> U) -> Query<U> {
        match self {
            Self::Union { all, arms } => Query::Union { all, arms },
            Self::Values(rows) => Query::Values(
                rows.into_iter()
                    .map(|row| row.into_iter().map(&mut field).collect())
                    .collect(),
            ),
            Self::Select(block) => Query::Select(SelectBlock {
                projection: block
                    .projection
                    .into_iter()
                    .map(|(expr, name)| (field(expr), name))
                    .collect(),
                from: block
                    .from
                    .into_iter()
                    .map(|join| Join {
                        source: match join.source {
                            Source::Table(name) => Source::Table(name),
                            Source::Derived(query) => Source::Derived(query),
                            Source::Lateral(query) => Source::Lateral(query),
                            Source::JsonEach(value) => Source::JsonEach(field(value)),
                            Source::Unnest(items) => {
                                Source::Unnest(items.into_iter().map(&mut field).collect())
                            }
                        },
                        alias: join.alias,
                        on: join.on.into_iter().map(&mut field).collect(),
                    })
                    .collect(),
                tests: block.tests.into_iter().map(field).collect(),
                distinct: block.distinct,
                limit: block.limit,
            }),
        }
    }
}
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Comparison {
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
}
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Storage {
    Text,
    Integer,
    Real,
}
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Expr {
    Tag(String),
    Negate(Node),
    Column(String, String),
    NativeColumn(String, String),
    Bind(usize),
    TypedBind(usize, String, bool),
    Native(Node, String),
    Boolean(bool),
    Epoch(Node, bool),
    Text(String),
    Integer(i64),
    Null,
    True,
    False,
    Star,
    Compare(Node, Comparison, Node),
    And(Vec<Node>),
    Or(Vec<Node>),
    Not(Node),
    IsNull(Node),
    In(Node, Vec<Node>),
    Exists(Node),
    Collate(Node),
    Cast(Node, Storage),
    JsonArray(Vec<Node>),
    JsonExtract(Node, usize),
    Reference(String, Node),
    Premises(Node),
}

impl Expr {
    fn is_constant(&self) -> bool {
        matches!(
            self,
            Self::Bind(_)
                | Self::TypedBind(..)
                | Self::Text(_)
                | Self::Integer(_)
                | Self::Boolean(_)
        )
    }
    fn col(alias: &str, name: &str) -> Self {
        Self::Column(alias.into(), name.into())
    }
    fn compare(self, op: Comparison, other: Self, arena: &Arena) -> Self {
        if self == other && op == Comparison::Eq {
            return Self::True;
        }
        Self::Compare(arena.expr(self), op, arena.expr(other))
    }
    fn eq(self, other: Self, arena: &Arena) -> Self {
        self.compare(Comparison::Eq, other, arena)
    }
    fn negate(self, arena: &Arena) -> Self {
        match self {
            Self::True => Self::False,
            Self::False => Self::True,
            _ => Self::Not(arena.expr(self)),
        }
    }
    fn collate(self, arena: &Arena) -> Self {
        if matches!(self, Self::Collate(_)) {
            return self;
        }
        Self::Collate(arena.expr(self))
    }
    fn present(self, arena: &Arena) -> Self {
        Self::IsNull(arena.expr(self)).negate(arena)
    }
}
impl<T> SelectBlock<T> {
    /// Only direct work-table references count as recursive compound arms.
    pub(crate) fn scan_position(&self, name: &str) -> Option<usize> {
        self.from
            .iter()
            .position(|join| matches!(&join.source, Source::Table(table) if table == name))
    }
}
impl SelectBlock {
    /// Promote direct comparisons to the join where both operands first
    /// become available. Only strict conjuncts imply non-null operands.
    fn select(&mut self, arena: &Arena) {
        let mut implied = BTreeSet::new();
        let mut prior = BTreeSet::new();
        for join in &mut self.from {
            self.tests.retain(|test| {
                let Expr::Compare(left, _, right) = test else {
                    return true;
                };
                let a = arena.column(*left);
                let b = arena.column(*right);
                if let (Some((a, _)), Some((b, _))) = (a, b) {
                    if (a == join.alias && prior.contains(&b))
                        || (b == join.alias && prior.contains(&a))
                    {
                        join.on.push(test.clone());
                        return false;
                    }
                }
                true
            });
            prior.insert(join.alias.clone());
        }
        for test in self
            .tests
            .iter()
            .chain(self.from.iter().flat_map(|j| &j.on))
        {
            match test {
                Expr::Compare(a, _, b) => {
                    implied.extend([arena.column(*a), arena.column(*b)].into_iter().flatten())
                }
                Expr::In(a, _) => implied.extend(arena.column(*a)),
                _ => (),
            }
        }
        self.tests.retain(|test| {
            let Expr::Not(id) = test else { return true };
            let Expr::IsNull(value) = arena.scalar(*id) else {
                return true;
            };
            arena
                .column(value)
                .is_none_or(|col| !implied.contains(&col))
        });
    }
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
/// A single step can reference the work table directly. PostgreSQL needs
/// a lateral compound only when several steps share that reference.
fn recursive_body(arms: Vec<Query>, name: &str, arena: &Arena) -> Query {
    if arms
        .iter()
        .filter(|arm| matches!(arm, Query::Select(block) if block.scan_position(name).is_some()))
        .count()
        <= 1
    {
        return compound(arms, false, arena);
    }
    let (mut steps, seeds): (Vec<_>, Vec<_>) = arms.into_iter().partition(
        |arm| matches!(arm, Query::Select(block) if block.scan_position(name).is_some()),
    );
    if steps.is_empty() {
        return compound(seeds, false, arena);
    }
    for step in &mut steps {
        let Query::Select(block) = step else {
            unreachable!()
        };
        let i = block.scan_position(name).unwrap();
        let alias = block.from.remove(i).alias;
        block.redirect(&alias, "verdict_current", arena);
    }
    let mut hop = SelectBlock::default();
    hop.join(Source::Table(name.into()), "verdict_current".into());

    hop.join(
        Source::Lateral(arena.query(compound(steps, true, arena))),
        "verdict_step".into(),
    );
    hop.project(Expr::Column("verdict_step".into(), "*".into()), "");
    compound(
        vec![compound(seeds, false, arena), Query::Select(hop)],
        false,
        arena,
    )
}
fn compound(mut arms: Vec<Query>, all: bool, arena: &Arena) -> Query {
    match arms.len() {
        0 => Query::Select(SelectBlock {
            projection: vec![(Expr::Integer(1), String::new())],
            tests: vec![Expr::False],
            ..Default::default()
        }),
        1 => arms.pop().unwrap(),
        _ => Query::Union {
            all,
            arms: arms.into_iter().map(|arm| arena.query(arm)).collect(),
        },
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
    fn eq(&self, other: &Self, arena: &Arena) -> Expr {
        if !compatible(self.ty(), other.ty()) {
            return Expr::False;
        }
        if self == other && self.value.is_constant() {
            return Expr::True;
        }
        if let Expr::Native(_, storage) = &other.value {
            if !matches!(self.value, Expr::Native(..)) && !self.ty().is_empty() {
                return Expr::Native(arena.expr(self.value.clone()), storage.clone())
                    .eq(other.value.clone(), arena);
            }
        }
        if let Expr::Native(left, storage) = &self.value {
            let right = if matches!(other.value, Expr::Native(..)) {
                other.value.clone()
            } else {
                Expr::Native(arena.expr(other.value.clone()), storage.clone())
            };
            return Expr::Native(*left, storage.clone()).eq(right, arena);
        }
        let value = if self.ty() == "int"
            || self.ty() == "boolean"
            || matches!(other.value, Expr::Native(..))
        {
            self.value.clone()
        } else {
            self.value.clone().collate(arena)
        };
        let test = value.eq(other.value.clone(), arena);
        if self.tag == other.tag {
            test
        } else {
            Expr::And(arena.expressions(vec![self.tag.clone().eq(other.tag.clone(), arena), test]))
        }
    }
    fn restrict(&self, ty: &str, profile: DialectProfile, arena: &Arena) -> Expr {
        if ty == "primitive" {
            if self.ty().is_empty() {
                if !profile.compact_tags {
                    return Expr::In(
                        arena.expr(self.tag.clone()),
                        arena.expressions(
                            ["string", "int", "boolean"]
                                .into_iter()
                                .map(|ty| Expr::Tag(ty.into()))
                                .collect(),
                        ),
                    );
                }
                return self
                    .tag
                    .clone()
                    .compare(
                        Comparison::Ge,
                        Expr::Integer(crate::compact::FIRST_IDENTITY_CODE),
                        arena,
                    )
                    .negate(arena);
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
            self.tag.clone().eq(Expr::Tag(ty.into()), arena)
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
type Arm = (SelectBlock, Vec<Slot>, Vec<Expr>);

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct Layout {
    types: Vec<String>,
    uuid: Vec<bool>,
    pg: bool,
    live: Vec<bool>,
    inline: bool,
    walk: Option<String>,
    member: Option<usize>,
}
impl Layout {
    fn columns(&self) -> Vec<String> {
        let mut cols = vec![];
        for (i, ty) in self.types.iter().enumerate() {
            if !self.live[i] {
                continue;
            }
            if ty.is_empty() {
                cols.push(format!("k{i}"));
            }
            cols.push(format!("t{i}"));
        }
        if cols.is_empty() {
            cols.push("unit".into());
        }
        if self.inline {
            cols.push("premises".into());
        }
        cols
    }
    /// A typed empty producer supplies the same layout as a populated arm.
    fn empty(&self, arena: &Arena) -> SelectBlock {
        let mut block = SelectBlock::default();
        for (i, ty) in self.types.iter().enumerate() {
            if !self.live[i] {
                continue;
            }
            if ty.is_empty() {
                block.project(Expr::Null, &format!("k{i}"));
            }
            let value = if self.pg {
                let storage = if self.uuid[i] {
                    "uuid"
                } else {
                    match ty.as_str() {
                        "int" => "bigint",
                        "boolean" => "boolean",
                        _ => "text",
                    }
                };
                Expr::Native(arena.expr(Expr::Null), storage.into())
            } else {
                Expr::Null
            };
            block.project(value, &format!("t{i}"));
        }
        if block.projection.is_empty() {
            block.project(Expr::Integer(1), "unit");
        }
        if self.inline {
            block.project(Expr::Null, "premises");
        }
        block.test(Expr::False);
        block
    }

    fn slots(&self, alias: &str, arena: &Arena) -> Vec<Slot> {
        self.types
            .iter()
            .enumerate()
            .map(|(i, ty)| Slot {
                actions: None,
                tag: if ty.is_empty() {
                    Expr::col(alias, &format!("k{i}"))
                } else {
                    Expr::Tag(ty.clone())
                },
                value: if self.uuid[i] {
                    Expr::Native(
                        arena.expr(Expr::NativeColumn(alias.into(), format!("t{i}"))),
                        "uuid".into(),
                    )
                } else {
                    Expr::col(alias, &format!("t{i}"))
                },
            })
            .collect()
    }
    fn project(&self, block: &mut SelectBlock, slots: &[Slot], arena: &Arena) {
        for (i, slot) in slots.iter().enumerate() {
            if !self.live[i] {
                continue;
            }
            if self.types[i].is_empty() {
                block.project(slot.tag.clone(), &format!("k{i}"));
            }
            let mut value = slot.value.clone();
            if self.uuid[i] && !matches!(value, Expr::Native(..)) {
                value = Expr::Native(arena.expr(value), "uuid".into());
            }
            if self.pg && !self.uuid[i] && matches!(value, Expr::Native(..)) {
                value = Expr::Cast(arena.expr(value), Storage::Text);
            }
            if self.pg && self.types[i].is_empty() && matches!(slot.ty(), "boolean" | "int") {
                value = Expr::Cast(arena.expr(value), Storage::Text);
            }
            block.project(value, &format!("t{i}"));
        }
        if block.projection.is_empty() {
            block.project(Expr::Integer(1), "unit");
        }
    }
}

/// Stable handles for the shared scans and closed guards in a compilation.
/// The public structured plan is materialized only for the final statement.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct Node(pub(crate) u32);

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum Tree {
    Scan(Source, Layout),
    Expr(Expr),
    Query(Query<Node>),
}

#[derive(Default)]
pub(crate) struct Arena {
    nodes: RefCell<Vec<Tree>>,
    interned: RefCell<BTreeMap<Expr, Node>>,
}

impl Arena {
    pub(crate) fn from_nodes(nodes: Vec<Tree>) -> Self {
        Self {
            nodes: RefCell::new(nodes),
            ..Self::default()
        }
    }
    pub(crate) fn into_nodes(self) -> Vec<Tree> {
        self.nodes.into_inner()
    }
    fn add(&self, tree: Tree) -> Node {
        let mut nodes = self.nodes.borrow_mut();
        let id = Node(u32::try_from(nodes.len()).expect("SQL node capacity"));
        nodes.push(tree);
        id
    }
    /// Intern scalar leaves and predicates so the same comparison survives
    /// only once when a bound field crosses several rule boundaries.
    pub(crate) fn expr(&self, expr: Expr) -> Node {
        if matches!(
            expr,
            Expr::Exists(_) | Expr::JsonArray(_) | Expr::Premises(_)
        ) {
            return self.add(Tree::Expr(expr));
        }
        *self
            .interned
            .borrow_mut()
            .entry(expr.clone())
            .or_insert_with(|| self.add(Tree::Expr(expr)))
    }
    pub(crate) fn query(&self, mut query: Query) -> Node {
        if let Query::Select(block) = &mut query {
            block.select(self);
        }
        self.add(Tree::Query(query.map(|value| self.expr(value))))
    }
    fn expressions(&self, items: Vec<Expr>) -> Vec<Node> {
        items.into_iter().map(|item| self.expr(item)).collect()
    }
    fn scan(&self, id: Node) -> (Source, Layout) {
        let Tree::Scan(source, layout) = &self.nodes.borrow()[id.0 as usize] else {
            unreachable!()
        };
        (source.clone(), layout.clone())
    }
    pub(crate) fn column(&self, id: Node) -> Option<(String, String)> {
        match self.scalar(id) {
            Expr::Column(alias, name) | Expr::NativeColumn(alias, name) => Some((alias, name)),
            Expr::Native(inner, _) | Expr::Collate(inner) | Expr::Cast(inner, Storage::Text) => {
                self.column(inner)
            }
            _ => None,
        }
    }
    pub(crate) fn scalar(&self, id: Node) -> Expr {
        let Tree::Expr(expr) = &self.nodes.borrow()[id.0 as usize] else {
            unreachable!()
        };
        expr.clone()
    }
    pub(crate) fn relation(&self, id: Node) -> Query {
        let Tree::Query(query) = &self.nodes.borrow()[id.0 as usize] else {
            unreachable!()
        };
        let query = query.clone();
        query.map(|id| self.scalar(id))
    }
}
struct Planner<'a> {
    store: Option<&'a crate::compact::StoreSnapshot>,
    mapped_sources: BTreeSet<Node>,
    program: &'a Program,
    catalog: &'a Program,
    request: &'a Request,
    profile: DialectProfile,
    ctes: Vec<CTE>,
    origins: Vec<Origin>,
    next_alias: usize,
    uses: BTreeMap<Relation, usize>,
    arena: Arena,
    storage: BTreeMap<Relation, Vec<bool>>,
    inputs: BTreeMap<Relation, Node>,
    demands: BTreeMap<Relation, Demand>,
    visiting: BTreeSet<Relation>,
    reverse: BTreeMap<Relation, Clause>,
    edges: Vec<Query>,
    denial: bool,
    guards: BTreeMap<Relation, Vec<(Demand, Node)>>,
}

fn head_terms(program: &Program) -> impl Iterator<Item = &Term> {
    program
        .definitions
        .values()
        .flat_map(|def| &def.clauses)
        .flat_map(|clause| &clause.head.terms)
}

pub(crate) fn known_action(program: &Program, action: &str) -> bool {
    head_terms(program)
        .any(|term| matches!(term, Term::Literal(ty, value) if ty == "string" && value == action))
}

/// Determine whether any grant head matches the requested types and action.
/// A denial cannot create a grant when the positive relation is empty.
pub(crate) fn static_denial(program: &Program, actor: &str, action: &str, resource: &str) -> bool {
    let Some(def) = program.definitions.get(&("allow".into(), 3)) else {
        return true;
    };
    if def.declared || def.context || !def.mappings.is_empty() {
        return false;
    }
    let demand = vec![
        Some(Slot::typed(actor, Expr::Null)),
        Some(Slot::typed("string", Expr::Text(action.into()))),
        Some(Slot::typed(resource, Expr::Null)),
    ];
    !def.clauses
        .iter()
        .any(|clause| accepts(&clause.head, &demand))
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
        if request.mode == Mode::Proof {
            block.project(Expr::Null, "vertex");
            block.project(Expr::Text("[]".into()), "premises");
        }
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
    let arena = Arena::default();
    let body = arena.query(Query::Select(block));
    SqlPlan {
        nodes: arena.into_nodes(),
        mapped_sources: BTreeSet::new(),
        share_tables: false,
        ctes: vec![],
        body,
        recursive: false,
        params: vec![],
        origins: vec![],
        columns,
    }
}

fn propagated_demand(request: &Request, demand: Demand) -> Demand {
    let mut propagated = demand;
    for (i, arg) in request.args.iter().enumerate() {
        let ty = match arg {
            Argument::Free(ty) if !ty.is_empty() => {
                if ty == "bool" {
                    "boolean"
                } else {
                    ty
                }
            }
            Argument::Outer(ty)
                if !matches!(
                    (request.traversal.as_deref(), i),
                    (Some("actor"), 0) | (Some("resource"), 2)
                ) =>
            {
                ty
            }
            _ => continue,
        };
        propagated[i] = Some(Slot::typed(ty, Expr::Null));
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
            mapped_sources: BTreeSet::new(),
            program,
            catalog: program,
            request,
            profile,
            ctes: vec![],
            origins: vec![],
            next_alias: namespace,
            uses: BTreeMap::new(),
            arena: Arena::default(),
            storage: BTreeMap::new(),
            inputs: BTreeMap::new(),
            demands: BTreeMap::new(),
            visiting: BTreeSet::new(),
            reverse: BTreeMap::new(),
            edges: vec![],
            denial: false,
            guards: BTreeMap::new(),
        }
    }

    // Use the same type and literal propagation as the final plan. A helper
    // can forward the action through several calls before selecting a walk.
    fn topology(&self, demand: Demand) -> BTreeSet<(Relation, bool, usize)> {
        let mut probe = Self::new(self.program, self.request, self.profile, 0);
        // Demand slots can refer to typed input nodes from the outer planner.
        probe.arena = Arena::from_nodes(self.arena.nodes.borrow().clone());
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
                let uses = probe.uses.get(id).copied().unwrap_or_default();
                let hoisted = uses > 1
                    && (!def.clauses.is_empty()
                        || def.mappings.len() > 1
                        || def.context
                        || uses > 2);
                // A literal-constrained self call expands its compatible
                // producers inline. Sharing must preserve the call count.
                let specialized = def
                    .clauses
                    .iter()
                    .any(|c| c.joins.iter().any(|a| a.relation == *id));
                let alternatives = def
                    .clauses
                    .iter()
                    .filter(|c| accepts(&c.head, demand))
                    .count();
                // A direct scan can share its action discriminator. Expanding
                // a derived premise changes the number of SQL alternatives.
                let expanded =
                    self.program.database.is_some()
                        && alternatives > 1
                        && def.clauses.iter().flat_map(|c| &c.joins).any(|atom| {
                            !self.program.definitions[&atom.relation].clauses.is_empty()
                        });
                (recursive || hoisted || specialized || expanded).then(|| {
                    (
                        id.clone(),
                        recursive,
                        if specialized {
                            uses
                        } else if expanded {
                            alternatives
                        } else {
                            0
                        },
                    )
                })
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
        let candidates = head_terms(self.program)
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
    let mut plan = build_for_store(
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
    let mut plan = build_for_store(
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

fn build_for_store(
    program: &Program,
    request: &Request,
    profile: DialectProfile,
    namespace: usize,
    store: Option<&crate::compact::StoreSnapshot>,
) -> Result<SqlPlan, String> {
    let (mut plan, _) = lower(program, request, profile, namespace, store)?;
    let (_, origins) = crate::emit::template(&plan, profile);
    let map = origins
        .iter()
        .enumerate()
        .map(|(i, origin)| (origin, i + 1))
        .collect::<BTreeMap<_, _>>();
    let original = std::mem::take(&mut plan.origins);
    for expr in plan.expressions_mut() {
        if let Expr::Bind(slot) | Expr::TypedBind(slot, ..) = expr {
            if let Some(position) = map.get(&original[*slot - 1]) {
                *slot = *position;
            }
        }
    }
    plan.params = origins
        .iter()
        .map(|origin| {
            origin
                .resolve(request)
                .ok_or_else(|| format!("Missing input {origin:?}"))
        })
        .collect::<Result<Vec<_>, _>>()?;
    plan.origins = origins;
    Ok(plan)
}

/// Lower symbolic origins without resolving request values. The template
/// renderer numbers surviving binds as it writes the statement.
pub(crate) fn lower(
    program: &Program,
    request: &Request,
    profile: DialectProfile,
    namespace: usize,
    store: Option<&crate::compact::StoreSnapshot>,
) -> Result<(SqlPlan, Option<BTreeSet<String>>), String> {
    let variants = specialize::expand(program)?;
    let program = variants.as_ref().unwrap_or(program);
    let configured = invariant::prune_context(program);
    let program = configured.as_ref().unwrap_or(program);
    let optimized = invariant::optimize(program, request);
    let program = optimized.as_ref().unwrap_or(program);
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
    let deny = (auth
        && program
            .definitions
            .get(&deny)
            .is_some_and(|d| d.declared || !d.clauses.is_empty() || !d.mappings.is_empty()))
    .then_some(deny);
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
                    if head_terms(program).any(|term| {
                        matches!(term, Term::Literal(ty, v) if ty == value.type_name()
                            && literal(ty, v).is_ok_and(|slot| slot.value == literal_value))
                    }) {
                        slot = Some(Slot::typed(value.type_name(), literal_value));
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
    if auth && program.database.is_some() && request.correlated {
        for i in request.outer.keys() {
            propagated[*i] = demand[*i].clone();
        }
    }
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
        && (program.database.is_some() || deny.is_none() || !profile.array_scans)
        && program.definitions.get(&id).is_none_or(|d| {
            d.mappings.is_empty()
                && !d.declared
                && d.clauses.iter().all(|c| !accepts(&c.head, &propagated))
        })
    {
        return Ok((empty(request), group));
    }

    let specialized = deduction::slice(program, &id, deny.as_ref(), &propagated, request)?;
    if let Some(program) = &specialized {
        planner.program = program;
    }
    if profile.array_scans {
        planner.storage = storage::infer(planner.program);
    }
    planner.collect_demands(&id, propagated.clone());
    if let Some(deny) = &deny {
        planner.collect_demands(deny, propagated);
    }
    // A mapped denial can depend on a recursive relation even when the
    // requested action has no grant. Preserve that dependency in PostgreSQL.
    if id.0 == "allow"
        && (program.database.is_some() || !profile.array_scans || deny.is_none())
        && planner.no_producer(&id, &mut BTreeSet::new())
    {
        return Ok((empty(request), group));
    }
    if auth
        && program.database.is_some()
        && request.mode != Mode::Proof
        && let [
            Argument::Bound(actor),
            Argument::Bound(GroundTerm::Constant(Value::String(action))),
            resource,
        ] = request.args.as_slice()
        && !request.shared_action
        && static_denial(
            planner.program,
            actor.type_name(),
            action,
            match resource {
                Argument::Bound(value) => value.type_name(),
                Argument::Free(ty) | Argument::Outer(ty) => ty,
            },
        )
    {
        return Ok((empty(request), group));
    }
    let deny = deny.filter(|id| {
        program.database.is_none()
            || request.mode == Mode::Proof
            || !planner.no_producer(id, &mut BTreeSet::new())
    });
    let (mut body, columns) = planner.root(&id, deny.as_ref(), &demand)?;
    if request.mode == Mode::Proof {
        body = planner.proof_rows(body);
    }
    let recursive = planner
        .ctes
        .iter()
        .any(|c| c.name.starts_with("verdict_walk_"));
    let body = planner.arena.query(body);
    let nodes = planner.arena.into_nodes();
    Ok((
        SqlPlan {
            nodes,
            mapped_sources: planner.mapped_sources,
            share_tables: program.database.is_some() && request.mode != Mode::Proof,
            ctes: planner.ctes,
            body,
            recursive,
            params: Vec::new(),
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
        for expr in self.expressions_mut() {
            if let Expr::Tag(ty) = expr {
                collect(ty);
            }
        }
        let codec = crate::compact::EvaluationCodec::from_snapshot(
            snapshot,
            &names.into_iter().collect::<Vec<_>>(),
        )?;
        let mut result = Ok(());
        for expr in self.expressions_mut() {
            if let Expr::Tag(ty) = expr {
                if !concrete(ty) {
                    *expr = Expr::Null;
                    continue;
                }
                match codec.type_code(ty) {
                    Ok(code) => *expr = Expr::Integer(code),
                    Err(error) => result = Err(error),
                }
            }
        }
        result?;
        Ok(codec)
    }

    fn expressions_mut(&mut self) -> impl Iterator<Item = &mut Expr> {
        self.nodes.iter_mut().filter_map(|tree| match tree {
            Tree::Expr(expr) => Some(expr),
            _ => None,
        })
    }

    /// Shift parameter indexes when embedding this plan in a larger statement.
    pub fn offset_binds(&mut self, offset: usize) {
        for expr in self.expressions_mut() {
            if let Expr::Bind(slot) | Expr::TypedBind(slot, ..) = expr {
                *slot += offset;
            }
        }
    }
}

/// Lower each violation arm independently, without installing dependencies.
pub(crate) fn audit_invariant(
    program: &Program,
    request: &Request,
    profile: DialectProfile,
    id: &str,
    template_only: bool,
) -> Result<SqlPlan, String> {
    let variants = specialize::expand(program)?;
    let program = variants.as_ref().unwrap_or(program);
    let mut planner = Planner::new(program, request, profile, 0);
    if profile.array_scans {
        planner.storage = storage::infer(program);
    }
    let mut arms = Vec::new();
    let mut contextual = false;
    let mut found = false;
    for invariant in program
        .invariants
        .iter()
        .filter(|d| !id.is_empty() && d.source.id == id)
    {
        found = true;
        let rule = &invariant.violation;
        for (atom, _) in rule.inputs() {
            let def = &program.definitions[&atom.relation];
            if def.context {
                contextual = true;
                if template_only
                    && program
                        .context_modes
                        .get(&(predicate_name(&atom.relation).into(), atom.relation.1))
                        != Some(&crate::ContextMode::Present)
                {
                    return Err("Context audit template requires present context".into());
                }
                if !template_only
                    && !request.context.iter().any(|(name, row)| {
                        name == predicate_name(&atom.relation)
                            && row.len() == atom.relation.1
                            && def.accepts_context(row)
                    })
                {
                    return Err(
                        "Context-dependent invariant requires context facts for audit".into(),
                    );
                }
            }
            planner.collect_demands(&atom.relation, vec![None; atom.relation.1]);
        }
        for (mut block, _, _) in planner.lower(rule, &vec![])? {
            if !block.tests.contains(&Expr::False) {
                block.project(Expr::Integer(1), "v0");
                arms.push(Query::Select(block));
            }
        }
    }
    if !found {
        return Err(format!("Unknown data invariant {id}"));
    }
    if !contextual && (!request.context.is_empty() || !program.context_modes.is_empty()) {
        return Err("Table-only invariant audit requires empty context".into());
    }
    if arms.len() > profile.max_compound_terms {
        return Err("Too many audit branches".into());
    }
    let mut block = SelectBlock::default();
    if arms.is_empty() {
        block.test(Expr::False);
        block.project(Expr::Integer(1), "v0");
    } else if arms.len() == 1 {
        let Query::Select(single) = arms.pop().unwrap() else {
            unreachable!()
        };
        block = single;
    } else {
        let query = compound(arms, true, &planner.arena);
        block.join(
            Source::Derived(planner.arena.query(query)),
            "violations".into(),
        );
        block.project(Expr::col("violations", "v0"), "v0");
    }
    block.limit = Some(1);
    let body = planner.arena.query(Query::Select(block));
    Ok(SqlPlan {
        nodes: planner.arena.into_nodes(),
        mapped_sources: planner.mapped_sources,
        share_tables: false,
        ctes: planner.ctes,
        body,
        recursive: false,
        params: vec![],
        origins: planner.origins,
        columns: vec![],
    })
}
