#[cfg(feature = "rusqlite")]
use crate::{BindingRow, FromVerdictRow};
use crate::{
    Fact, GroundTerm, Query, Term, Value,
    clause::Program,
    plan::{self, Argument, Mode, Request},
    sqlite::{self, Statement},
};
use std::{
    collections::BTreeMap,
    sync::{Arc, Mutex},
};

#[derive(Clone, Default)]
pub struct Inputs {
    pub globals: BTreeMap<String, GroundTerm>,
    pub context: Vec<Fact>,
}
impl Inputs {
    pub fn request(&self, name: &str, args: Vec<Argument>, mode: Mode) -> Request {
        Request {
            predicate: name.into(),
            args,
            mode,
            globals: self.globals.clone(),
            context: self
                .context
                .iter()
                .map(|f| (f.name.clone(), f.terms.clone()))
                .collect(),
            equalities: vec![],
            candidates: vec![],
            outer: BTreeMap::new(),
            traversal: None,
            correlated: false,
            shared_action: false,
        }
    }
}

#[derive(Clone, PartialEq, Eq, PartialOrd, Ord)]
enum Scope {
    Full,
    Positive,
    Actions(Vec<String>),
}

#[derive(Clone, PartialEq, Eq, PartialOrd, Ord)]
struct Shape {
    scope: Scope,
    predicate: String,
    args: Vec<(u8, String)>,
    action: Option<String>,
    literals: Vec<Option<String>>,
    globals: BTreeMap<String, String>,
    context: Vec<(String, Vec<String>)>,
    context_modes: BTreeMap<crate::clause::Relation, ContextMode>,
    context_buckets: Vec<u8>,
    candidates: Vec<String>,
    equalities: Vec<(usize, usize)>,
    mode: u8,
    outer: BTreeMap<usize, (String, String)>,
    traversal: Option<String>,
    correlated: bool,
    shared_action: bool,
}

impl Shape {
    fn new(program: &Program, request: &Request, scope: Scope) -> Self {
        let action = match request.args.get(1) {
            Some(Argument::Bound(GroundTerm::Constant(Value::String(a))))
                if request.predicate == "authorize" && plan::known_action(program, a) =>
            {
                Some(a.clone())
            }
            _ => None,
        };
        let types = |terms: &[GroundTerm]| terms.iter().map(|t| t.type_name().to_owned()).collect();
        Self {
            scope,
            predicate: request.predicate.clone(),
            args: request
                .args
                .iter()
                .map(|a| match a {
                    Argument::Bound(v) => (0, v.type_name().into()),
                    Argument::Free(ty) => (1, ty.clone()),
                    Argument::Outer(ty) => (2, ty.clone()),
                })
                .collect(),
            action,
            literals: if program.database.is_some()
                && request.predicate != "authorize"
                && request.mode != Mode::Proof
            {
                request
                    .args
                    .iter()
                    .map(|arg| match arg {
                        Argument::Bound(GroundTerm::Constant(Value::String(text)))
                            if !text.is_empty() =>
                        {
                            Some(if plan::known_action(program, text) {
                                text.clone()
                            } else {
                                String::new()
                            })
                        }
                        _ => None,
                    })
                    .collect()
            } else {
                vec![]
            },
            globals: request
                .globals
                .iter()
                .map(|(k, v)| (k.clone(), v.type_name().into()))
                .collect(),
            context_modes: program.context_modes.clone(),
            context_buckets: program
                .invariants
                .iter()
                .flat_map(|d| d.violation.inputs())
                .filter_map(|(atom, _)| {
                    let def = &program.definitions[&atom.relation];
                    if !def.context_types.contains(&atom.types)
                        || program.context_modes.contains_key(&atom.relation)
                    {
                        return None;
                    }
                    Some(
                        request
                            .context
                            .iter()
                            .filter(|(name, terms)| {
                                name == &atom.relation.0
                                    && terms
                                        .iter()
                                        .map(GroundTerm::type_name)
                                        .eq(atom.types.iter().map(String::as_str))
                            })
                            .take(2)
                            .count() as u8,
                    )
                })
                .collect(),
            context: request
                .context
                .iter()
                .filter(|(name, terms)| {
                    let key = (name.clone(), terms.len());
                    // Mapped arrays bind by signature. Positional context
                    // sources still need the exact row order in the key.
                    !(program.database.is_some()
                        && request.mode != Mode::Proof
                        && program.context_modes.contains_key(&key))
                })
                .map(|(name, terms)| (name.clone(), types(terms)))
                .collect(),
            candidates: types(&request.candidates),
            equalities: request.equalities.clone(),
            mode: request.mode as u8,
            outer: request.outer.clone(),
            traversal: request.traversal.clone(),
            correlated: request.correlated,
            shared_action: request.shared_action,
        }
    }
}
/// SQL and parameter origins before request values are bound.
pub struct Template {
    pub sql: String,
    pub columns: Vec<String>,
    pub origins: Vec<plan::Origin>,
}
#[derive(Clone)]
pub struct GeneralClient {
    pub(crate) program: Arc<Program>,
    shared: bool,
    cache: Arc<Mutex<BTreeMap<Shape, Arc<Template>>>>,
}
/// A context relation can be supplied dynamically, required, or known empty.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum ContextMode {
    Dynamic,
    Present,
    Absent,
}

impl GeneralClient {
    /// Configure a predicate name or a name/arity pair. Required signatures
    /// must each have a matching row when the statement is bound.
    pub fn with_context_modes(
        mut self,
        modes: impl IntoIterator<Item = (impl AsRef<str>, ContextMode)>,
    ) -> Result<Self, String> {
        let mut effective = BTreeMap::new();
        for (key, mode) in modes {
            let name = key.as_ref();
            let mut found = false;
            for (id, def) in &self.program.definitions {
                if def.context && (name == id.0 || name == format!("{}/{}", id.0, id.1)) {
                    found = true;
                    if effective
                        .insert(id.clone(), mode)
                        .is_some_and(|old| old != mode)
                    {
                        return Err(format!("Conflicting context modes for {name}"));
                    }
                }
            }
            if !found {
                return Err(format!("Unknown context predicate {name}"));
            }
        }
        effective.retain(|_, mode| *mode != ContextMode::Dynamic);
        Arc::make_mut(&mut self.program).context_modes = effective;
        Ok(self)
    }

    /// Compile a violation query against the original mappings. A returned
    /// row means the named invariant is violated.
    pub fn audit_invariant(&self, id: &str, inputs: &Inputs) -> Result<Statement, String> {
        let request = inputs.request("", vec![], Mode::Check);
        self.validate_inputs(&request, false)?;
        let plan = plan::audit_invariant(&self.program, &request, self.profile(), id, false)?;
        let (sql, origins) = crate::emit::template(&plan, self.profile());
        let params = origins
            .iter()
            .map(|origin| {
                origin
                    .resolve(&request)
                    .ok_or("Missing audit input".to_string())
            })
            .collect::<Result<Vec<_>, _>>()?;
        Ok(Statement {
            sql,
            params,
            columns: vec![],
        })
    }

    /// Compile an audit before required context rows arrive. Every context
    /// signature used by the invariant must be configured as present.
    pub fn audit_invariant_template(&self, id: &str) -> Result<Template, String> {
        let request = Inputs::default().request("", vec![], Mode::Check);
        let plan = plan::audit_invariant(&self.program, &request, self.profile(), id, true)?;
        let (sql, origins) = crate::emit::template(&plan, self.profile());
        Ok(Template {
            sql,
            origins,
            columns: vec![],
        })
    }

    pub fn new(source: &str) -> Result<Self, String> {
        Self::compile(source, "sqlite")
    }

    fn compile(source: &str, dialect: &str) -> Result<Self, String> {
        let program = crate::language::compile_sdk(source, dialect)?;
        Ok(Self {
            program: Arc::new(program),
            shared: false,
            cache: Default::default(),
        })
    }

    pub fn postgres(source: &str) -> Result<Self, String> {
        let mut client = Self::compile(source, "postgres")?;
        if client.program.database.as_deref() == Some("sqlite") {
            return Err("Expected a PostgreSQL policy".into());
        }
        Arc::make_mut(&mut client.program).database = Some("postgres".into());
        Ok(client)
    }
    fn profile(&self) -> plan::DialectProfile {
        if self.program.database.as_deref() == Some("postgres") {
            plan::DialectProfile::POSTGRES
        } else {
            plan::DialectProfile::SQLITE
        }
    }
    fn emit(&self, plan: &plan::SqlPlan) -> String {
        if self.profile().array_scans {
            crate::postgres::emit(plan)
        } else {
            sqlite::emit(plan)
        }
    }
    /// Substitute a verified host row for a direct mapped primary-key scan.
    pub fn elide_root(
        &self,
        plan: &mut plan::SqlPlan,
        table: &str,
        column: Column<'_>,
    ) -> Result<(), String> {
        crate::root::elide(&self.program, plan, table, column)
    }
    pub fn program(&self) -> &Program {
        &self.program
    }
    pub fn uses_uuid(&self, ty: &str) -> bool {
        let mut found = false;
        for (m, t) in self
            .program
            .definitions
            .values()
            .flat_map(|d| &d.mappings)
            .flat_map(|m| m.types.iter().zip(&m.columns))
        {
            if m == ty && !t.0.is_empty() {
                if t.1 != "uuid" {
                    return false;
                }
                found = true;
            }
        }
        found && self.profile().array_scans
    }
    /// Cache only the shape and symbolic input locations. Rebind all data on each call.
    pub fn prepare(&self, request: &Request) -> Result<Statement, String> {
        self.prepare_scope(request, Scope::Full)
    }

    /// Warm a template with configured context modes before facts arrive.
    /// Binding a runtime request still validates each required signature.
    pub fn prepare_template(&self, request: &Request) -> Result<Arc<Template>, String> {
        self.template(request, Scope::Full, true)
    }

    fn prepare_scope(&self, request: &Request, scope: Scope) -> Result<Statement, String> {
        let template = self.template(request, scope, false)?;
        let params = template
            .origins
            .iter()
            .map(|origin| origin.resolve(request).ok_or("Missing input".to_string()))
            .collect::<Result<Vec<_>, _>>()?;
        Ok(Statement {
            sql: template.sql.clone(),
            params,
            columns: template.columns.clone(),
        })
    }

    fn template(
        &self,
        request: &Request,
        scope: Scope,
        template_only: bool,
    ) -> Result<Arc<Template>, String> {
        self.validate_inputs(request, template_only)?;
        let mut shared_request;
        let request = if self.shared && !request.shared_action && request.predicate == "authorize" {
            shared_request = request.clone();
            shared_request.shared_action = true;
            &shared_request
        } else {
            request
        };
        let key = Shape::new(&self.program, request, scope);
        let cached = self
            .cache
            .lock()
            .map_err(|_| "Cache lock failed")?
            .get(&key)
            .cloned();
        let template = match cached {
            Some(template) => template,
            None => {
                let filtered;
                let program = match &key.scope {
                    Scope::Full => self.program.as_ref(),
                    scope => {
                        filtered = self.specialize(scope);
                        &filtered
                    }
                };
                let (plan, group) = plan::lower(program, request, self.profile(), 0, None)?;
                let (sql, origins) = crate::emit::template(&plan, self.profile());
                let template = Arc::new(Template {
                    sql,
                    columns: plan.columns,
                    origins,
                });
                let mut cache = self.cache.lock().map_err(|_| "Cache lock failed")?;
                if cache.len() >= 256 {
                    cache.clear();
                }
                // Index the same template by its policy-owned actions so a
                // cache hit never needs to traverse the dependency graph.
                if let Some(actions) = group {
                    for action in actions {
                        if cache.len() >= 256 {
                            break;
                        }
                        let mut alias = key.clone();
                        alias.action = Some(action);
                        cache.insert(alias, template.clone());
                    }
                }
                cache.insert(key, template.clone());
                template
            }
        };
        Ok(template)
    }

    // Derive policy variants only on cache misses. Never retain request payloads.
    fn specialize(&self, scope: &Scope) -> Program {
        let mut program = (*self.program).clone();
        match scope {
            Scope::Positive => {
                for def in program.definitions.values_mut() {
                    def.clauses
                        .retain(|c| c.tests.is_empty() && c.literal_filters.is_empty());
                }
            }
            Scope::Actions(actions) => {
                for name in ["allow", "deny"] {
                    if let Some(def) = program.definitions.get_mut(&(name.into(), 3)) {
                        def.clauses.retain(|clause| match &clause.head.terms[1] {
                            crate::clause::Term::Literal(ty, value) if ty == "string" => {
                                actions.contains(value)
                            }
                            _ => true,
                        });
                    }
                }
            }
            Scope::Full => (),
        }
        program
    }

    fn validate_inputs(&self, request: &Request, template_only: bool) -> Result<(), String> {
        for (id, mode) in &self.program.context_modes {
            let def = &self.program.definitions[id];
            let rows = request
                .context
                .iter()
                .filter(|(name, row)| name == &id.0 && row.len() == id.1)
                .collect::<Vec<_>>();
            if *mode == ContextMode::Absent && !rows.is_empty() {
                return Err(format!("Unexpected facts for absent context {}", id.0));
            }
            if (!template_only || !request.context.is_empty())
                && *mode == ContextMode::Present
                && (rows.is_empty()
                    || def.context_types.iter().any(|types| {
                        !rows.iter().any(|(_, row)| {
                            row.iter()
                                .map(GroundTerm::type_name)
                                .eq(types.iter().map(String::as_str))
                        })
                    }))
            {
                return Err(format!("Missing required context {}", id.0));
            }
        }
        for (k, ty) in &self.program.globals {
            if request.globals.get(k).is_some_and(|v| v.type_name() != ty) {
                return Err(format!("Invalid global type for {k}"));
            }
        }
        for (name, terms) in &request.context {
            let def = self
                .program
                .definitions
                .get(&(name.clone(), terms.len()))
                .ok_or_else(|| format!("Unknown context predicate {name}"))?;
            if !def.context && self.program.database.is_some() {
                return Err(format!("Context not allowed for {name}"));
            }
            if !def.accepts_context(terms)
                || def
                    .types
                    .iter()
                    .zip(terms)
                    .any(|(ty, v)| !ty.is_empty() && ty != v.type_name())
            {
                return Err(format!("Invalid context type for {name}"));
            }
        }
        Ok(())
    }

    pub fn query(&self, query: &Query, inputs: &Inputs) -> Result<Statement, String> {
        let predicate = query.predicate();
        let args = predicate
            .terms
            .iter()
            .map(|term| match term {
                Term::Ground(term) => Argument::Bound(term.clone()),
                Term::Variable { qualifier, .. } => {
                    Argument::Free(qualifier.clone().unwrap_or_default())
                }
            })
            .collect();
        let mut request = inputs.request(&predicate.name, args, Mode::Bindings);
        let mut seen = BTreeMap::new();
        for (i, term) in predicate.terms.iter().enumerate() {
            if let Term::Variable { name, .. } = term {
                if let Some(previous) = seen.insert(name, i) {
                    request.equalities.push((previous, i));
                }
            }
        }
        self.prepare(&request)
    }

    #[cfg(feature = "rusqlite")]
    /// Decode owned results. Borrowed IDs can be decoded from caller-owned binding rows.
    pub fn query_as<T: for<'row> FromVerdictRow<'row>>(
        &self,
        db: &rusqlite::Connection,
        query: &Query,
        inputs: &Inputs,
    ) -> Result<Vec<T>, String> {
        let stmt = self.query(query, inputs)?;
        stmt.execute(db)?
            .into_iter()
            .map(|raw| {
                let mut values = stmt.decode(&raw)?.into_iter();
                let mut row = BindingRow::new();
                for term in &query.predicate().terms {
                    if let Term::Variable { name, .. } = term {
                        if !row.contains_key(name) {
                            row.insert(name.clone(), values.next().ok_or("Missing binding")?);
                        }
                    }
                }
                T::from_verdict_row(&row, query.projection()).map_err(|e| e.to_string())
            })
            .collect()
    }

    /// Prepare a query that returns one valid witness, if one exists.
    pub fn prove(&self, goal: &Fact, inputs: &Inputs) -> Result<Statement, String> {
        self.prepare(&inputs.request(
            &goal.name,
            goal.terms.iter().cloned().map(Argument::Bound).collect(),
            Mode::Proof,
        ))
    }

    /// A positive certificate contains only facts and atom-only derivations.
    /// The full proof remains available for rules with comparisons or negation.
    pub fn positive_proof(&self, goal: &Fact, inputs: &Inputs) -> Result<Statement, String> {
        let request = inputs.request(
            &goal.name,
            goal.terms.iter().cloned().map(Argument::Bound).collect(),
            Mode::Proof,
        );
        self.prepare_scope(&request, Scope::Positive)
    }

    #[cfg(feature = "rusqlite")]
    pub fn verify_tables(&self, db: &rusqlite::Connection) -> Result<(), String> {
        self.check_tables(|table| {
            let mut stmt = db
                .prepare(&format!("PRAGMA table_info({})", sqlite::quote(table)))
                .map_err(|e| e.to_string())?;
            stmt.query_map([], |row| {
                Ok((row.get::<_, String>(1)?, row.get::<_, String>(2)?))
            })
            .map_err(|e| e.to_string())?
            .collect::<Result<BTreeMap<_, _>, _>>()
            .map_err(|e| e.to_string())
        })
    }

    #[cfg(feature = "sqlx-sqlite")]
    pub async fn verify_tables_async(&self, db: &mut sqlx::SqliteConnection) -> Result<(), String> {
        let mut tables = BTreeMap::new();
        for mapping in self.program.definitions.values().flat_map(|d| &d.mappings) {
            if tables.contains_key(&mapping.table) {
                continue;
            }
            let columns = sqlx::query_as::<_, (String, String)>(
                "SELECT name, type FROM pragma_table_info(?1)",
            )
            .bind(&mapping.table)
            .fetch_all(&mut *db)
            .await
            .map_err(|e| e.to_string())?;
            tables.insert(mapping.table.clone(), columns.into_iter().collect());
        }
        self.check_tables(|name| tables.remove(name).ok_or_else(|| "Missing table".into()))
    }

    #[cfg(any(feature = "rusqlite", feature = "sqlx-sqlite"))]
    fn check_tables(
        &self,
        mut read: impl FnMut(&str) -> Result<BTreeMap<String, String>, String>,
    ) -> Result<(), String> {
        let mut tables = BTreeMap::new();
        for def in self.program.definitions.values() {
            for mapping in &def.mappings {
                if !tables.contains_key(&mapping.table) {
                    tables.insert(mapping.table.clone(), read(&mapping.table)?);
                }
                let columns = &tables[&mapping.table];
                for (name, storage) in &mapping.columns {
                    if name.is_empty() {
                        continue;
                    }
                    let actual = columns
                        .get(name)
                        .ok_or_else(|| format!("Missing column {}.{name}", mapping.table))?;
                    let valid = match storage.as_str() {
                        "text" => actual.eq_ignore_ascii_case("text"),
                        "boolean" | "bool" | "integer" | "int" => matches!(
                            actual.to_ascii_lowercase().as_str(),
                            "boolean" | "bool" | "integer" | "int"
                        ),
                        _ => false,
                    };
                    if !valid {
                        return Err(format!(
                            "Unexpected type {actual} for {}.{name}",
                            mapping.table
                        ));
                    }
                }
            }
        }
        Ok(())
    }
}
#[derive(Clone)]
pub struct AuthorizationClient(GeneralClient);
impl AuthorizationClient {
    pub fn new(source: &str) -> Result<Self, String> {
        Ok(Self(GeneralClient::new(source)?))
    }
    pub fn postgres(source: &str) -> Result<Self, String> {
        Ok(Self(GeneralClient::postgres(source)?))
    }
    pub fn shared(mut self) -> Self {
        self.0.shared = true;
        self.0.cache = Default::default();
        self
    }
    pub fn general(&self) -> &GeneralClient {
        &self.0
    }
    pub fn sql(&self) -> Sql<'_> {
        Sql(self)
    }
    pub fn authorize(
        &self,
        actor: GroundTerm,
        action: &str,
        resource: GroundTerm,
        inputs: &Inputs,
    ) -> Result<Statement, String> {
        self.0.prepare(&inputs.request(
            "authorize",
            vec![
                Argument::Bound(actor),
                action_arg(action),
                Argument::Bound(resource),
            ],
            Mode::Check,
        ))
    }
    pub fn enumerate(
        &self,
        actor: GroundTerm,
        action: &str,
        ty: &str,
        inputs: &Inputs,
    ) -> Result<Statement, String> {
        self.sql().authorized_ids(actor, action, ty, inputs)
    }
    pub fn filter(
        &self,
        actor: GroundTerm,
        action: &str,
        ty: &str,
        candidates: Vec<GroundTerm>,
        inputs: &Inputs,
    ) -> Result<Statement, String> {
        let mut request = inputs.request(
            "authorize",
            vec![
                Argument::Bound(actor),
                action_arg(action),
                Argument::Free(ty.into()),
            ],
            Mode::Bindings,
        );
        if candidates.is_empty() {
            self.0.validate_inputs(&request, false)?;
            return Ok(Statement {
                sql: "SELECT NULL WHERE FALSE".into(),
                params: vec![],
                columns: vec![ty.into()],
            });
        }
        if candidates.iter().any(|c| c.type_name() != ty) {
            return Err("Candidate type mismatch".into());
        }
        request.candidates = candidates;
        self.0.prepare(&request)
    }
}
fn action_arg(action: &str) -> Argument {
    Argument::Bound(GroundTerm::Constant(Value::String(action.into())))
}

pub struct Sql<'a>(&'a AuthorizationClient);
#[derive(Clone, Copy)]
pub struct Column<'a> {
    pub alias: &'a str,
    pub name: &'a str,
    pub ty: &'a str,
}
impl Sql<'_> {
    fn collation(&self) -> &str {
        if self.0.0.profile().array_scans {
            r#" COLLATE "C""#
        } else {
            " COLLATE BINARY"
        }
    }
    pub fn authorized_ids(
        &self,
        actor: GroundTerm,
        action: &str,
        ty: &str,
        inputs: &Inputs,
    ) -> Result<Statement, String> {
        self.0.0.prepare(&inputs.request(
            "authorize",
            vec![
                Argument::Bound(actor),
                action_arg(action),
                Argument::Free(ty.into()),
            ],
            Mode::Bindings,
        ))
    }
    pub fn is_authorized(
        &self,
        actor: GroundTerm,
        action: &str,
        resource: Column<'_>,
        inputs: &Inputs,
        correlated: bool,
    ) -> Result<Statement, String> {
        if !correlated {
            let mut stmt = self.authorized_ids(actor, action, resource.ty, inputs)?;
            let collation = if self.0.0.uses_uuid(resource.ty) && !stmt.params.is_empty() {
                "::uuid"
            } else if matches!(resource.ty, "int" | "boolean") {
                ""
            } else {
                self.collation()
            };
            stmt.sql = format!(
                "{}.{}{collation} IN ({})",
                sqlite::quote(resource.alias),
                sqlite::quote(resource.name),
                stmt.sql
            );
            return Ok(stmt);
        }
        let mut request = inputs.request(
            "authorize",
            vec![
                Argument::Bound(actor),
                action_arg(action),
                Argument::Outer(resource.ty.into()),
            ],
            Mode::Check,
        );
        request
            .outer
            .insert(2, (resource.alias.into(), resource.name.into()));
        request.correlated = true;
        self.fragment(&request)
    }
    pub fn with_table(
        &self,
        actor: GroundTerm,
        action: &str,
        resource: Column<'_>,
        table: &str,
        inputs: &Inputs,
    ) -> Result<Statement, String> {
        let mut request = inputs.request(
            "authorize",
            vec![
                Argument::Bound(actor),
                action_arg(action),
                Argument::Outer(resource.ty.into()),
            ],
            Mode::Check,
        );
        request
            .outer
            .insert(2, (resource.alias.into(), resource.name.into()));
        request.correlated = true;
        request.shared_action = self.0.0.shared;
        self.0.0.validate_inputs(&request, false)?;
        let mut plan = plan::build(&self.0.0.program, &request, self.0.0.profile())?;
        crate::root::elide(&self.0.0.program, &mut plan, table, resource)?;
        Ok(Statement {
            sql: format!("({})", self.0.0.emit(&plan)),
            params: plan.params,
            columns: plan.columns,
        })
    }
    /// Reuse a single authorization relation when several actions are projected
    /// against the same host pair. The host supplies the action slots separately.
    pub fn paired_actions(
        &self,
        actor: Column<'_>,
        resource: Column<'_>,
        inputs: &Inputs,
        actions: &[&str],
    ) -> Result<Statement, String> {
        let request = inputs.request(
            "authorize",
            vec![
                Argument::Free(actor.ty.into()),
                Argument::Free("string".into()),
                Argument::Free(resource.ty.into()),
            ],
            Mode::Bindings,
        );
        let mut known = actions
            .iter()
            .filter(|a| plan::known_action(&self.0.0.program, a))
            .map(|s| (*s).to_owned())
            .collect::<Vec<_>>();
        known.sort();
        known.dedup();
        self.0.0.prepare_scope(&request, Scope::Actions(known))
    }

    /// Test a host pair against an uncorrelated set of allowed actor/resource rows.
    pub fn paired_membership(
        &self,
        actor: Column<'_>,
        action: &str,
        resource: Column<'_>,
        inputs: &Inputs,
        offset: usize,
    ) -> Result<Statement, String> {
        let mut request = inputs.request(
            "authorize",
            vec![
                Argument::Free(actor.ty.into()),
                action_arg(action),
                Argument::Free(resource.ty.into()),
            ],
            Mode::Bindings,
        );
        request.shared_action = self.0.0.shared;
        let mut stmt = self.offset_statement(&request, offset)?;
        let operand = |c: Column<'_>| {
            format!(
                "{}.{}{}",
                sqlite::quote(c.alias),
                sqlite::quote(c.name),
                if matches!(c.ty, "int" | "boolean") {
                    ""
                } else {
                    self.collation()
                }
            )
        };
        stmt.sql = format!(
            "({}, {}) IN ({})",
            operand(actor),
            operand(resource),
            stmt.sql
        );
        Ok(stmt)
    }

    pub fn paired(
        &self,
        actor: Column<'_>,
        action: &str,
        resource: Column<'_>,
        inputs: &Inputs,
        traversal: Option<String>,
    ) -> Result<Statement, String> {
        self.paired_at(actor, action, resource, inputs, traversal, 0)
    }
    /// Compose a second fragment after the given number of occupied SQLite bind slots.
    pub fn paired_at(
        &self,
        actor: Column<'_>,
        action: &str,
        resource: Column<'_>,
        inputs: &Inputs,
        traversal: Option<String>,
        offset: usize,
    ) -> Result<Statement, String> {
        let mut request = inputs.request(
            "authorize",
            vec![
                Argument::Outer(actor.ty.into()),
                action_arg(action),
                Argument::Outer(resource.ty.into()),
            ],
            Mode::Check,
        );
        request
            .outer
            .insert(0, (actor.alias.into(), actor.name.into()));
        request
            .outer
            .insert(2, (resource.alias.into(), resource.name.into()));
        request.correlated = true;
        request.traversal = traversal;
        request.shared_action = self.0.0.shared;
        let mut stmt = self.offset_statement(&request, offset)?;
        stmt.sql = format!("({})", stmt.sql);
        Ok(stmt)
    }
    fn offset_statement(&self, request: &Request, offset: usize) -> Result<Statement, String> {
        if offset == 0 {
            return self.0.0.prepare(request);
        }
        self.0.0.validate_inputs(request, false)?;
        if offset > 32766 {
            return Err("Too many SQLite parameters".into());
        }
        let mut plan = plan::build_scoped(
            &self.0.0.program,
            request,
            self.0.0.profile(),
            offset * 65536,
        )?;
        if plan.params.len() + offset > 32766 {
            return Err("Too many SQLite parameters".into());
        }
        plan.offset_binds(offset);
        Ok(Statement {
            sql: self.0.0.emit(&plan),
            params: plan.params,
            columns: plan.columns,
        })
    }
    fn fragment(&self, request: &Request) -> Result<Statement, String> {
        let mut stmt = self.0.0.prepare(request)?;
        stmt.sql = format!("({})", stmt.sql);
        Ok(stmt)
    }
}
