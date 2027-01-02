//! Build-time Rust client generation and PostgreSQL inline SQL expansion for Verdict.
//!
//! Run `useverdict-build` from `build.rs` to compile a PostgreSQL `.vd` program into `$OUT_DIR/verdict.rs` (included via `useverdict::include_verdict!()`, which requires `useverdict` features `aot` and `macros`, or plain `include!` with `aot` alone) and optionally expand `verdict.is_authorized(...)` / `verdict.authorized_ids(...)` calls in host PostgreSQL `.sql` templates into `.gen.sql` files.
//!
//! # Configuration (`verdict.gen.yaml` or `configure`)
//!
//! ```rust,ignore
//! // build.rs
//! fn main() {
//!     useverdict_build::from_config("verdict.gen.yaml")
//!         .expect("read verdict.gen.yaml")
//!         .generate()
//!         .expect("generate Verdict client and SQL");
//! }
//! ```
//!
//! `verdict.gen.yaml` schema (`version: 1`):
//!
//! ```yaml
//! version: 1
//! policy: policy.vd
//! mode: specialized # or: shared (alias: sql_variants)
//! actions:
//!   - read
//!   - write
//! queries:
//!   - name: OwnedDocs
//!     query: owner(doc: Doc, user: User)
//!     inputs: [user]
//!     mode: query # or: check
//! sql:
//!   lint:
//!     recursive-in-subquery: warn
//!   inline:
//!     - src: queries/list_docs.sql
//!       out: queries/list_docs.gen.sql
//! ```
//!
//! Alternatively, use [`configure`] with [`Builder::mode`], [`Builder::actions`], and [`Builder::queries`] directly in `build.rs`, or call [`generate`] / [`generate_with_queries`] programmatically. [`Builder::generate`] emits `cargo:rerun-if-changed` for the config, program, and inline `.sql` inputs, writes `$OUT_DIR/verdict.rs` and `.gen.sql` outputs only when contents change, and returns structured [`Error`] values.
//!
//! # Generated Rust API
//!
//! Including `$OUT_DIR/verdict.rs` re-exports `useverdict::aot::{Column, Error}` and defines:
//!
//! - **Entity newtypes:** `pub struct <Entity>(pub String);` for each referenced entity type.
//! - **Scoped bindings:** When `$globals` or `@context` relations are declared, `pub struct Globals`, `pub struct Context`, and `pub struct Bindings`, plus `Verdict::bind(self, bindings: Bindings) -> Self` and `FakeVerdict::bind(self, bindings: Bindings) -> Self`.
//! - **`pub struct Verdict`:**
//!   - `authorize_<actor>_<action>_<resource>(&self, actor, resource) -> useverdict::aot::Request<bool>`
//!   - `enforce_<actor>_<action>_<resource>(&self, actor, resource) -> useverdict::aot::Request<()>`
//!   - `enumerate_<actor>_<action>_<resource>(&self, actor) -> useverdict::aot::Request<Vec<<Resource>>>`
//!   - `filter_<actor>_<action>_<resource>(&self, actor, candidates: &[<Resource>]) -> useverdict::aot::Request<Vec<<Resource>>>`
//!   - Configured named query methods (`snake_case` from [`QueryConfig::name`]) returning `useverdict::aot::Request<bool>`, `Request<Vec<T>>`, or `Request<Vec<<Name>Row>>`
//!   - `verify_tables(&self, db: &mut impl useverdict::postgres::PgExecutor) -> Result<(), Error>`
//!   - `sql(&self) -> Sql<'_>` providing `authorized_ids_<name>`, `is_authorized_<name>`, `paired_membership_<name>`, `paired_<name>`, and `with_table_<name>` fragment builders returning `Result<useverdict::postgres::Statement, Error>`
//! - **`pub struct FakeVerdict`:**
//!   - `bind(self, bindings: Bindings) -> Self` (when bindings are declared), isolating stubbed decisions by `(operation, bindings, actor, resource)`
//!   - `set_<name>(&mut self, actor, resource, allowed: bool)` and async `authorize_<name>`, `enforce_<name>`, `enumerate_<name>`, `filter_<name>` (defaulting to `false` / `Error::Denied`)
//!   - `on_<query>(&mut self, handler)` and async `<query>(&self, ...)` for configured queries
//!   - No-op `verify_tables`
//!
//! # SQL modes (`ModeSelection`)
//!
//! - [`ModeSelection::Specialized`] *(default)* compiles dedicated SQL per `(actor, action, resource)` signature.
//! - [`ModeSelection::Shared`] parameterizes the action bind and shares one compiled SQL template across actions with compatible reachable recursion and derived CTE topology, isolating actions whose dependency topology differs.
//!
//! # Inline SQL expansion (`sqlgen`)
//!
//! [`sqlgen::expand`] and [`sqlgen::inline_sql`] rewrite PostgreSQL templates targeting authorization programs (`allow/3`) containing `verdict.is_authorized(Actor(expr), 'action', Resource(expr) [, global => expr, bypass_when => expr, correlated => true|false])` and `verdict.authorized_ids(...)` (with single-quoted action literals) into distinct `.gen.sql` outputs without executing SQL, returning [`sqlgen::Error`] on failure. Single-quoted strings, `E'...'` escapes, dollar-quoted blocks, `--` comments, and nested `/* ... */` comments are preserved, and root-table elision runs when `is_authorized` references a host table's `@primary_key`. Emitted text comparisons use `COLLATE "C"`; index mapped text columns with `COLLATE "C"` accordingly. For programs declaring `@context` relations, use [`sqlgen::expand_without_context`] when a host query is known to execute with no runtime context facts.
//!
//! Static host-SQL lints can be configured under `sql.lint` (`"error"`, `"warn"`, `"off"`) or suppressed per call with `-- verdict-sql: allow(<code>)`:
//!
//! - **Default `error`:** `unparenthesized-or-guard`, `outer-join-on-primary-entity`, `partial-upsert-guard`, `self-authorizing-actor-column`.
//! - **Default `warn`:** `negated-authorization-filter`, `unguarded-projection-only`, `outer-join-missing-correlated`, `self-table-in-locking-query`.
//! - **Default `off`:** `recursive-in-subquery`.
//!
//! # Program requirements
//!
//! `useverdict-build` targets `@database("postgres")` programs. `allow` rules use concrete uppercase entity types, variable-action rules use configured `actions`, `@context` relations use a single concrete signature per relation, and polymorphic predicates in [`QueryConfig::query`] use explicit type qualifiers.
mod generator;
pub mod sqlgen;
pub use generator::{
    QueryConfig, generate, generate_batch, generate_batch_for, generate_with_queries,
};
#[derive(Debug)]
pub enum Error {
    Config(String),
    Policy(String),
    Generation(String),
    Io {
        path: PathBuf,
        source: std::io::Error,
    },
    Sql(sqlgen::Error),
}
impl std::fmt::Display for Error {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Config(s) | Self::Policy(s) | Self::Generation(s) => f.write_str(s),
            Self::Io { path, source } => write!(f, "{}: {source}", path.display()),
            Self::Sql(e) => e.fmt(f),
        }
    }
}
impl std::error::Error for Error {}
impl From<String> for Error {
    fn from(s: String) -> Self {
        Self::Generation(s)
    }
}
impl From<Error> for String {
    fn from(e: Error) -> Self {
        e.to_string()
    }
}
impl From<sqlgen::Error> for Error {
    fn from(e: sqlgen::Error) -> Self {
        Self::Sql(e)
    }
}
use serde::Deserialize;
use std::{
    collections::BTreeMap,
    fs,
    path::{Path, PathBuf},
};
use useverdict::{GroundTerm, Value};
#[derive(Clone, Copy, Default, Deserialize, PartialEq, Eq)]
#[serde(rename_all = "lowercase")]
pub enum ModeSelection {
    #[default]
    Specialized,
    Shared,
}
#[derive(Default, Deserialize)]
#[serde(deny_unknown_fields)]
struct SqlConfig {
    #[serde(default)]
    lint: BTreeMap<String, String>,
    #[serde(default)]
    inline: Vec<Inline>,
}
#[derive(Deserialize)]
struct Inline {
    src: PathBuf,
    out: PathBuf,
}
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Config {
    version: u32,
    policy: PathBuf,
    #[serde(default, alias = "sql_variants")]
    mode: ModeSelection,
    #[serde(default)]
    sql: SqlConfig,
    #[serde(default)]
    actions: Vec<String>,
    #[serde(default)]
    queries: Vec<QueryConfig>,
}
pub struct Builder {
    config: Config,
    base: PathBuf,
}
pub fn configure(program: impl Into<PathBuf>) -> Builder {
    Builder {
        config: Config {
            version: 1,
            policy: program.into(),
            mode: ModeSelection::Specialized,
            sql: Default::default(),
            actions: vec![],
            queries: vec![],
        },
        base: PathBuf::new(),
    }
}
pub fn from_config(path: impl AsRef<Path>) -> Result<Builder, Error> {
    let path = path.as_ref();
    let config: Config =
        serde_yaml::from_str(&read(path)?).map_err(|e| Error::Config(e.to_string()))?;
    if config.version != 1 {
        return Err(Error::Config("Expected config version 1".into()));
    }
    Ok(Builder {
        config,
        base: path.parent().unwrap_or(Path::new("")).into(),
    })
}
fn read(path: &Path) -> Result<String, Error> {
    println!("cargo:rerun-if-changed={}", path.display());
    fs::read_to_string(path).map_err(|source| Error::Io {
        path: path.to_owned(),
        source,
    })
}
impl Builder {
    pub fn mode(mut self, mode: ModeSelection) -> Self {
        self.config.mode = mode;
        self
    }
    pub fn actions(mut self, actions: impl IntoIterator<Item = impl Into<String>>) -> Self {
        self.config.actions = actions.into_iter().map(Into::into).collect();
        self
    }
    pub fn queries(mut self, queries: impl IntoIterator<Item = QueryConfig>) -> Self {
        self.config.queries = queries.into_iter().collect();
        self
    }
    pub fn generate(self) -> Result<(), Error> {
        let dir =
            std::env::var_os("OUT_DIR").ok_or_else(|| Error::Config("Missing OUT_DIR".into()))?;
        let program = read(&self.base.join(&self.config.policy))?;
        let client = useverdict::AuthorizationClient::postgres(&program).map_err(Error::Policy)?;
        let source = generator::generate_with_queries(
            &program,
            self.config.mode,
            &self.config.actions,
            &self.config.queries,
        )?;
        let mut files = vec![(PathBuf::from(dir).join("verdict.rs"), source)];
        for entry in self.config.sql.inline {
            let src = self.base.join(entry.src);
            let out = self.base.join(entry.out);
            if !out.to_string_lossy().ends_with(".gen.sql") || out == src {
                return Err(Error::Config("Expected a distinct .gen.sql output".into()));
            }
            let expanded = sqlgen::expand(&client, &read(&src)?, &self.config.sql.lint)?;
            files.push((out, expanded));
        }
        for (path, content) in files {
            if fs::read_to_string(&path).ok().as_deref() != Some(content.as_str()) {
                fs::write(&path, content).map_err(|source| Error::Io {
                    path: path.to_owned(),
                    source,
                })?;
            }
        }
        Ok(())
    }
}
fn dummy(ty: &str) -> GroundTerm {
    match ty {
        "int" => GroundTerm::Constant(Value::Int64(0)),
        "boolean" => GroundTerm::Constant(Value::Boolean(false)),
        "string" => GroundTerm::Constant(Value::String(String::new())),
        _ => GroundTerm::Identity {
            type_name: ty.into(),
            id: String::new(),
        },
    }
}
