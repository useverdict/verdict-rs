//! Build-time Rust client generation and PostgreSQL inline SQL expansion for Verdict.
//!
//! Run `useverdict-build` from `build.rs` to compile a PostgreSQL `.vd` policy into `$OUT_DIR/verdict.rs` (included via `useverdict::include_verdict!()`, which requires `useverdict` features `aot` and `macros`) and optionally expand `verdict.is_authorized(...)` / `verdict.authorized_ids(...)` calls in host PostgreSQL `.sql` templates into `.gen.sql` files.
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
//! sql:
//!   lint:
//!     recursive-in-subquery: warn
//!   inline:
//!     - src: queries/list_docs.sql
//!       out: queries/list_docs.gen.sql
//! ```
//!
//! Alternatively, use [`configure`] to set the policy path, [`ModeSelection`], and `actions` directly in `build.rs`. [`Builder::generate`] emits `cargo:rerun-if-changed` for the config, policy, and inline `.sql` inputs, and writes `$OUT_DIR/verdict.rs` and `.gen.sql` outputs only when contents change.
//!
//! # Generated Rust API
//!
//! Including `$OUT_DIR/verdict.rs` defines:
//!
//! - `pub struct Verdict;` with `authorize_<actor>_<action>_<resource>(&self, actor: &<Actor>, resource: &<Resource> [, globals: &Globals]) -> useverdict::postgres::Pending<bool>` for each concrete `(Actor, action, Resource)` from `allow` rules.
//! - `pub struct FakeVerdict;` with `set_<actor>_<action>_<resource>(&mut self, actor: &<Actor>, resource: &<Resource>, allowed: bool)` and async `authorize_<actor>_<action>_<resource>(&self, actor: &<Actor>, resource: &<Resource> [, globals: &Globals]) -> Result<bool, String>` (defaults to `false`).
//! - Entity newtypes `pub struct <Entity>(pub String);` and, when declared, `pub struct Globals { ... }` (`i64`, `bool`, or `String` fields).
//!
//! # Inline SQL expansion (`sqlgen`)
//!
//! [`sqlgen::expand`] and [`sqlgen::inline_sql`] rewrite PostgreSQL templates containing `verdict.is_authorized(Actor(expr), 'action', Resource(expr) [, global => expr, bypass_when => expr, correlated => true|false])` and `verdict.authorized_ids(...)` without executing SQL. Single-quoted strings, `E'...'` escapes, dollar-quoted blocks, `--` comments, and nested `/* ... */` comments are preserved, and root-table elision runs when `is_authorized` references a host table's primary key. Emitted text comparisons use `COLLATE "C"`; index mapped text columns with `COLLATE "C"` accordingly.
//!
//! Static host-SQL lints can be configured under `sql.lint` (`"error"`, `"warn"`, `"off"`) or suppressed per call with `-- verdict-sql: allow(<code>)`:
//!
//! - **Default `error`:** `unparenthesized-or-guard`, `outer-join-on-primary-entity`, `partial-upsert-guard`, `self-authorizing-actor-column`.
//! - **Default `warn`:** `negated-authorization-filter`, `unguarded-projection-only`, `outer-join-missing-correlated`, `self-table-in-locking-query`.
//! - **Default `off`:** `recursive-in-subquery`.
//!
//! # Limitations
//!
//! - **PostgreSQL only:** [`generate`] and [`Builder::generate`] reject `@database("sqlite")` policies.
//! - **`authorize` checks only:** `enumerate`, `filter`, general queries, and per-request `context` facts are not generated; `allow` clauses require concrete uppercase entity types, and variable-action rules require configuring `actions`.
//! - **`FakeVerdict` ignores `Globals` contents:** `FakeVerdict::authorize_*` accepts `&Globals` when the policy declares globals, but keys decisions only by `(method, actor, resource)`.
//! - **`shared` mode retains some action-specific slices:** [`ModeSelection::Shared`] parameterizes the action bind, but generated SQL currently still includes some action-specific dependency slices.
//! - **`sqlgen` constraints:** Requires the authorization profile (`allow/3`), single-quoted action literals, and distinct `.gen.sql` output paths; runtime `context` relations are not bound.
//! - **String errors:** Public functions currently return `Result<_, String>`.
pub mod sqlgen;
use serde::Deserialize;
use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    path::{Path, PathBuf},
};
use useverdict::{
    GroundTerm, Inputs, Value,
    clause::Term,
    language,
    plan::{self, Argument, Mode, Origin},
};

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
}
/// Prepare a finite catalog before opening a database connection.
/// The caller supplies operation shapes and can discard all input values
/// after compilation. Only symbolic binding locations enter the cache.
pub fn compile_catalog(
    policy: &str,
    mode: ModeSelection,
    prepare: impl FnOnce(&useverdict::AuthorizationClient) -> Result<(), String>,
) -> Result<useverdict::AuthorizationClient, String> {
    let client = useverdict::AuthorizationClient::postgres(policy)?;
    let client = if mode == ModeSelection::Shared {
        client.shared()
    } else {
        client
    };
    prepare(&client)?;
    Ok(client.freeze())
}
pub struct Builder {
    config: Config,
    base: PathBuf,
}
pub fn configure(policy: impl Into<PathBuf>) -> Builder {
    Builder {
        config: Config {
            version: 1,
            policy: policy.into(),
            mode: ModeSelection::Specialized,
            sql: Default::default(),
            actions: vec![],
        },
        base: PathBuf::new(),
    }
}
pub fn from_config(path: impl AsRef<Path>) -> Result<Builder, String> {
    let path = path.as_ref();
    let config: Config = serde_yaml::from_str(&read(path)?).map_err(|e| e.to_string())?;
    if config.version != 1 {
        return Err("Expected config version 1".into());
    }
    Ok(Builder {
        config,
        base: path.parent().unwrap_or(Path::new("")).into(),
    })
}
fn read(path: &Path) -> Result<String, String> {
    println!("cargo:rerun-if-changed={}", path.display());
    fs::read_to_string(path).map_err(|e| format!("{}: {e}", path.display()))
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
    pub fn generate(self) -> Result<(), String> {
        let dir = std::env::var_os("OUT_DIR").ok_or("Missing OUT_DIR")?;
        let policy = read(&self.base.join(&self.config.policy))?;
        let client = useverdict::AuthorizationClient::postgres(&policy)?;
        let source = generate(&policy, self.config.mode, &self.config.actions)?;
        let mut files = vec![(PathBuf::from(dir).join("verdict.rs"), source)];
        for entry in self.config.sql.inline {
            let src = self.base.join(entry.src);
            let out = self.base.join(entry.out);
            if !out.to_string_lossy().ends_with(".gen.sql") || out == src {
                return Err("Expected a distinct .gen.sql output".into());
            }
            let expanded = sqlgen::expand(&client, &read(&src)?, &self.config.sql.lint)?;
            files.push((out, expanded));
        }
        for (path, content) in files {
            if fs::read_to_string(&path).ok().as_deref() != Some(content.as_str()) {
                fs::write(&path, content).map_err(|e| format!("{}: {e}", path.display()))?;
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
/// Emit the exact SQL and input locations for each typed authorization shape.
/// Only policy literals and configuration enter the generated source.
pub fn generate(policy: &str, mode: ModeSelection, actions: &[String]) -> Result<String, String> {
    let program = language::compile(policy)?;
    if program.database.as_deref() == Some("sqlite") {
        return Err("Expected a PostgreSQL policy".into());
    }
    let mut methods = BTreeSet::new();
    let mut entities = BTreeSet::new();
    let mut inputs = Inputs::default();
    for (name, ty) in &program.globals {
        inputs.globals.insert(name.clone(), dummy(ty));
    }
    let mut out = String::from(
        "#[derive(Clone,Default)] pub struct Verdict;\n#[derive(Clone,Default)] pub struct FakeVerdict { decisions: std::collections::BTreeMap<(&'static str,String,String),bool> }\n",
    );
    let mut real = String::new();
    let mut fake = String::new();
    let mut names = BTreeSet::new();
    if let Some(def) = program.definitions.get(&("allow".into(), 3)) {
        for clause in &def.clauses {
            let [actor, _, resource] = clause.head.types.as_slice() else {
                continue;
            };
            if !actor.starts_with(char::is_uppercase) || !resource.starts_with(char::is_uppercase) {
                return Err("Authorization methods require concrete entity types".into());
            }
            let options = match &clause.head.terms[1] {
                Term::Literal(_, action) => vec![action.clone()],
                _ if actions.is_empty() => {
                    return Err("Configure actions for variable action rules".into());
                }
                _ => actions.to_vec(),
            };
            for action in options {
                if !actions.is_empty() && !actions.contains(&action) {
                    continue;
                }
                methods.insert((actor.clone(), action, resource.clone()));
            }
        }
    }
    for (actor, action, resource) in methods {
        entities.insert(actor.clone());
        entities.insert(resource.clone());
        let name = format!("{}_{}_{}", actor, action, resource)
            .to_ascii_lowercase()
            .replace('-', "_");
        if !name.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_')
            || !names.insert(name.clone())
        {
            return Err(format!("Invalid or duplicate method {name}"));
        }
        let mut req = inputs.request(
            "authorize",
            vec![
                Argument::Bound(dummy(&actor)),
                Argument::Bound(GroundTerm::Constant(Value::String(action.clone()))),
                Argument::Bound(dummy(&resource)),
            ],
            Mode::Check,
        );
        req.shared_action = mode == ModeSelection::Shared;
        let plan = plan::build(&program, &req, plan::DialectProfile::POSTGRES)?;
        let sql = useverdict::postgres::emit(&plan);
        let mut params = Vec::new();
        for origin in plan.origins {
            params.push(match origin {
                Origin::Argument(0) => "useverdict::Value::String(actor.0.clone())".into(),
                Origin::Argument(1) => format!("useverdict::Value::String({action:?}.into())"),
                Origin::Argument(2) => "useverdict::Value::String(resource.0.clone())".into(),
                Origin::Global(name) => {
                    format!("useverdict::ToVerdictTerm::to_verdict_term(&globals.{name}).value()")
                }
                _ => return Err("Unsupported generated input".into()),
            });
        }
        let globals = if program.globals.is_empty() {
            ""
        } else {
            ", globals: &Globals"
        };
        let args = format!("actor:&{actor}, resource:&{resource}{globals}");
        let values = params.join(",");
        real.push_str(&format!("pub fn authorize_{name}(&self,{args})->useverdict::postgres::Pending<bool>{{useverdict::postgres::Pending::new(Ok(useverdict::postgres::Statement{{sql:{sql:?}.into(),params:vec![{values}],columns:vec![]}}),useverdict::postgres::decision)}}\n"));
        fake.push_str(&format!("pub fn set_{name}(&mut self,actor:&{actor},resource:&{resource},allowed:bool){{self.decisions.insert(({name:?},actor.0.clone(),resource.0.clone()),allowed);}}\npub async fn authorize_{name}(&self,actor:&{actor},resource:&{resource}{globals})->Result<bool,String>{{Ok(self.decisions.get(&({name:?},actor.0.clone(),resource.0.clone())).copied().unwrap_or(false))}}\n"));
    }
    for entity in entities {
        out.push_str(&format!(
            "#[derive(Clone,Debug,Eq,PartialEq,Ord,PartialOrd)] pub struct {entity}(pub String);\n"
        ));
    }
    if !program.globals.is_empty() {
        out.push_str("pub struct Globals{");
        for (name, ty) in &program.globals {
            let ty = match ty.as_str() {
                "int" => "i64",
                "boolean" => "bool",
                _ => "String",
            };
            out.push_str(&format!("pub {name}:{ty},"));
        }
        out.push_str("}\n");
    }
    out.push_str(&format!(
        "impl Verdict{{{real}}}\nimpl FakeVerdict{{{fake}}}\n"
    ));
    Ok(out)
}
