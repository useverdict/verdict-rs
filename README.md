# Verdict for Rust

Verdict compiles `.vd` authorization and logic policies into parameterized SQL executed directly on your application's PostgreSQL or SQLite connection.

> **Status:** Early alpha (`0.1.0-alpha.0`). APIs may change before `1.0`. Requires Rust `1.85+` (edition `2024`).

## Crates

| Crate | Role |
| --- | --- |
| [`useverdict`](crates/useverdict) | `.vd` compiler, SQLite and PostgreSQL clients, `sqlx::QueryBuilder` integration, and compiler-free `aot` runtime for generated clients. |
| [`useverdict-build`](crates/useverdict-build) | `build.rs` generator for typed PostgreSQL `Verdict` / `FakeVerdict` clients, named queries, SQL fragment builders, and `.sql` template expansion (`sqlgen`) with static host-SQL linting. |
| [`useverdict-macros`](crates/useverdict-macros) | `#[derive(VerdictId)]` and `#[derive(VerdictRow)]` macros (re-exported by `useverdict` under the default `macros` feature). |

## Quick start (PostgreSQL, dynamic client)

```toml
[dependencies]
useverdict = { version = "0.1.0-alpha.0", features = ["sqlx-postgres"] }
```

```rust,ignore
use useverdict::{postgres, Identity, Inputs, ToVerdictTerm};

const POLICY: &str = r#"
@database("postgres");
@table("grants", actor: "text", doc: "text")
declare grant(User, Doc);

allow(u, "read", d) if grant(u, d);
"#;

async fn can_read(
    tx: &mut sqlx::Transaction<'_, sqlx::Postgres>,
    user_id: &str,
    doc_id: &str,
) -> Result<bool, String> {
    let client = postgres::AuthorizationClient::new(POLICY)?;
    client
        .authorize(
            Identity::new("User", user_id).to_verdict_term(),
            "read",
            Identity::new("Doc", doc_id).to_verdict_term(),
            &Inputs::default(),
        )
        .with_tx(tx)
        .await
}
```

Async PostgreSQL methods return `postgres::Pending<T, E>`, which borrows an executor only when bound with `.with_tx(&mut tx)` or `.with_connection(&mut db)` and awaited (or owned via `.with_pool(pool)`). Call `.into_statement()` to inspect or execute the compiled `Statement` directly.

## Choose where to authorize

Default to dedicated client calls for single-resource operations and use SQL composition when you need set filtering in the database:

| Operation | Recommended surface | Why |
| --- | --- | --- |
| Single-row reads, mutations (`INSERT`, `UPDATE`, `DELETE`, upserts), and RPC guards | `authorize_*` / `enforce_*` (or dynamic `authorize`) on the same pool or `.with_tx(&mut tx)` | Keeps one auditable choke point, preserves `403` vs. `404` semantics, supports `@context` facts, and keeps CRUD SQL plain. |
| Bounded candidate slices already in memory | `filter_*` (or dynamic `filter`) | Checks a batch in one query without coupling query files to a SQL preprocessor. |
| Paginated, sorted, or searched lists (`ORDER BY ... LIMIT`, `COUNT(*)`) and fan-out joins | `verdict.sql().is_authorized_*` / `authorized_ids_*` / `paired_*` or `sql.inline` | Filters rows before sorting, pagination, or counting without N+1 round trips. |

## Build-time AOT client and inline SQL (`useverdict-build`)

Use `useverdict-build` in `build.rs` to compile `@database("postgres")` `.vd` policies ahead of time so production binaries can disable the `compiler` feature and ship only the lightweight `aot` runtime:

```toml
[dependencies]
useverdict = { version = "0.1.0-alpha.0", default-features = false, features = ["aot", "macros", "sqlx-postgres"] }

[build-dependencies]
useverdict-build = "0.1.0-alpha.0"
```

```rust,ignore
// build.rs
fn main() {
    useverdict_build::from_config("verdict.gen.yaml")
        .expect("load verdict.gen.yaml")
        .generate()
        .expect("generate Verdict client and SQL");
}
```

Example `verdict.gen.yaml` (`version: 1`):

```yaml
version: 1
policy: policy.vd
mode: specialized # or: shared (alias: sql_variants)
actions:
  - read
  - write
queries:
  - name: OwnedDocs
    query: owner(doc: Doc, user: User)
    inputs: [user]
    mode: query # or: check
sql:
  lint:
    recursive-in-subquery: warn
  inline:
    - src: queries/list_docs.sql
      out: queries/list_docs.gen.sql
```

Alternatively, configure generation programmatically in `build.rs` with `useverdict_build::configure("policy.vd").mode(...).actions(...).queries(...).generate()`, or call `useverdict_build::generate` / `useverdict_build::generate_with_queries` directly.

### Generated Rust API

Include `$OUT_DIR/verdict.rs` via `useverdict::include_verdict!()` (requires both `aot` and `macros` features, or `include!(concat!(env!("OUT_DIR"), "/verdict.rs"))` with `aot` alone). Generated methods return `useverdict::aot::Request<T>` / `Result<_, useverdict::aot::Error>`. The generated module re-exports `useverdict::aot::{Column, Error}` and defines:

- **Entity newtypes:** `pub struct <Entity>(pub String);` for every concrete entity type referenced by globals, context relations, `allow` rules, or configured queries.
- **Scoped request bindings:** When the policy declares `$globals` or `@context` relations (with a single concrete signature per relation), `Globals`, `Context`, and `Bindings` structs are generated alongside `Verdict::bind(self, bindings: Bindings) -> Self` and `FakeVerdict::bind(self, bindings: Bindings) -> Self`.
- **`Verdict` authorization methods:** For each concrete `(Actor, action, Resource)` from `allow` rules (lowercased, hyphens replaced with `_`; variable-action rules use the configured `actions` list):
  - `authorize_<actor>_<action>_<resource>(&self, actor, resource) -> aot::Request<bool>`
  - `enforce_<actor>_<action>_<resource>(&self, actor, resource) -> aot::Request<()>` (returns `Err(Error::Denied { operation })` on denial)
  - `enumerate_<actor>_<action>_<resource>(&self, actor) -> aot::Request<Vec<Resource>>`
  - `filter_<actor>_<action>_<resource>(&self, actor, candidates: &[Resource]) -> aot::Request<Vec<Resource>>`
- **Named queries:** Each entry in `queries` (using explicit type qualifiers when a predicate signature is polymorphic) generates a `snake_case` method on `Verdict` returning `aot::Request<bool>` (`mode: check`), `aot::Request<Vec<T>>` (single output), or `aot::Request<Vec<<Name>Row>>` (multiple outputs).
- **Schema verification:** `Verdict::verify_tables(&self, db: &mut impl PgExecutor) -> Result<(), Error>` checks mapped `@table` columns against `pg_catalog.pg_attribute`, returning `Error::TableVerification(Vec<TableMismatch>)` on mismatch.
- **SQL fragment builders (`verdict.sql()`):** Returns `Sql<'_>` exposing `authorized_ids_<name>`, `is_authorized_<name>(actor, resource, correlated)`, `paired_membership_<name>(actor, resource)`, `paired_<name>(actor, resource, traversal)`, and `with_table_<name>(actor, resource, table)` (root self-table elision for `@primary_key` tables), each returning `Result<postgres::Statement, Error>`.
- **`FakeVerdict` test double:** Supports `.bind(bindings)` (keying decisions by `(operation, bindings, actor, resource)`), `set_<name>(actor, resource, allowed)`, async `authorize_*` / `enforce_*` / `enumerate_*` / `filter_*`, `on_<query>(handler)` callbacks for configured queries, and no-op `verify_tables`.

```rust,ignore
mod policy {
    useverdict::include_verdict!();
}

let client = policy::Verdict::default().bind(policy::Bindings {
    globals: policy::Globals {
        tenant: policy::Tenant("acme".into()),
    },
    context: policy::Context::default(),
});

client
    .enforce_user_read_doc(&policy::User("alice".into()), &policy::Doc("doc-1".into()))
    .with_connection(&mut pool)
    .await?;

let readable = client
    .filter_user_read_doc(
        &policy::User("alice".into()),
        &[policy::Doc("doc-1".into()), policy::Doc("doc-2".into())],
    )
    .with_connection(&mut pool)
    .await?;
```

### Inline SQL expansion (`sqlgen`)

Configured `sql.inline` entries expand `verdict.is_authorized(...)` and `verdict.authorized_ids(...)` calls (with single-quoted action literals) in PostgreSQL `.sql` files targeting authorization policies (`allow/3`) into distinct `.gen.sql` outputs without executing SQL. Expansion preserves quoted strings, `E'...'` escapes, dollar-quoted blocks, and comments, performs root-table elision when a mapped `@table` declares `@primary_key("<col>")`, and runs static host-SQL lints configurable under `sql.lint` (`error`, `warn`, `off`) or suppressible per call via `-- verdict-sql: allow(<code>)`. For policies declaring `@context` relations, use `sqlgen::expand_without_context` when a host query is known to execute with no runtime context facts.

### SQL specialization (`specialized` vs. `shared`)

- **`specialized` (default):** Compiles dedicated SQL per concrete `(actor, action, resource)` signature.
- **`shared`:** Parameterizes the action bind (`$N`) and shares a single compiled SQL template across actions with compatible reachable recursion and derived CTE topology, while isolating actions whose dependency topology differs.

## SQL composition and PostgreSQL indexing

- **`Statement::append_fragment`:** Appends a compiled `Statement` fragment onto a host `Statement`, shifting `$1, $2, ...` slots past existing parameters while skipping SQL strings, dollar-quoted blocks, and comments.
- **`sqlx::QueryBuilder`:** With `sqlx-postgres`, `VerdictQueryBuilderExt::push_verdict` appends a `Statement` fragment into a `sqlx::QueryBuilder` (supporting scalar and typed non-empty array bindings), renumbering placeholders and reusing slots for repeated references.
- **Text column collation:** Emitted PostgreSQL queries compare `text` and `varchar` columns with `COLLATE "C"`. Define B-tree indexes on mapped text columns with `COLLATE "C"` (for example, `CREATE INDEX ... ON grants (actor COLLATE "C", doc COLLATE "C")`) so PostgreSQL can use those indexes.
- **SQLite:** Enable `rusqlite` (sync) or `sqlx-sqlite` (async) for SQLite policy execution, `GeneralClient::query_as`, `verify_tables` / `verify_tables_async`, and `sqlite::SqliteSplitFactStore`.

## Feature flags (`useverdict`)

| Feature | Default | Description |
| --- | --- | --- |
| `compiler` | Yes | `.vd` frontend, Clause IR, `SqlPlan` planner, SQLite and PostgreSQL emitters, and dynamic clients (implies `aot`). |
| `aot` | Yes | Compiler-free runtime (`aot::Error`, `aot::Request`, `aot::Column`, `aot::verify_tables`, `Statement::append_fragment`, `postgres::Pending`, and `postgres::PgExecutor`). |
| `macros` | Yes | `#[derive(VerdictId)]`, `#[derive(VerdictRow)]`, `verdict_id!`, `verdict_fact!`, `verdict_query!`, and (with `aot`) `include_verdict!`. |
| `sqlx-postgres` | No | `PgExecutor` for `sqlx::PgConnection`, `sqlx::Transaction`, and `sqlx::PgPool`, plus `VerdictQueryBuilderExt` and `verify_pg_tables`. |
| `tokio-postgres` | No | `PgExecutor` for `tokio_postgres::Client` and `tokio_postgres::Transaction`. |
| `deadpool` | No | Enables `tokio-postgres` plus `PgExecutor` for `deadpool_postgres::Pool` and `deadpool_postgres::Transaction`. |
| `rusqlite` / `sqlx-sqlite` | No | Sync (`rusqlite`) or async (`sqlx`) SQLite execution and table verification. |
| `uuid` | No | `uuid::Uuid` support in `IdentityRef`, `verdict_id!`, and `FromVerdictTerm`. |
| `chrono` / `time` / `jiff` | No | Timestamp conversions encoded as Unix epoch milliseconds (`Value::Int64`). |

## License

Apache License, Version 2.0. See [LICENSE](LICENSE) and [NOTICE](NOTICE).
