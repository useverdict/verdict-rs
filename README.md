# Verdict for Rust

Verdict compiles `.vd` authorization and logic policies into parameterized SQL executed directly on your application's PostgreSQL or SQLite connection.

> **Status:** Early alpha (`0.1.0-alpha.0`). APIs may change before `1.0`. Requires Rust `1.85+` (edition `2024`).

## Crates

| Crate | Role |
| --- | --- |
| [`useverdict`](crates/useverdict) | `.vd` compiler, SQLite and PostgreSQL clients, `sqlx::QueryBuilder` integration, and runtime support for AOT-generated clients. |
| [`useverdict-build`](crates/useverdict-build) | `build.rs` generator for typed PostgreSQL `Verdict` / `FakeVerdict` clients and `.sql` template expansion (`sqlgen`) with static host-SQL linting. |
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

Async PostgreSQL methods return `postgres::Pending<T>`, which borrows an executor only when bound with `.with_tx(&mut tx)` or `.with_connection(&mut db)` and awaited.

## Build-time AOT client and inline SQL (`useverdict-build`)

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

Example `verdict.gen.yaml`:

```yaml
version: 1
policy: policy.vd
mode: specialized # or: shared
actions:
  - read
sql:
  lint:
    recursive-in-subquery: warn
  inline:
    - src: queries/list_docs.sql
      out: queries/list_docs.gen.sql
```

Include `$OUT_DIR/verdict.rs` via `useverdict::include_verdict!()` (requires both `aot` and `macros` features):

```rust,ignore
mod policy {
    useverdict::include_verdict!();
}

let allowed = policy::Verdict
    .authorize_user_read_doc(
        &policy::User("alice".into()),
        &policy::Doc("doc-1".into()),
    )
    .with_connection(&mut pool)
    .await?;
```

The same build step generates `policy::FakeVerdict` for unit tests and expands `verdict.is_authorized(...)` / `verdict.authorized_ids(...)` calls in configured `.sql` files into `.gen.sql` outputs.

## SQL composition and PostgreSQL indexing

- **`sqlx::QueryBuilder`:** With `sqlx-postgres`, `VerdictQueryBuilderExt::push_verdict` appends a compiled `Statement` fragment, renumbering `$1, $2, ...` placeholders and reusing slots for repeated references while skipping SQL strings, dollar-quoted blocks, and comments.
- **Text column collation:** Emitted PostgreSQL queries compare `text` and `varchar` columns with `COLLATE "C"`. Define B-tree indexes on mapped text columns with `COLLATE "C"` (for example, `CREATE INDEX ... ON grants (actor COLLATE "C", doc COLLATE "C")`) so PostgreSQL can use those indexes.
- **SQLite:** Enable `rusqlite` (sync) or `sqlx-sqlite` (async) for SQLite policy execution, `GeneralClient::query_as`, `verify_tables` / `verify_tables_async`, and `sqlite::SqliteSplitFactStore`.

## Feature flags (`useverdict`)

| Feature | Default | Description |
| --- | --- | --- |
| `compiler` | Yes | `.vd` frontend, Clause IR, `SqlPlan` planner, SQLite and PostgreSQL emitters, and dynamic clients (implies `aot`). |
| `aot` | Yes | Runtime `Statement`, `postgres::Pending`, and `postgres::PgExecutor` for pre-compiled clients. |
| `macros` | Yes | `#[derive(VerdictId)]`, `#[derive(VerdictRow)]`, `verdict_id!`, `verdict_fact!`, `verdict_query!`, and (with `aot`) `include_verdict!`. |
| `sqlx-postgres` | No | `PgExecutor` for `sqlx::PgConnection`, `sqlx::Transaction`, and `sqlx::PgPool`, plus `VerdictQueryBuilderExt` and `verify_pg_tables`. |
| `tokio-postgres` | No | `PgExecutor` for `tokio_postgres::Client` and `tokio_postgres::Transaction`. |
| `deadpool` | No | Enables `tokio-postgres` plus `PgExecutor` for `deadpool_postgres::Pool` and `deadpool_postgres::Transaction`. |
| `rusqlite` / `sqlx-sqlite` | No | Sync (`rusqlite`) or async (`sqlx`) SQLite execution and table verification. |
| `uuid` | No | `uuid::Uuid` support in `IdentityRef`, `verdict_id!`, and `FromVerdictTerm`. |
| `chrono` / `time` / `jiff` | No | Timestamp conversions encoded as Unix epoch milliseconds (`Value::Int64`). |

## Current limitations

- **AOT codegen and `sqlgen` are PostgreSQL-only:** `useverdict-build` rejects `@database("sqlite")` policies.
- **Generated `Verdict` methods cover `authorize` checks only:** `enumerate`, `filter`, general queries, and per-request `context` facts are not generated; `allow` rules must use concrete entity types, and variable-action rules require an explicit `actions` list.
- **`FakeVerdict` ignores `Globals` contents:** Generated `FakeVerdict::authorize_*` methods accept `&Globals` when declared by the policy, but key decisions only by `(method, actor, resource)`.
- **`shared` mode is not fully action-agnostic:** `ModeSelection::Shared` / `AuthorizationClient::shared()` parameterizes the action bind, but generated SQL currently still retains some action-specific dependency slices.
- **`sqlgen` constraints:** Requires the authorization profile (`allow/3`), single-quoted action literals, and distinct `.gen.sql` outputs; runtime `context` relations are not bound.
- **`push_verdict` accepts scalar bindings only:** Fragments with `Value::Array` parameters return an error; use `postgres::bind` or `PgExecutor` instead.
- **String errors:** Public APIs currently return `Result<_, String>`.

## License

Apache License, Version 2.0. See [LICENSE](LICENSE) and [NOTICE](NOTICE).
