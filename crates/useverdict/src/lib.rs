//! Logic-to-SQL compiler and embedded authorization client for Verdict.
//!
//! `useverdict` compiles `.vd` authorization and logic policies into parameterized SQL and executes them on caller-owned PostgreSQL or SQLite connections and transactions.
//!
//! # Execution models
//!
//! - **Dynamic compilation (`compiler` feature, default):** Parse and plan `.vd` policies in process, cache SQL templates by request shape, and rebind parameters per call. Use [`AuthorizationClient`] / [`GeneralClient`] for SQLite or raw [`Statement`](sqlite::Statement) generation, or [`postgres::AuthorizationClient`] / [`postgres::GeneralClient`] for async PostgreSQL.
//! - **Compiler-free AOT runtime (`aot` feature, default):** Disable default features and enable `aot` plus a PostgreSQL driver feature (`sqlx-postgres`, `tokio-postgres`, or `deadpool`) to execute `useverdict-build` output without bundling the `.vd` compiler. Generated clients use [`aot::Request`] (`postgres::Pending<T, aot::Error>`), [`aot::Error`], [`aot::Column`], and [`aot::verify_tables`]. Including `$OUT_DIR/verdict.rs` via [`include_verdict!`] also requires the `macros` feature.
//!
//! # PostgreSQL quick start
//!
//! With `sqlx-postgres` enabled:
//!
//! ```rust,ignore
//! use useverdict::{postgres, Identity, Inputs, ToVerdictTerm};
//!
//! const POLICY: &str = r#"
//! @database("postgres");
//! @table("grants", actor: "text", doc: "text")
//! declare grant(User, Doc);
//!
//! allow(u, "read", d) if grant(u, d);
//! "#;
//!
//! async fn check_access(
//!     tx: &mut sqlx::Transaction<'_, sqlx::Postgres>,
//!     user: &str,
//!     doc: &str,
//! ) -> Result<bool, String> {
//!     let client = postgres::AuthorizationClient::new(POLICY)?;
//!     client
//!         .authorize(
//!             Identity::new("User", user).to_verdict_term(),
//!             "read",
//!             Identity::new("Doc", doc).to_verdict_term(),
//!             &Inputs::default(),
//!         )
//!         .with_tx(tx)
//!         .await
//! }
//! ```
//!
//! Async PostgreSQL methods return [`postgres::Pending<T, E>`], borrowing a [`postgres::PgExecutor`] only when bound via [`with_tx`](postgres::Pending::with_tx) or [`with_connection`](postgres::Pending::with_connection) and awaited (or owned via [`with_pool`](postgres::Pending::with_pool)). Call [`into_statement`](postgres::Pending::into_statement) to extract the prepared [`postgres::Statement`] directly.
//!
//! Emitted PostgreSQL queries compare `text` and `varchar` columns with `COLLATE "C"`; index mapped text columns with `COLLATE "C"` so PostgreSQL can use B-tree indexes.
//!
//! # SQL fragment composition and macros
//!
//! - [`postgres::Statement::append_fragment`] appends a compiled fragment onto a host [`postgres::Statement`], shifting `$1, $2, ...` bind slots past existing parameters while skipping quoted strings, dollar-quoted blocks, and comments.
//! - With `sqlx-postgres`, `VerdictQueryBuilderExt::push_verdict` appends a [`Statement`](postgres::Statement) (supporting scalar and typed non-empty array bindings) into a `sqlx::QueryBuilder<'_, sqlx::Postgres>`, renumbering `$1, $2, ...` placeholders and reusing slots for repeated references.
//! - With `macros` (default), derive [`VerdictId`] on single-field tuple structs (`String`, `&'a str`, or `uuid::Uuid`) and [`VerdictRow`] on named-field structs for `GeneralClient::query_as` / [`postgres::GeneralClient::query_as`], or use [`verdict_id!`], [`verdict_fact!`], [`verdict_query!`], and (with `aot`) [`include_verdict!`].
//!
//! # Feature flags
//!
//! - `compiler` *(default)* — `.vd` frontend, Clause IR, `SqlPlan` planner, SQLite/PostgreSQL emitters, and dynamic clients (implies `aot`).
//! - `aot` *(default)* — compiler-free runtime: [`aot`] (`Error`, `Request`, `Column`, `TableMismatch`, `verify_tables`), [`postgres::Statement::append_fragment`], [`postgres::Pending`], and [`postgres::PgExecutor`].
//! - `macros` *(default)* — `#[derive(VerdictId)]`, `#[derive(VerdictRow)]`, [`verdict_id!`], [`verdict_fact!`], [`verdict_query!`], and (with `aot`) [`include_verdict!`].
//! - `sqlx-postgres` — [`postgres::PgExecutor`] for `sqlx::PgConnection`, `sqlx::Transaction`, and `sqlx::PgPool`, plus `VerdictQueryBuilderExt` and `verify_pg_tables`.
//! - `tokio-postgres` — [`postgres::PgExecutor`] for `tokio_postgres::Client` and `tokio_postgres::Transaction`.
//! - `deadpool` — enables `tokio-postgres` plus [`postgres::PgExecutor`] for `deadpool_postgres::Pool` and `deadpool_postgres::Transaction`.
//! - `rusqlite` / `sqlx-sqlite` — sync (`rusqlite`) or async (`sqlx`) SQLite execution and table verification.
//! - `uuid` — `uuid::Uuid` support in `IdentityRef::from_uuid`, [`verdict_id!`], and [`FromVerdictTerm`].
//! - `chrono`, `time`, `jiff` — [`ToVerdictTerm`] / [`FromVerdictTerm`] encoded as Unix epoch milliseconds (`Value::Int64`).
//!
//! Generated AOT clients return structured [`aot::Error`] values; dynamic `compiler` clients currently return `Result<_, String>`.
extern crate self as useverdict;
mod value;
pub use value::*;
#[cfg(feature = "macros")]
mod macros;
#[cfg(feature = "macros")]
pub use useverdict_macros::{VerdictId, VerdictRow};
#[cfg(feature = "aot")]
pub mod aot;
#[cfg(feature = "compiler")]
pub mod clause;
#[cfg(feature = "compiler")]
mod client;
#[cfg(feature = "compiler")]
mod emit;
#[cfg(feature = "aot")]
pub mod postgres;
#[cfg(feature = "sqlx-postgres")]
pub use postgres::VerdictQueryBuilderExt;
#[cfg(feature = "compiler")]
pub mod language;
#[cfg(feature = "compiler")]
pub mod plan;
#[cfg(feature = "aot")]
pub mod sqlite;
#[cfg(any(feature = "compiler", feature = "aot"))]
mod witness;
#[cfg(feature = "compiler")]
pub use client::*;
#[cfg(any(feature = "compiler", feature = "aot"))]
pub use witness::{ProofAssumption, ProofStep, ProofWitness};
#[cfg(feature = "compiler")]
mod root;
#[cfg(feature = "compiler")]
pub mod source;
#[cfg(feature = "aot")]
#[doc(hidden)]
pub mod sql_tokens;

#[cfg(feature = "compiler")]
mod compact;
#[cfg(feature = "compiler")]
#[doc(hidden)]
pub mod internal {
    pub use crate::compact::*;
    pub use crate::{clause, language, plan};
    /// Check whether authorization has a compatible grant before executing SQL.
    pub fn static_denial(
        program: &clause::Program,
        actor: &str,
        action: &str,
        resource: &str,
    ) -> bool {
        crate::plan::static_denial(program, actor, action, resource)
    }
    pub mod emit {
        pub use crate::emit::{bounded as emit_sqlite_bounded, emit, postgres};
    }
    pub use emit::emit_sqlite_bounded;
}
