# Verdict for Rust

Pure-Rust implementation of the [Verdict](https://useverdict.dev) logic-to-SQL compiler, build-time code generator, and embedded authorization runtime.

> **Status:** Early alpha (`0.1.0-alpha.0`). APIs may change before `1.0`. Requires Rust `1.85+` (edition `2024`).

For the `.vd` policy language, authorization concepts, schema mapping, and usage guides, see the [Verdict documentation](https://useverdict.dev).

## Features

- **Compiler-free production builds:** Disable default features and enable `aot` to strip the policy parser, planner, and SQL compiler at compile time, shipping only the lightweight execution runtime in production binaries.
- **Cargo-native `build.rs` code generation:** `useverdict-build` compiles PostgreSQL policies into typed Rust clients, entity newtypes, and in-memory test doubles automatically during `cargo build`—no Node.js runtime or external CLI required.
- **Build-time SQL expansion for `sqlx`:** Expands Verdict authorization calls directly inside `.sql` query files with static host-SQL safety lints before macro expansion, so `sqlx::query_file!` can type-check the generated SQL against PostgreSQL.
- **Borrow-safe async transactions:** Prepared authorization requests do not hold a database handle until awaited, allowing clean borrows of `&mut Transaction`, connections, or pools across `sqlx`, `tokio-postgres`, and `deadpool`.
- **PostgreSQL and SQLite in one crate:** Compile and run policies dynamically on PostgreSQL or SQLite (sync via `rusqlite` or async via `sqlx`), with optional `uuid`, `chrono`, `time`, and `jiff` type integrations and derive macros for typed identities and query rows.

## Support matrix

| Capability | PostgreSQL | SQLite |
| :--- | :--- | :--- |
| Dynamic `.vd` compilation and evaluation | Supported | Supported |
| Database drivers | `sqlx`, `tokio-postgres`, `deadpool` | `rusqlite` (sync), `sqlx` (async) |
| Build-time AOT typed clients & test doubles | Supported | Deferred |
| Inline `.sql` template expansion & host-SQL lints | Supported | Deferred |
| Composable SQL fragments | Supported | Supported |
| Schema verification | Supported | Supported |
| Grounded proof witnesses | Supported | Supported |
| Typed value conversions (`uuid`, `chrono`, `time`, `jiff`) | Supported | Supported |
| Policy authoring (`fmt`, `validate`, `test`, `lsp`) | [Verdict CLI](https://useverdict.dev) | [Verdict CLI](https://useverdict.dev) |

Correctness is verified continuously against the [Verdict conformance suite](https://github.com/useverdict/verdict-conformance).

## Crates

| Crate | Role |
| :--- | :--- |
| [`useverdict`](crates/useverdict) | Policy compiler, PostgreSQL and SQLite clients, SQL fragment composition, and compiler-free `aot` runtime. |
| [`useverdict-build`](crates/useverdict-build) | Build-dependency generator for typed AOT clients, test doubles, and PostgreSQL `.sql` template expansion. |
| [`useverdict-macros`](crates/useverdict-macros) | Derive macros for typed entity IDs and query rows (re-exported by `useverdict` by default). |

### Feature flags (`useverdict`)

- **Default:** `compiler`, `aot`, `macros`
- **PostgreSQL drivers:** `sqlx-postgres`, `tokio-postgres`, `deadpool`
- **SQLite drivers:** `rusqlite`, `sqlx-sqlite`
- **Value types:** `uuid`, `chrono`, `time`, `jiff`

## Verification

```sh
cargo fmt --all --check
cargo clippy --workspace --all-targets --all-features -- -D warnings
cargo test --workspace --all-features
```

Set `VERDICT_PG_TEST_URL` to a PostgreSQL 18 instance to run live PostgreSQL integration tests.

## License & community

- **License:** [Apache-2.0](LICENSE) — see [NOTICE](NOTICE) for copyright and trademark terms.
- **Contributing:** See [CONTRIBUTING.md](CONTRIBUTING.md).
- **Security:** Report vulnerabilities privately per [SECURITY.md](SECURITY.md).
- **Code of Conduct:** [CODE_OF_CONDUCT.md](CODE_OF_CONDUCT.md).
