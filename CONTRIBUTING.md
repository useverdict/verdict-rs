# Contributing to Verdict

Verdict is under active development. We're not actively seeking external contributors right now, but we'd like to hear from you.

For feedback, bug reports, or contribution ideas, email [hey@useverdict.dev](mailto:hey@useverdict.dev). Please get in touch before starting work or opening a pull request so we can agree on scope. For bugs, include what you expected, what happened, and a minimal reproduction.

Contributions are coordinated individually. We can't promise acceptance or a review timeline.

## AI-assisted contributions

You must understand, review, and verify anything you submit, including AI-assisted work. Be prepared to explain your changes and respond to feedback yourself. Please don't send unsolicited automated audits, bulk suggestions, or agent-generated pull requests.

## Agreed contributions

Use Rust 1.85 or later. Run `cargo fmt --all --check`, `cargo clippy --workspace --all-targets -- -D warnings`, and `cargo test --workspace` before submitting changes. Set `VERDICT_PG_TEST_URL` to a PostgreSQL 18 test instance for PostgreSQL integration tests.

Accepted contributions are licensed under the project's [Apache-2.0 license](LICENSE) (see Section 5, Submission of Contributions).
