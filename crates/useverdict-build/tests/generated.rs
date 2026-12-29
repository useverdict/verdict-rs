use std::{fs, process::Command};
use useverdict_build::{QueryConfig, generate_with_queries};

#[test]
fn compiler_free_sdk_preserves_request_scope_and_bindings() {
    let temp = tempfile::tempdir().unwrap();
    let root = temp.path();
    let runtime = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../useverdict");
    fs::write(
        root.join("Cargo.toml"),
        format!(
            r#"
        [package]
        name = "generated-sdk"
        version = "0.0.0"
        edition = "2024"
        [dependencies]
        useverdict = {{ path = {runtime:?}, default-features = false, features = ["aot"] }}
    "#
        ),
    )
    .unwrap();
    let policy = r#"
        @database("postgres");
        declare $tenant: Tenant;
        @context declare grant(User, Doc, Tenant);
        @table("docs", id: "text", owner: "text") @primary_key("id") declare owner(Doc, User);
        allow(u,"read",d) if grant(u,d,$tenant);
        allow(u,"own",d) if owner(d,u);
    "#;
    let source = generate_with_queries(
        policy,
        Default::default(),
        &[],
        &[QueryConfig {
            name: "OwnedDocs".into(),
            query: "owner(doc, user)".into(),
            inputs: vec!["user".into()],
            mode: "query".into(),
        }],
    )
    .unwrap();
    fs::create_dir(root.join("src")).unwrap();
    fs::write(root.join("src/verdict.rs"), source).unwrap();
    fs::write(
        root.join("src/main.rs"),
        include_str!("fixtures/generated_client.rs"),
    )
    .unwrap();
    let output = Command::new(env!("CARGO"))
        .current_dir(root)
        .env("CARGO_TARGET_DIR", root.join("target"))
        .args(["run", "--offline", "--quiet"])
        .output()
        .unwrap();
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
}
