#![cfg(feature = "compiler")]
use useverdict::plan::{Argument, Mode};
use useverdict::*;

const SELF_JOIN: &str = r#"
@table("doc_org", c0:"text", c1:"text") declare doc_org(Document, Org);
@data_invariant single: assume o = t if doc_org(d,o) and doc_org(d,t);
visible(d) if doc_org(d,o) and doc_org(d,t);
"#;

#[test]
fn functional_dependency_collapses_self_join() {
    for dialect in ["postgres", "sqlite"] {
        let source = format!("@database(\"{dialect}\");{SELF_JOIN}");
        let client = GeneralClient::new(&source).unwrap();
        let request = Inputs::default().request(
            "visible",
            vec![Argument::Bound(
                Identity::new("Document", "a").to_verdict_term(),
            )],
            Mode::Check,
        );
        let statement = client.prepare(&request).unwrap();
        assert_eq!(
            statement.sql.matches("\"doc_org\"").count(),
            1,
            "{}",
            statement.sql
        );
        assert_eq!(statement.params.len(), 1);
    }
}

const TENANT: &str = r#"
@table("doc_org", c0:"text", c1:"text") declare doc_org(Document, Org);
@context declare rls_tenant(Org);
@data_invariant tenant: assume o = t if doc_org(d,o) and rls_tenant(t);
visible(d) if doc_org(d,o) and rls_tenant(o);
"#;

fn tenant(ids: &[&str]) -> Inputs {
    Inputs {
        context: ids
            .iter()
            .map(|id| Fact {
                name: "rls_tenant".into(),
                terms: vec![Identity::new("Org", *id).to_verdict_term()],
            })
            .collect(),
        ..Default::default()
    }
}

fn lookup(client: &GeneralClient, inputs: &Inputs) -> Result<sqlite::Statement, String> {
    client.prepare(&inputs.request(
        "visible",
        vec![Argument::Bound(
            Identity::new("Document", "a").to_verdict_term(),
        )],
        Mode::Check,
    ))
}

#[test]
fn context_modes_and_cardinality() {
    let client = GeneralClient::postgres(TENANT).unwrap();
    for ids in [&[][..], &["one"], &["one", "two"], &[], &["three"]] {
        let stmt = lookup(&client, &tenant(ids)).unwrap();
        assert_eq!(stmt.sql.contains("unnest"), ids.is_empty(), "{}", stmt.sql);
    }
    let present = client
        .clone()
        .with_context_modes([("rls_tenant", ContextMode::Present)])
        .unwrap();
    let request = tenant(&[]).request(
        "visible",
        vec![Argument::Bound(
            Identity::new("Document", "a").to_verdict_term(),
        )],
        Mode::Check,
    );
    let warm = present.prepare_template(&request).unwrap();
    assert!(!warm.sql.contains("unnest"));
    assert!(std::sync::Arc::ptr_eq(
        &warm,
        &present
            .prepare_template(&tenant(&["one"]).request(
                "visible",
                request.args.clone(),
                Mode::Check
            ))
            .unwrap()
    ));
    assert!(client.audit_invariant_template("tenant").is_err());
    assert!(
        present
            .audit_invariant_template("tenant")
            .unwrap()
            .sql
            .contains("unnest")
    );
    assert!(lookup(&present, &tenant(&[])).is_err());
    assert!(
        !lookup(&present, &tenant(&["one"]))
            .unwrap()
            .sql
            .contains("unnest")
    );
    let absent = client
        .clone()
        .with_context_modes([("rls_tenant/1", ContextMode::Absent)])
        .unwrap();
    assert!(lookup(&absent, &tenant(&["one"])).is_err());
    assert!(
        !lookup(&absent, &tenant(&[]))
            .unwrap()
            .sql
            .contains("unnest")
    );
    assert!(
        client
            .clone()
            .with_context_modes([
                ("rls_tenant", ContextMode::Absent),
                ("rls_tenant/1", ContextMode::Present)
            ])
            .is_err()
    );
    assert!(
        client
            .with_context_modes([("doc_org", ContextMode::Present)])
            .is_err()
    );
}

#[test]
fn typed_context_overloads_do_not_share_bindings() {
    let client = GeneralClient::postgres(
        r#"
    @context declare member(User);
    @context declare member(Org);
    visible(x:User) if member(x);
    "#,
    )
    .unwrap();
    let inputs = Inputs {
        context: vec![
            Fact {
                name: "member".into(),
                terms: vec![Identity::new("Org", "org").to_verdict_term()],
            },
            Fact {
                name: "member".into(),
                terms: vec![Identity::new("User", "user").to_verdict_term()],
            },
        ],
        ..Default::default()
    };
    let stmt = client
        .prepare(&inputs.request(
            "visible",
            vec![Argument::Free("User".into())],
            Mode::Bindings,
        ))
        .unwrap();
    assert_eq!(
        stmt.params,
        vec![Value::Array(vec![Value::String("user".into())])],
        "{}",
        stmt.sql
    );
}

#[test]
fn audit_mixed_uuid_and_text() {
    let client = GeneralClient::postgres(
        r#"
    @table("ids", id:"uuid") declare native_id(User);
    @table("names", id:"text") declare text_id(User);
    @data_invariant same: assume x = y if native_id(x) and text_id(y);
    "#,
    )
    .unwrap();
    let stmt = client.audit_invariant("same", &Inputs::default()).unwrap();
    assert!(
        stmt.sql.contains("AS TEXT") && stmt.sql.contains("<>") && stmt.sql.contains("LIMIT 1"),
        "{}",
        stmt.sql
    );
    assert!(
        client
            .audit_invariant("missing", &Inputs::default())
            .is_err()
    );
}

#[cfg(feature = "rusqlite")]
#[test]
fn audit_reads_unoptimized_rows_and_prove_cites_assumption() {
    let db = rusqlite::Connection::open_in_memory().unwrap();
    db.execute_batch("CREATE TABLE grant_row(id text); CREATE TABLE role_row(id text); INSERT INTO grant_row VALUES ('a');").unwrap();
    let client = GeneralClient::new(
        r#"
    @database("sqlite");
    @table("grant_row",id:"text") declare granted(User);
    @table("role_row",id:"text") declare role(User);
    @data_invariant("Every grant has a role") required: assume role(x) if granted(x);
    eligible(x) if granted(x) and role(x);
    "#,
    )
    .unwrap();
    let inputs = Inputs::default();
    let audit = client.audit_invariant("required", &inputs).unwrap();
    assert_eq!(audit.execute(&db).unwrap().len(), 1);
    db.execute_batch("INSERT INTO role_row VALUES ('a')")
        .unwrap();
    assert!(audit.execute(&db).unwrap().is_empty());
    let stmt = client
        .prove(
            &Fact {
                name: "eligible".into(),
                terms: vec![Identity::new("User", "a").to_verdict_term()],
            },
            &inputs,
        )
        .unwrap();
    assert!(!stmt.sql.contains("role_row"));
    let witness = stmt
        .proof_witness(&stmt.execute(&db).unwrap())
        .unwrap()
        .unwrap();
    assert_eq!(witness.assumptions[0].id, "required");
    assert_eq!(witness.steps[1].fact.name, "role");
    assert_eq!(witness.steps[1].assumed_by.as_deref(), Some("required"));
}

fn snapshots(dialect: &str) -> String {
    let mut output = String::new();
    let mut record = |name: &str, stmt: sqlite::Statement| {
        output.push_str(&format!(
            "-- {name} | params: {}\n{}\n\n",
            stmt.params.len(),
            stmt.sql
        ));
    };
    let compile =
        |source: &str| GeneralClient::new(&format!("@database(\"{dialect}\");{source}")).unwrap();
    let empty = Inputs::default();
    record("self-join", lookup(&compile(SELF_JOIN), &empty).unwrap());
    for (name, extra) in [
        ("deny", ""),
        ("partial", r#"allow(u,"read",Document:"a") if guest(u);"#),
    ] {
        let client = compile(&format!(
            r#"
        @table("admin",c0:"text") declare admin(User);
        @table("guest",c0:"text") declare guest(User);
        @table("contractor",c0:"text") declare contractor(User);
        @data_invariant assume not (admin(u) and contractor(u));
        allow(u,"read",Document:"a") if admin(u);
        deny(u,"read",Document:"a") if contractor(u);
        {extra}
        "#
        ));
        let req = empty.request(
            "authorize",
            vec![
                Argument::Bound(Identity::new("User", "a").to_verdict_term()),
                Argument::Bound(GroundTerm::Constant(Value::String("read".into()))),
                Argument::Free("Document".into()),
            ],
            Mode::Bindings,
        );
        record(name, client.prepare(&req).unwrap());
    }
    let client = compile(
        r#"
    @table("admin",c0:"text") declare admin(User);
    @table("member",c0:"text") declare member(User);
    @data_invariant assume member(u) if admin(u);
    eligible(u) if admin(u) and member(u);
    eligible(u) if member(u);
    "#,
    );
    record(
        "implication",
        client
            .prepare(&empty.request(
                "eligible",
                vec![Argument::Bound(
                    Identity::new("User", "a").to_verdict_term(),
                )],
                Mode::Check,
            ))
            .unwrap(),
    );
    let client = compile(TENANT);
    record("present", lookup(&client, &tenant(&["one"])).unwrap());
    record("absent", lookup(&client, &empty).unwrap());
    for (name, key, inv) in [
        (
            "distinct-elide",
            r#"@primary_key("c0")"#,
            "@data_invariant assume a = b if link(a,d) and link(b,d);",
        ),
        (
            "duplicate-rows",
            "",
            "@data_invariant assume a = b if link(a,d) and link(b,d);",
        ),
        ("undetermined-key", r#"@primary_key("c0")"#, ""),
    ] {
        let client = compile(&format!(
            r#"
        @table("document",c0:"text") @primary_key("c0") declare document(Document);
        @table("link",c0:"text",c1:"text") {key} declare link(User,Document);
        {inv}
        visible(d) if document(d) and link(l,d);
        "#
        ));
        record(
            name,
            client
                .prepare(&empty.request(
                    "visible",
                    vec![Argument::Free("Document".into())],
                    Mode::Bindings,
                ))
                .unwrap(),
        );
    }
    output.pop();
    output
}

#[test]
fn data_invariant_sql() {
    assert_eq!(
        snapshots("postgres"),
        include_str!("snapshots/pg/data-invariants.sql")
    );
    assert_eq!(
        snapshots("sqlite"),
        include_str!("snapshots/sqlite/data-invariants.sql")
    );
}

#[cfg(feature = "rusqlite")]
#[test]
fn mutual_subsumption_preserves_one_eligible_rule() {
    let db = rusqlite::Connection::open_in_memory().unwrap();
    db.execute_batch(
        "
        CREATE TABLE p(id text);
        CREATE TABLE q(id text);
        INSERT INTO p VALUES ('alice');
        INSERT INTO q VALUES ('alice');
    ",
    )
    .unwrap();
    let client = GeneralClient::new(
        r#"
        @database("sqlite");
        @table("p", id:"text") declare p(User);
        @table("q", id:"text") declare q(User);
        @data_invariant assume q(x) if p(x);
        @data_invariant assume p(x) if q(x);
        eligible(x) if p(x);
        eligible(x) if q(x);
    "#,
    )
    .unwrap();
    let request = Inputs::default().request(
        "eligible",
        vec![Argument::Free("User".into())],
        Mode::Bindings,
    );
    let statement = client.prepare(&request).unwrap();
    let rows = statement.execute(&db).unwrap();
    assert_eq!(
        rows,
        vec![vec![Value::String("alice".into())]],
        "{}",
        statement.sql
    );
    assert_eq!(
        statement.sql.matches("\"p\"").count() + statement.sql.matches("\"q\"").count(),
        1,
        "{}",
        statement.sql
    );
}
