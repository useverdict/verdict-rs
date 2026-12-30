#![cfg(feature = "compiler")]
use useverdict::{
    GroundTerm, Inputs, Value,
    internal::{
        plan::{Argument, Mode},
        *,
    },
};

#[test]
fn internal_compiler_and_limits() {
    let program = language::compile("ready();").unwrap();
    let request = Inputs::default().request("ready", vec![], Mode::Check);
    let plan = plan::build(&program, &request, plan::DialectProfile::SQLITE).unwrap();
    assert!(emit_sqlite_bounded(&plan, 1).is_err());
    assert!(emit_sqlite_bounded(&plan, 2).unwrap().contains("SELECT"));
}

#[test]
fn compact_tags_and_proofs() {
    let snapshot = IdentityCodecSnapshot::new(
        vec![IdentityAssignment {
            code: 16,
            type_name: "User".into(),
        }],
        17,
    );
    let store = StoreSnapshot::new(StoreSnapshotData {
        encoding: TermEncoding::CompactV1,
        allocation_version: 1,
        identity_codec: snapshot,
        tables: vec![PredicateTable {
            predicate: PredicateKey {
                name: "member".into(),
                arity: 1,
            },
            table: "members".into(),
            fact_id_column: "id".into(),
            fixed_column: "fixed".into(),
            terms: vec![TermColumns {
                type_code: "type_code".into(),
                value: "payload".into(),
            }],
        }],
        capabilities: Default::default(),
        compatibility_identity: String::new(),
        schema_revision: String::new(),
        visibility: SnapshotVisibility::Committed,
    });
    let program = language::compile("declare member(User);").unwrap();
    let request =
        Inputs::default().request("member", vec![Argument::Free("".into())], Mode::Bindings);
    let (plan, codec) = plan::build_split(&program, &request, &store).unwrap();
    let sql = emit_sqlite_bounded(&plan, 500).unwrap();
    assert!(sql.contains("type_code"));
    assert!(!sql.contains("verdict_identity_types"));
    let expected = GroundTerm::Identity {
        type_name: "User".into(),
        id: "a".into(),
    };
    let raw = vec![Value::Int64(16), Value::String("a".into())];
    assert_eq!(
        codec.decode_row(&[String::new()], &raw).unwrap(),
        std::slice::from_ref(&expected)
    );
    #[cfg(feature = "rusqlite")]
    {
        let db = rusqlite::Connection::open_in_memory().unwrap();
        db.execute_batch("CREATE TABLE members(type_code INTEGER,payload TEXT); INSERT INTO members VALUES(16,'a')").unwrap();
        let stmt = useverdict::sqlite::Statement {
            sql,
            params: plan.params,
            columns: plan.columns,
        };
        assert_eq!(
            stmt.execute(&db).unwrap(),
            [vec![Value::String("a".into())]]
        );
        let request = Inputs::default().request(
            "member",
            vec![Argument::Bound(expected.clone())],
            Mode::Proof,
        );
        let (plan, codec) = plan::build_split(&program, &request, &store).unwrap();
        let stmt = useverdict::sqlite::Statement {
            sql: emit::emit(&plan),
            params: plan.params,
            columns: plan.columns,
        };
        let proof = codec.witness(&stmt.execute(&db).unwrap()).unwrap().unwrap();
        assert_eq!(proof[0].terms, [expected]);
    }
}

#[cfg(feature = "rusqlite")]
#[test]
fn transitive_closure_and_alias() {
    for step in [
        "reach(x,y) and reach(y,z)",
        "eq(y,alias) and reach(x,y) and reach(alias,z)",
    ] {
        let client=useverdict::GeneralClient::new(&format!("reach(Node:a,Node:b); reach(Node:b,Node:c); reach(Node:c,Node:d); reach(x,z) if {step};")).unwrap();
        let req = Inputs::default().request(
            "reach",
            vec![
                Argument::Bound(GroundTerm::Identity {
                    type_name: "Node".into(),
                    id: "a".into(),
                }),
                Argument::Bound(GroundTerm::Identity {
                    type_name: "Node".into(),
                    id: "d".into(),
                }),
            ],
            Mode::Check,
        );
        let stmt = client.prepare(&req).unwrap();
        assert_eq!(
            stmt.execute(&rusqlite::Connection::open_in_memory().unwrap())
                .unwrap(),
            [vec![Value::Int64(1)]]
        );
    }
    let program = language::compile("p(1); p(x) if p(x) and p(y);").unwrap();
    let req = Inputs::default().request("p", vec![Argument::Free("int".into())], Mode::Bindings);
    assert_eq!(
        plan::build(&program, &req, plan::DialectProfile::SQLITE).unwrap_err(),
        "nonlinear-recursion"
    );
}

#[cfg(feature = "rusqlite")]
#[test]
fn identity_order_and_filtered_authorization_proof() {
    let db = rusqlite::Connection::open_in_memory().unwrap();
    let client = useverdict::GeneralClient::new(
        r#"item(User:a); item(User:b); ordered(x) if item(x) and item(y) and x < y;
    role("c"); allow(User:a,"read",Doc:d) if (x = "a" or x = "b") and role(x);
    allow(User:a,"read",Doc:d) if (x = "c" or x = "d") and role(x);"#,
    )
    .unwrap();
    let req = Inputs::default().request("ordered", vec![Argument::Free("".into())], Mode::Bindings);
    assert!(
        client
            .prepare(&req)
            .unwrap()
            .execute(&db)
            .unwrap()
            .is_empty()
    );
    let req = Inputs::default().request(
        "authorize",
        vec![
            Argument::Bound(GroundTerm::Identity {
                type_name: "User".into(),
                id: "a".into(),
            }),
            Argument::Bound(GroundTerm::Constant(Value::String("read".into()))),
            Argument::Bound(GroundTerm::Identity {
                type_name: "Doc".into(),
                id: "d".into(),
            }),
        ],
        Mode::Proof,
    );
    let stmt = client.prepare(&req).unwrap();
    let proof = stmt.witness(&stmt.execute(&db).unwrap()).unwrap().unwrap();
    assert_eq!(
        proof[0].terms,
        [GroundTerm::Constant(Value::String("c".into()))]
    );
    assert_eq!(proof.last().unwrap().name, "allow");
}

#[test]
fn unified_codes_include_static_outputs_and_context_types() {
    let program = language::compile("item(Document:a); flag(true);").unwrap();
    let snapshot = IdentityCodecSnapshot::new(vec![], 16);
    let mut req = Inputs::default().request(
        "item",
        vec![Argument::Free("Document".into())],
        Mode::Bindings,
    );
    req.context.push((
        "extra".into(),
        vec![GroundTerm::Identity {
            type_name: "User".into(),
            id: "a".into(),
        }],
    ));
    let (plan, codec) =
        plan::build_unified(&program, &req, plan::DialectProfile::SQLITE, &snapshot).unwrap();
    assert_eq!(plan.columns, ["Document"]);
    assert_eq!(codec.identity_code("Document").unwrap(), 16);
    assert_eq!(codec.identity_code("User").unwrap(), 17);
    assert_eq!(codec.type_code("string").unwrap(), 1);
    assert_eq!(codec.type_code("boolean").unwrap(), 2);
    assert_eq!(codec.type_code("int").unwrap(), 3);
    let req =
        Inputs::default().request("flag", vec![Argument::Free("bool".into())], Mode::Bindings);
    let (plan, _) =
        plan::build_unified(&program, &req, plan::DialectProfile::SQLITE, &snapshot).unwrap();
    assert_eq!(plan.columns, ["boolean"]);
}

#[cfg(feature = "rusqlite")]
#[test]
fn derived_seeds_and_declared_edges_survive_linearization() {
    let client=useverdict::GeneralClient::new("declare reach(Node,Node); start(Node:a,Node:b); reach(x,y) if start(x,y); reach(x,z) if reach(x,y) and reach(y,z);").unwrap();
    let db = rusqlite::Connection::open_in_memory().unwrap();
    let node = |id: &str| GroundTerm::Identity {
        type_name: "Node".into(),
        id: id.into(),
    };
    useverdict::sqlite::SqliteSplitFactStore::create(&db)
        .unwrap()
        .insert(&useverdict::Fact {
            name: "reach".into(),
            terms: vec![node("b"), node("c")],
        })
        .unwrap();
    let req = Inputs::default().request(
        "reach",
        vec![Argument::Bound(node("a")), Argument::Bound(node("c"))],
        Mode::Check,
    );
    assert_eq!(
        client.prepare(&req).unwrap().execute(&db).unwrap(),
        [vec![Value::Int64(1)]]
    );
}

#[test]
fn mixed_recursion_is_not_a_pure_closure() {
    let program =
        language::compile("r(1,2); r(x,z) if r(x,y) and r(y,z); r(x,z) if r(z,x);").unwrap();
    let req = Inputs::default().request("r", vec![Argument::Free("int".into()); 2], Mode::Bindings);
    assert_eq!(
        plan::build(&program, &req, plan::DialectProfile::SQLITE).unwrap_err(),
        "nonlinear-recursion"
    );
}

#[cfg(feature = "rusqlite")]
#[test]
fn mutual_recursion_with_nullary_member() {
    let program =
        language::compile("ready(); active(1) if ready(); ready() if active(1);").unwrap();
    let req =
        Inputs::default().request("active", vec![Argument::Free("int".into())], Mode::Bindings);
    let plan = plan::build(&program, &req, plan::DialectProfile::SQLITE).unwrap();
    let stmt = useverdict::sqlite::Statement {
        sql: emit::emit(&plan),
        params: plan.params,
        columns: plan.columns,
    };
    assert_eq!(
        stmt.execute(&rusqlite::Connection::open_in_memory().unwrap())
            .unwrap(),
        [vec![Value::Int64(1)]]
    );
    let pg = plan::build(&program, &req, plan::DialectProfile::POSTGRES).unwrap();
    assert!(emit::postgres(&pg).contains("LATERAL"));
}
