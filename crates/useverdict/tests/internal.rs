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

#[cfg(feature = "rusqlite")]
#[test]
fn recursive_witness_is_shortest_and_independent_of_row_order() {
    let client = useverdict::GeneralClient::new(
        "edge(1,3); edge(1,2); edge(2,4); edge(3,4); edge(4,1);
         reach(x,y) if edge(x,y); reach(x,z) if reach(x,y) and edge(y,z);",
    )
    .unwrap();
    let db = rusqlite::Connection::open_in_memory().unwrap();
    let query = |end| {
        client
            .prepare(
                &Inputs::default().request(
                    "reach",
                    [1, end]
                        .map(|n| Argument::Bound(GroundTerm::Constant(Value::Int64(n))))
                        .to_vec(),
                    Mode::Proof,
                ),
            )
            .unwrap()
    };
    let stmt = query(4);
    let mut rows = stmt.execute(&db).unwrap();
    assert!(rows.len() > 1);
    let facts = stmt.witness(&rows).unwrap().unwrap();
    rows.reverse();
    assert_eq!(stmt.witness(&rows).unwrap().unwrap(), facts);
    assert_eq!(facts.len(), 4);
    assert_eq!(facts[0].terms[1], GroundTerm::Constant(Value::Int64(2)));
    assert!(query(5).execute(&db).unwrap().is_empty());
}

#[test]
fn recursive_variants_keep_native_columns() {
    let program = language::compile(
        r#"
        @database("sqlite");
        @table("users", id: "text") declare user(User);
        @table("documents", id: "text") declare document(Doc);
        reachable(x) if user(x);
        reachable(x) if document(x);
        reachable(x) if reachable(x);
        result(x) if reachable(x);
    "#,
    )
    .unwrap();
    let request = Inputs::default().request(
        "result",
        vec![Argument::Free("User".into())],
        Mode::Bindings,
    );
    let plan = plan::build(&program, &request, plan::DialectProfile::SQLITE).unwrap();
    let sql = emit::emit(&plan);
    assert!(sql.contains("users"), "{sql}");
    assert!(!sql.contains("documents") && !sql.contains("k0"), "{sql}");
    let request = Inputs::default().request(
        "result",
        vec![Argument::Free(String::new())],
        Mode::Bindings,
    );
    let plan = plan::build(&program, &request, plan::DialectProfile::SQLITE).unwrap();
    let sql = emit::emit(&plan);
    assert!(sql.contains("users") && sql.contains("documents"), "{sql}");
    assert!(!sql.contains(r#"("k0", "t0") AS"#), "{sql}");
}

#[test]
fn mapped_scalar_ranges() {
    for storage in ["bigint", "timestamptz:s", "timestamptz:ms"] {
        let program = language::compile(&format!(
            r#"@database("postgres"); @table("events", stamp: "{storage}") declare event(int);
            result(x) if event(x) and x != 10;"#
        ))
        .unwrap();
        let request =
            Inputs::default().request("result", vec![Argument::Free("int".into())], Mode::Bindings);
        let sql = emit::postgres(
            &plan::build(&program, &request, plan::DialectProfile::POSTGRES).unwrap(),
        );
        assert!(
            sql.contains(r#""stamp" < "#) && sql.contains(r#""stamp" > "#),
            "{sql}"
        );
        assert_eq!(sql.contains("to_timestamp("), storage != "bigint");
        #[cfg(feature = "sqlx-postgres")]
        if storage == "timestamptz:ms"
            && let Ok(url) = std::env::var("VERDICT_PG_TEST_URL")
        {
            use sqlx::Connection;
            tokio::runtime::Builder::new_current_thread()
                .enable_all()
                .build()
                .unwrap()
                .block_on(async {
                    let mut db = sqlx::PgConnection::connect(&url).await.unwrap();
                    sqlx::raw_sql(
                        "CREATE TEMP TABLE events(stamp timestamptz);
                    INSERT INTO events VALUES (to_timestamp(0.009999)), (to_timestamp(0.010)),
                    (to_timestamp(0.010999)), (to_timestamp(0.011)), (NULL)",
                    )
                    .execute(&mut db)
                    .await
                    .unwrap();
                    let mut rows = sqlx::query_scalar::<_, i64>(&sql)
                        .fetch_all(&mut db)
                        .await
                        .unwrap();
                    rows.sort();
                    assert_eq!(rows, [9, 11]);
                });
        }
    }
}

#[cfg(feature = "rusqlite")]
#[test]
fn outer_walk_contracts_pure_closure() {
    let program = language::compile(
        r#"
        @database("sqlite");
        @table("public.verdict_walk_0", child: "text", parent: "text") declare edge(Node, Node);
        link(a,b) if edge(a,b);
        link(a,c) if edge(a,b) and link(b,c);
        grant(Node:a);
        grant(x) if link(x,y) and grant(y);
    "#,
    )
    .unwrap();
    let request =
        Inputs::default().request("grant", vec![Argument::Free("Node".into())], Mode::Bindings);
    for profile in [plan::DialectProfile::SQLITE, plan::DialectProfile::POSTGRES] {
        let plan = plan::build(&program, &request, profile).unwrap();
        let sql = if profile == plan::DialectProfile::POSTGRES {
            emit::postgres(&plan)
        } else {
            emit::emit(&plan)
        };
        assert_eq!(sql.matches(r#""("t0") AS ("#).count(), 1, "{sql}");
        assert!(!sql.contains(r#""("t0", "t1") AS ("#), "{sql}");
        assert!(!sql.contains(r#""verdict_walk_0"("#), "{sql}");
        if profile == plan::DialectProfile::SQLITE {
            let db = rusqlite::Connection::open_in_memory().unwrap();
            db.execute_batch("CREATE TABLE [public.verdict_walk_0](child,parent); INSERT INTO [public.verdict_walk_0] VALUES ('b','a'),('c','b'),('a','c'),('d','e')").unwrap();
            let stmt = useverdict::sqlite::Statement {
                sql,
                params: plan.params,
                columns: plan.columns,
            };
            let rows = stmt.execute(&db).unwrap();
            assert_eq!(rows.len(), 3);
            for id in ["a", "b", "c"] {
                assert!(rows.contains(&vec![Value::String(id.into())]));
            }
        }
    }
}

#[test]
fn shared_mapped_inputs_are_inlineable() {
    let program = language::compile(
        r#"
        @table("verdict_rel_0", id: "text") declare doc(Doc);
        result(a) if doc(a) and doc(b) and doc(c);
    "#,
    )
    .unwrap();
    let request =
        Inputs::default().request("result", vec![Argument::Free("Doc".into())], Mode::Bindings);
    for profile in [plan::DialectProfile::SQLITE, plan::DialectProfile::POSTGRES] {
        let plan = plan::build(&program, &request, profile).unwrap();
        let sql = if profile == plan::DialectProfile::POSTGRES {
            emit::postgres(&plan)
        } else {
            emit::emit(&plan)
        };
        assert!(sql.starts_with("WITH \"verdict_rel_"), "{sql}");
        assert!(sql.contains(" AS NOT MATERIALIZED ("), "{sql}");
        assert!(sql.contains(r#"FROM "verdict_rel_0" AS "#), "{sql}");
    }
}

#[cfg(feature = "rusqlite")]
#[test]
fn bound_query_returns_one_empty_tuple_per_match() {
    let client = useverdict::GeneralClient::new(
        r#"
        @database("sqlite")
        @table("grants", actor: "text") declare grant(string);
        @table("owners", actor: "text") declare owner(string);
        access(x) if grant(x);
        access(x) if owner(x);
    "#,
    )
    .unwrap();
    let db = rusqlite::Connection::open_in_memory().unwrap();
    db.execute_batch(
        "CREATE TABLE grants(actor TEXT); CREATE TABLE owners(actor TEXT);
        INSERT INTO grants VALUES ('a'), ('a'); INSERT INTO owners VALUES ('a');",
    )
    .unwrap();
    for (actor, count) in [("a", 1), ("b", 0)] {
        let request = Inputs::default().request(
            "grant",
            vec![Argument::Bound(GroundTerm::Constant(Value::String(
                actor.into(),
            )))],
            Mode::Bindings,
        );
        let statement = client.prepare(&request).unwrap();
        let rows = statement.execute(&db).unwrap();
        assert_eq!(rows.len(), count);
        for row in rows {
            assert!(statement.decode(&row).unwrap().is_empty());
        }
    }
    let request = Inputs::default().request(
        "grant",
        vec![Argument::Free("string".into())],
        Mode::Bindings,
    );
    assert_eq!(
        client
            .prepare(&request)
            .unwrap()
            .execute(&db)
            .unwrap()
            .len(),
        2
    );
}
