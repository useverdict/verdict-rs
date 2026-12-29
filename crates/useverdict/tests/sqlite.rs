#![cfg(all(feature = "compiler", feature = "rusqlite", feature = "macros"))]
use rusqlite::Connection;
use useverdict::{sqlite::SqliteSplitFactStore, *};

fn actor() -> GroundTerm {
    GroundTerm::Identity {
        type_name: "User".into(),
        id: "u".into(),
    }
}
fn column() -> Column<'static> {
    Column {
        alias: "V2",
        name: "t2_value",
        ty: "Doc",
    }
}

#[test]
fn host_collation_and_alias_cannot_expand_grants() {
    let client = AuthorizationClient::new(r#"allow(User:u, "read", Doc:A);"#).unwrap();
    let db = Connection::open_in_memory().unwrap();
    db.execute_batch("CREATE TABLE docs(t2_value TEXT COLLATE NOCASE); INSERT INTO docs VALUES ('A'), ('a'), ('B');").unwrap();
    for correlated in [false, true] {
        let mut stmt = client
            .sql()
            .is_authorized(actor(), "read", column(), &Inputs::default(), correlated)
            .unwrap();
        stmt.sql = format!("SELECT t2_value FROM docs V2 WHERE {}", stmt.sql);
        assert_eq!(
            stmt.execute(&db).unwrap(),
            vec![vec![Value::String("A".into())]]
        );
    }
}
#[test]
fn empty_filter_returns_no_rows() {
    let client = AuthorizationClient::new(r#"allow(User:u, "read", Doc:A);"#).unwrap();
    let db = Connection::open_in_memory().unwrap();
    let stmt = client
        .filter(actor(), "read", "Doc", vec![], &Inputs::default())
        .unwrap();
    assert!(stmt.execute(&db).unwrap().is_empty());
}
#[test]
fn repeated_variable_matches_only_equal_terms() {
    let client = GeneralClient::new(r#"pair("a", "b"); pair("a", "a");"#).unwrap();
    let db = Connection::open_in_memory().unwrap();
    let rows: Vec<String> = client
        .query_as(&db, &verdict_query!(pair(?x, ?x)), &Inputs::default())
        .unwrap();
    assert_eq!(rows, ["a"]);
}
#[test]
fn declared_grants_allow_dynamic_actions() {
    let client = AuthorizationClient::new("declare allow(User, string, Doc);").unwrap();
    let db = Connection::open_in_memory().unwrap();
    SqliteSplitFactStore::create(&db)
        .unwrap()
        .insert(&verdict_fact!(allow(User:"u","read",Doc:"A")))
        .unwrap();
    for (action, expected) in [("read", 1), ("write", 0)] {
        let stmt = client
            .authorize(
                actor(),
                action,
                verdict_fact!(doc(Doc:"A")).terms.remove(0),
                &Inputs::default(),
            )
            .unwrap();
        assert_eq!(
            stmt.execute(&db).unwrap(),
            vec![vec![Value::Int64(expected)]]
        );
    }
}
#[test]
fn paired_typed_actor_matches_outer_row() {
    let client = AuthorizationClient::new(
        r#"allow(u:User,"read",Doc:a) if enabled(Doc:a); enabled(Doc:a);"#,
    )
    .unwrap();
    let db = Connection::open_in_memory().unwrap();
    let mut stmt = client
        .sql()
        .paired(
            Column {
                alias: "V2",
                name: "actor",
                ty: "User",
            },
            "read",
            column(),
            &Inputs::default(),
            None,
        )
        .unwrap();
    stmt.sql = format!(
        "SELECT {} FROM (SELECT 'u' AS actor, 'a' AS t2_value) V2",
        stmt.sql
    );
    assert_eq!(stmt.execute(&db).unwrap(), vec![vec![Value::Int64(1)]]);
}
#[test]
fn primitive_preserves_scalar_tags() {
    let client = GeneralClient::new(r#"p("a"); p(1); p(User:b);"#).unwrap();
    let db = Connection::open_in_memory().unwrap();
    let query = Query::new(
        Predicate {
            name: "p".into(),
            terms: vec![Term::Variable {
                name: "x".into(),
                qualifier: Some("primitive".into()),
            }],
        },
        vec!["x".into()],
    );
    let rows: Vec<Value> = client.query_as(&db, &query, &Inputs::default()).unwrap();
    assert_eq!(rows, vec![Value::String("a".into()), Value::Int64(1)]);
}
#[test]
fn paired_fragments_compose_after_occupied_slots() {
    let client = AuthorizationClient::new(
        r#"declare $tenant: User; allow(u, "read", Doc:a) if u = $tenant;"#,
    )
    .unwrap();
    let db = Connection::open_in_memory().unwrap();
    let mut inputs = Inputs::default();
    inputs.globals.insert("tenant".into(), actor());
    let actor_column = Column {
        alias: "V2",
        name: "actor",
        ty: "User",
    };
    let first = client
        .sql()
        .paired(actor_column, "read", column(), &inputs, None)
        .unwrap();
    inputs.globals.insert(
        "tenant".into(),
        GroundTerm::Identity {
            type_name: "User".into(),
            id: "v".into(),
        },
    );
    let second = client
        .sql()
        .paired_at(
            actor_column,
            "read",
            column(),
            &inputs,
            None,
            first.params.len(),
        )
        .unwrap();
    let stmt = sqlite::Statement {
        sql: format!(
            "SELECT {}, {} FROM (SELECT 'u' AS actor, 'a' AS t2_value) V2",
            first.sql, second.sql
        ),
        params: first.params.into_iter().chain(second.params).collect(),
        columns: vec![],
    };
    assert_eq!(
        stmt.execute(&db).unwrap(),
        vec![vec![Value::Int64(1), Value::Int64(0)]]
    );
}

#[test]
fn root_table_reads_the_qualified_host_row() {
    let client = AuthorizationClient::new(
        r#"@database("sqlite")
        @table("docs", id: "text", owner: "text") @primary_key("id") declare owner(Doc, User);
        allow(u, "read", d) if owner(d,u);"#,
    )
    .unwrap();
    let db = Connection::open_in_memory().unwrap();
    db.execute_batch("CREATE TABLE docs(id TEXT PRIMARY KEY, owner TEXT); INSERT INTO docs VALUES ('a','u'), ('b','v');").unwrap();
    let mut stmt = client
        .sql()
        .with_table(
            actor(),
            "read",
            Column {
                alias: "d",
                name: "id",
                ty: "Doc",
            },
            "docs",
            &Inputs::default(),
        )
        .unwrap();
    assert!(!stmt.sql.contains("FROM \"docs\""));
    stmt.sql = format!("SELECT id FROM docs d WHERE {}", stmt.sql);
    assert_eq!(
        stmt.execute(&db).unwrap(),
        vec![vec![Value::String("a".into())]]
    );
}

#[cfg(feature = "sqlx-sqlite")]
#[tokio::test]
async fn sqlx_executes_mapped_query_and_rebinds_parameters() {
    use sqlx::Connection;
    let mut db = sqlx::SqliteConnection::connect("sqlite::memory:")
        .await
        .unwrap();
    sqlx::query("CREATE TABLE grants(actor TEXT, resource TEXT)")
        .execute(&mut db)
        .await
        .unwrap();
    sqlx::query("INSERT INTO grants VALUES ('u','a')")
        .execute(&mut db)
        .await
        .unwrap();
    let client = AuthorizationClient::new(
        r#"@database("sqlite")
        @table("grants", actor: "text", resource: "text") declare grant(User, Doc);
        allow(u, "read", d) if grant(u,d);"#,
    )
    .unwrap();
    client.general().verify_tables_async(&mut db).await.unwrap();
    let mut sql = None;
    for (id, expected) in [("a", 1), ("b", 0)] {
        let stmt = client
            .authorize(
                actor(),
                "read",
                GroundTerm::Identity {
                    type_name: "Doc".into(),
                    id: id.into(),
                },
                &Inputs::default(),
            )
            .unwrap();
        if let Some(previous) = &sql {
            assert_eq!(previous, &stmt.sql);
        }
        assert_eq!(
            stmt.execute_async(&mut db).await.unwrap(),
            vec![vec![Value::Int64(expected)]]
        );
        sql = Some(stmt.sql);
    }
}
