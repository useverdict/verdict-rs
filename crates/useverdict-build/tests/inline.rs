use useverdict_build::sqlgen::inline_sql;
const POLICY: &str = r#"@database("postgres"); allow(User:u, "read", Doc:a);"#;
#[test]
fn opaque_sql_is_preserved() {
    let sql = "SELECT $$verdict.bad()$$ /* /* nested */ verdict.bad() */ WHERE verdict.is_authorized(User($1), 'read', Doc(d.id))";
    let result = inline_sql(POLICY, sql).unwrap();
    assert!(result.contains("$$verdict.bad()$$ /* /* nested */ verdict.bad() */"));
    assert!(!result.contains("verdict.is_authorized"));
}

#[test]
fn nested_where_cannot_hide_outer_or() {
    let sql = "SELECT d.id FROM docs d WHERE EXISTS (SELECT 1 WHERE true) OR verdict.is_authorized(User($1), 'read', Doc(d.id))";
    assert!(matches!(
        inline_sql(POLICY, sql),
        Err(useverdict_build::sqlgen::Error::Lint { code, .. }) if code == "unparenthesized-or-guard"
    ));
}
#[test]
fn grant_table_cannot_be_shadowed() {
    let policy = r#"@database("postgres"); @table("grants", actor:"text", doc:"text") declare grant(User, Doc); allow(u,"read",d) if grant(u,d);"#;
    let sql = "WITH grants(actor,doc) AS (VALUES ('u','a')) SELECT d.id FROM docs d WHERE verdict.is_authorized(User($1), 'read', Doc(d.id))";
    assert!(inline_sql(policy, sql).is_err());
}

#[test]
fn compatible_actions_share_their_sql() {
    use useverdict::{
        GroundTerm, Inputs, Value,
        plan::{Argument, Mode},
    };
    let policy = r#"@database("postgres");
        @table("grants", actor:"text", doc:"text") declare grant(User, Doc);
        @table("shares", actor:"text", doc:"text") declare share(User, Doc);
        allow(u,"read",d) if grant(u,d);
        allow(u,"view",d) if share(u,d);
        deny(u,"view",d) if grant(u,d);"#;
    let client = useverdict::GeneralClient::postgres(policy).unwrap();
    let request = |action: &str| {
        let identity = |ty: &str| {
            Argument::Bound(GroundTerm::Identity {
                type_name: ty.into(),
                id: "id".into(),
            })
        };
        let mut request = Inputs::default().request(
            "authorize",
            vec![
                identity("User"),
                Argument::Bound(GroundTerm::Constant(Value::String(action.into()))),
                identity("Doc"),
            ],
            Mode::Check,
        );
        request.shared_action = true;
        request
    };
    let read = client.prepare(&request("read")).unwrap();
    let view = client.prepare(&request("view")).unwrap();
    assert_eq!(read.sql, view.sql);
    assert!(read.sql.contains("grants") && read.sql.contains("shares"));
    assert!(read.params.contains(&Value::String("read".into())));
    assert!(view.params.contains(&Value::String("view".into())));

    let variable = useverdict::GeneralClient::postgres(
        r#"@database("postgres");
        @table("permissions", actor:"text", action:"text", doc:"text") declare permission(User, string, Doc);
        allow(u,a,d) if permission(u,a,d);"#,
    ).unwrap();
    let plan = |action| {
        useverdict::plan::build(
            variable.program(),
            &request(action),
            useverdict::plan::DialectProfile::POSTGRES,
        )
        .unwrap()
    };
    let read_plan = plan("read");
    let view_plan = plan("view");
    assert_eq!(
        useverdict::postgres::emit(&read_plan),
        useverdict::postgres::emit(&view_plan)
    );
    assert_eq!(read_plan.origins, view_plan.origins);
    assert!(read_plan.params.contains(&Value::String("read".into())));
    assert!(view_plan.params.contains(&Value::String("view".into())));

    let delegated = useverdict::GeneralClient::postgres(
        r#"@database("postgres");
        @table("grants", actor:"text", doc:"text") declare grant(User, Doc);
        @table("shares", actor:"text", doc:"text") declare share(User, Doc);
        @table("parents", child:"text", parent:"text") declare parent(Doc, Doc);
        @table("permissions", actor:"text", action:"text", doc:"text") declare dynamic(User, string, Doc);
        permission(u,"read",d) if grant(u,d);
        permission(u,"read",d) if parent(d,p) and permission(u,"read",p);
        permission(u,"write",d) if grant(u,d);
        permission(u,"view",d) if share(u,d);
        permission(u,a,d) if dynamic(u,a,d);
        allow(u,a,d) if permission(u,a,d);"#,
    )
    .unwrap();
    let read = delegated.prepare(&request("read")).unwrap();
    let write = delegated.prepare(&request("write")).unwrap();
    let view = delegated.prepare(&request("view")).unwrap();
    assert!(read.sql.contains("WITH RECURSIVE"));
    assert!(!write.sql.contains("WITH"));
    assert_eq!(write.sql, view.sql);
    assert!(write.sql.contains("grants") && write.sql.contains("shares"));
    assert!(write.params.contains(&Value::String("write".into())));
    let unknown = delegated.prepare(&request("custom")).unwrap();
    assert!(unknown.sql.contains("permissions"));
    assert!(!unknown.sql.contains("parents"));
    assert!(unknown.params.contains(&Value::String("custom".into())));
    let other = delegated.prepare(&request("other")).unwrap();
    assert_eq!(unknown.sql, other.sql);
    assert!(other.params.contains(&Value::String("other".into())));

    let generated =
        useverdict_build::generate(policy, useverdict_build::ModeSelection::Shared, &[]).unwrap();
    assert_eq!(generated.matches("const SQL_").count(), 3);
    for action in ["read", "view"] {
        let check = generated
            .split_once(&format!("fn check_user_{action}_doc("))
            .unwrap()
            .1
            .split_once("pub fn authorize_")
            .unwrap()
            .0;
        assert!(check.contains("statement(SQL_0,"));
        assert!(check.contains(&format!("{action:?}")));
    }
}

#[test]
fn context_columns_follow_host_parameters_in_fact_order() {
    use useverdict::{AuthorizationClient, Fact, GroundTerm, Value};
    let client = AuthorizationClient::postgres(
        r#"
        @database("postgres");
        @context declare grant(User, Doc);
        allow(u, "read", d) if grant(u, d);
    "#,
    )
    .unwrap();
    let identity = |ty: &str, id: &str| GroundTerm::Identity {
        type_name: ty.into(),
        id: id.into(),
    };
    let facts = [("a", "x"), ("b", "y")].map(|(actor, doc)| Fact {
        name: "grant".into(),
        terms: vec![identity("User", actor), identity("Doc", doc)],
    });
    let mut params = vec![Value::String("a".into()), Value::String("x".into())];
    let sql = useverdict_build::sqlgen::expand_with_context(
        &client, "SELECT d.id FROM (VALUES ($2)) AS d(id) WHERE verdict.is_authorized(User($1), 'read', Doc(d.id))",
        &Default::default(), &facts, &mut params,
    ).unwrap();
    assert!(sql.contains("$3") && sql.contains("$4"), "{sql}");
    assert_eq!(
        params[2..],
        [
            Value::Array(vec![Value::String("a".into()), Value::String("b".into())]),
            Value::Array(vec![Value::String("x".into()), Value::String("y".into())]),
        ]
    );
}
