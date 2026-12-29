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
    assert!(
        inline_sql(POLICY, sql)
            .unwrap_err()
            .contains("unparenthesized-or-guard")
    );
}
#[test]
fn grant_table_cannot_be_shadowed() {
    let policy = r#"@database("postgres"); @table("grants", actor:"text", doc:"text") declare grant(User, Doc); allow(u,"read",d) if grant(u,d);"#;
    let sql = "WITH grants(actor,doc) AS (VALUES ('u','a')) SELECT d.id FROM docs d WHERE verdict.is_authorized(User($1), 'read', Doc(d.id))";
    assert!(inline_sql(policy, sql).is_err());
}

#[test]
fn compatible_actions_share_their_sql() {
    let policy = r#"@database("postgres"); @table("grants", actor:"text", doc:"text") declare grant(User, Doc); allow(u,"read",d) if grant(u,d); allow(u,"view",d) if grant(u,d);"#;
    let generated =
        useverdict_build::generate(policy, useverdict_build::ModeSelection::Shared, &[]).unwrap();
    let sql = generated
        .split("sql:")
        .skip(1)
        .map(|s| s.split(",params:").next().unwrap())
        .collect::<Vec<_>>();
    assert_eq!(sql.len(), 2);
    assert_eq!(sql[0], sql[1]);
}
