#![cfg(feature = "compiler")]
use useverdict::*;
#[test]
fn postgres_rebinds_same_shape() {
    let client =
        AuthorizationClient::new(r#"@database("postgres"); allow(User:u, "read", Doc:a);"#)
            .unwrap();
    let check = |id: &str| {
        client
            .authorize(
                GroundTerm::Identity {
                    type_name: "User".into(),
                    id: id.into(),
                },
                "read",
                GroundTerm::Identity {
                    type_name: "Doc".into(),
                    id: "a".into(),
                },
                &Inputs::default(),
            )
            .unwrap()
    };
    let a = check("u");
    let b = check("v");
    assert_eq!(a.sql, b.sql);
    assert!(a.sql.contains("$1::text"));
    assert_ne!(a.params, b.params);
}

#[cfg(feature = "sqlx-postgres")]
#[tokio::test]
async fn rollback_is_visible_to_reused_client() {
    use sqlx::Connection;
    let Ok(url) = std::env::var("VERDICT_PG_TEST_URL") else {
        return;
    };
    let mut db = sqlx::PgConnection::connect(&url).await.unwrap();
    sqlx::query("CREATE TEMP TABLE grants(actor text, doc text)")
        .execute(&mut db)
        .await
        .unwrap();
    let client=postgres::AuthorizationClient::new(r#"@database("postgres"); @table("grants", actor:"text", doc:"text") declare grant(User, Doc); allow(u,"read",d) if grant(u,d);"#).unwrap();
    let check = || {
        client.authorize(
            Identity::new("User", "u").to_verdict_term(),
            "read",
            Identity::new("Doc", "d").to_verdict_term(),
            &Inputs::default(),
        )
    };
    let mut tx = db.begin().await.unwrap();
    sqlx::query("INSERT INTO grants VALUES ('u','d')")
        .execute(&mut *tx)
        .await
        .unwrap();
    assert!(check().with_tx(&mut tx).await.unwrap());
    tx.rollback().await.unwrap();
    assert!(!check().with_connection(&mut db).await.unwrap());
}

#[test]
fn shared_action_is_part_of_the_cache_key() {
    use useverdict::plan::{Argument, Mode};
    let client =
        GeneralClient::postgres(r#"@database("postgres"); allow(User:u, "read", Doc:a);"#).unwrap();
    let mut req = Inputs::default().request(
        "authorize",
        vec![
            Argument::Bound(Identity::new("User", "u").to_verdict_term()),
            Argument::Bound(GroundTerm::Constant(Value::String("read".into()))),
            Argument::Bound(Identity::new("Doc", "a").to_verdict_term()),
        ],
        Mode::Check,
    );
    let first = client.prepare(&req).unwrap();
    req.shared_action = true;
    let second = client.prepare(&req).unwrap();
    assert_ne!(first.sql, second.sql);
}
