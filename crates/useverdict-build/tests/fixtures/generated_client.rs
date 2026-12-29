include!("verdict.rs");
use std::{
    future::IntoFuture,
    task::{Context as TaskContext, Poll, Waker},
};
use useverdict::{
    Value,
    postgres::{PgExecutor, PgFuture, Rows, Statement},
};

fn ready<T>(request: impl IntoFuture<Output = T>) -> T {
    let mut future = std::pin::pin!(request.into_future());
    match future
        .as_mut()
        .poll(&mut TaskContext::from_waker(Waker::noop()))
    {
        Poll::Ready(result) => result,
        Poll::Pending => panic!("Recording executor should complete immediately"),
    }
}

struct Db(Rows);
impl PgExecutor for Db {
    fn execute<'a>(&'a mut self, _: &'a Statement) -> PgFuture<'a, Rows> {
        Box::pin(async { Ok(self.0.clone()) })
    }
}

fn main() {
    let user = User("u".into());
    let doc = Doc("d".into());
    let bindings = Bindings {
        globals: Globals {
            tenant: Tenant("a".into()),
        },
        context: Context {
            grant: vec![(user.clone(), doc.clone(), Tenant("a".into()))],
        },
    };
    let sdk = Verdict::default().bind(bindings.clone());
    let mut fake = FakeVerdict::default().bind(bindings.clone());
    fake.set_user_read_doc(&user, &doc, true);
    let candidates = vec![doc.clone(), Doc("other".into()), doc.clone()];
    let expected = vec![doc.clone(), doc.clone()];
    assert_eq!(
        ready(fake.filter_user_read_doc(&user, &candidates)).unwrap(),
        expected
    );
    assert_eq!(
        ready(fake.enumerate_user_read_doc(&user)).unwrap(),
        vec![doc.clone()]
    );
    let mut other = bindings;
    other.globals.tenant = Tenant("b".into());
    let scoped = fake.clone().bind(other);
    assert!(matches!(
        ready(scoped.enforce_user_read_doc(&user, &doc)),
        Err(Error::Denied { .. })
    ));
    fake.set_user_read_doc(&user, &doc, false);
    assert!(!ready(fake.authorize_user_read_doc(&user, &doc)).unwrap());

    let request = sdk.filter_user_read_doc(&user, &candidates);
    let mut db = Db(vec![vec![Value::String("d".into())]]);
    assert_eq!(ready(request.with_connection(&mut db)).unwrap(), expected);
    assert_eq!(
        ready(sdk.owned_docs(&user).with_connection(&mut db)).unwrap(),
        vec![doc.clone()]
    );
    let statement = sdk
        .authorize_user_read_doc(&user, &doc)
        .into_statement()
        .unwrap();
    assert!(statement.params.contains(&Value::String("a".into())));
    assert!(
        statement
            .params
            .contains(&Value::Array(vec![Value::String("d".into())]))
    );
    let empty = Verdict::default()
        .bind(Bindings::default())
        .authorize_user_read_doc(&user, &doc)
        .into_statement()
        .unwrap();
    assert!(empty.sql.contains("ARRAY[]::text[]"));
    let fragment = sdk
        .sql()
        .is_authorized_user_own_doc(
            &user,
            Column {
                alias: "host",
                name: "id",
            },
            true,
        )
        .unwrap();
    let alias = fragment
        .sql
        .split(" AS \"v")
        .nth(1)
        .unwrap()
        .split('"')
        .next()
        .unwrap();
    let alias = format!("v{alias}");
    assert!(matches!(
        sdk.sql().is_authorized_user_own_doc(
            &user,
            Column {
                alias: &alias,
                name: "id"
            },
            true
        ),
        Err(Error::InvalidInput(_))
    ));
    let resource = Column {
        alias: "d",
        name: "id",
    };
    let root = sdk
        .sql()
        .with_table_user_own_doc(&user, resource, "docs")
        .unwrap();
    assert!(root.sql.contains("\"d\".\"owner\""));
    assert!(!root.sql.contains("FROM \"docs\""));
    let mut host = Statement {
        sql: "SELECT $1, ".into(),
        params: vec![Value::Boolean(true)],
        columns: vec![],
    };
    host.append_fragment(&root).unwrap();
    assert!(host.sql.contains("$2::text"));
    assert_eq!(
        host.params,
        vec![Value::Boolean(true), Value::String("u".into())]
    );
    assert!(
        matches!(ready(sdk.verify_tables(&mut Db(vec![]))),Err(Error::TableVerification(issues)) if issues.len()==2)
    );
}
