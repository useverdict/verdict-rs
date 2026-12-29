mod pg;
mod telemetry;
mod wire;
use serde_json::{Value as Json, json};
use std::collections::BTreeSet;
use telemetry::{OperationOutput, Telemetry};
use useverdict::{
    GroundTerm, Value,
    sqlite::{Statement, quote},
};
use wire::*;

fn failure(frame: &Json, error: &str) -> Json {
    json!({"id":frame["id"],"ok":false,"error":{"code":"EVALUATION_ERROR","message":error}})
}
fn response(frame: &Json, run: fn(&Json) -> Result<Vec<Json>, String>) -> Json {
    match run(&frame["bundle"]) {
        Ok(requests) => json!({"id":frame["id"],"ok":true,"requests":requests}),
        Err(error) => failure(frame, &error),
    }
}

struct Runner<'a> {
    db: &'a mut sqlx::PgConnection,
    sql: Vec<String>,
    params: usize,
    explain: Vec<Json>,
}
impl useverdict::postgres::PgExecutor for Runner<'_> {
    fn execute<'a>(
        &'a mut self,
        stmt: &'a Statement,
    ) -> useverdict::postgres::PgFuture<'a, useverdict::postgres::Rows> {
        self.sql.push(stmt.sql.clone());
        self.params += stmt.params.len();
        Box::pin(pg::execute(self.db, stmt, &mut self.explain))
    }
}
impl Runner<'_> {
    async fn run(&mut self, stmt: &Statement) -> Result<Vec<Vec<Value>>, String> {
        useverdict::postgres::PgExecutor::execute(self, stmt).await
    }
    async fn paired(
        &mut self,
        group: &[(GroundTerm, GroundTerm)],
        fragments: Vec<Statement>,
    ) -> Result<Vec<Vec<GroundTerm>>, String> {
        let (actor, resource) = &group[0];
        let mut stmt = Statement {
            sql: "SELECT c.column1, c.column2".into(),
            params: vec![],
            columns: vec![actor.type_name().into(), resource.type_name().into()],
        };
        for fragment in fragments {
            stmt.sql.push_str(", ");
            stmt.append_fragment(&fragment).map_err(|e| e.to_string())?;
            stmt.columns.push("boolean".into());
        }
        let mut rows = vec![];
        for (actor, resource) in group {
            let n = stmt.params.len() + 1;
            rows.push(format!("(${n}, ${})", n + 1));
            stmt.params.extend([actor.value(), resource.value()]);
        }
        stmt.sql.push_str(&format!(
            " FROM (VALUES {}) AS c(column1,column2)",
            rows.join(", ")
        ));
        self.run(&stmt)
            .await?
            .iter()
            .map(|row| stmt.decode(row))
            .collect()
    }
    async fn fragment(
        &mut self,
        mut stmt: Statement,
        ty: &str,
        values: &[GroundTerm],
        ids: bool,
        uuid: bool,
    ) -> Result<Vec<GroundTerm>, String> {
        if ids {
            let cast = if uuid && !stmt.params.is_empty() {
                "::uuid"
            } else if matches!(ty, "int" | "boolean") {
                ""
            } else {
                r#" COLLATE "C""#
            };
            stmt.sql = format!("c.column1{cast} IN ({})", stmt.sql);
        }
        let slots = (1..=values.len())
            .map(|i| format!("(${})", i + stmt.params.len()))
            .collect::<Vec<_>>()
            .join(", ");
        stmt.params.extend(values.iter().map(GroundTerm::value));
        stmt.sql = format!(
            "SELECT c.column1 FROM (VALUES {slots}) AS c(column1) WHERE {}",
            stmt.sql
        );
        stmt.columns = vec![ty.into()];
        self.run(&stmt)
            .await?
            .iter()
            .map(|row| stmt.decode(row).map(|mut row| row.remove(0)))
            .collect()
    }
    async fn proof(&mut self, stmt: Statement, positive: Statement) -> Result<Json, String> {
        let rows = self.run(&stmt).await?;
        let mut steps = stmt.witness(&rows)?.unwrap_or_default();
        if !steps.is_empty() && stmt.sql != positive.sql {
            steps = positive
                .witness(&self.run(&positive).await?)?
                .unwrap_or_default();
        }
        let steps=steps.iter().map(|fact|json!({"predicate":fact.name,"terms":fact.terms.iter().map(wire).collect::<Vec<_>>()})).collect::<Vec<_>>();
        Ok(json!({"kind":"proof","value":!rows.is_empty(),"steps":steps}))
    }
}
fn values(rows: Vec<GroundTerm>) -> Json {
    let tuples = rows.into_iter().map(|v| vec![v]).collect();
    json!({"kind":"values","values":canonical(tuples).into_iter().flatten().collect::<Vec<_>>()})
}
async fn execute(
    bundle: &Json,
    db: &mut sqlx::PgConnection,
    mut operation: impl AsyncFnMut(&mut Runner<'_>, usize, &Json, &Json) -> Result<Json, String>,
) -> Result<Vec<Json>, String> {
    let mut requests = vec![];
    let mut index = 0;
    for request in array(&bundle["requests"])? {
        let mut operations = vec![];
        for op in array(&request["operations"])? {
            let mut runner = Runner {
                db,
                sql: vec![],
                params: 0,
                explain: vec![],
            };
            let result = operation(&mut runner, index, request, op)
                .await
                .map_err(|e| format!("{}: {e}", op["id"]))?;
            index += 1;
            let telemetry = (bundle["level"] == "physical-sql").then(|| Telemetry {
                sql: runner.sql,
                param_count: runner.params,
                explain: (!runner.explain.is_empty()).then(|| json!(runner.explain)),
            });
            operations.push(OperationOutput {
                id: text(&op["id"])?.into(),
                result,
                telemetry,
            });
        }
        requests.push(json!({"id":request["id"],"operations":operations}));
    }
    Ok(requests)
}
