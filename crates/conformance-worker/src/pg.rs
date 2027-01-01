use super::*;
use sqlx::{Connection as _, PgConnection, Row};
pub(super) struct Pg {
    pub db: PgConnection,
    pub rt: tokio::runtime::Runtime,
}
impl Pg {
    pub fn open(bundle: &Json) -> Result<Self, String> {
        let rt = tokio::runtime::Builder::new_current_thread()
            .enable_all()
            .build()
            .map_err(|e| e.to_string())?;
        let url =
            std::env::var("VERDICT_PG_TEST_URL").map_err(|_| "Missing VERDICT_PG_TEST_URL")?;
        let mut db = rt
            .block_on(PgConnection::connect(&url))
            .map_err(|e| e.to_string())?;
        rt.block_on(async {
            sqlx::raw_sql("SET jit = off; BEGIN; SET LOCAL enable_seqscan = off")
                .execute(&mut db)
                .await
                .map_err(|e| e.to_string())?;
            for table in array(&bundle["physicalTables"])? {
                let name = quote(text(&table["tableName"])?);
                let cols = array(&table["columns"])?;
                let mut fields = vec![];
                let mut slots = vec![];
                for (i, col) in cols.iter().enumerate() {
                    let ty = match text(&col["sqlType"])? {
                        v @ ("text" | "boolean" | "bigint" | "integer" | "uuid" | "timestamptz"
                        | "varchar") => v,
                        "int" => "integer",
                        "timestamptz:s" | "timestamptz:ms" => "timestamptz",
                        v => return Err(format!("Unknown type {v}")),
                    };
                    fields.push(format!(
                        "{} {ty}{}{}",
                        quote(text(&col["name"])?),
                        if matches!(ty, "text" | "varchar") {
                            r#" COLLATE "C""#
                        } else {
                            ""
                        },
                        if col["nullable"] == false {
                            " NOT NULL"
                        } else {
                            ""
                        }
                    ));
                    slots.push(if ty == "timestamptz" {
                        format!(
                            "to_timestamp(${}::text::double precision/{})",
                            i + 1,
                            if col["sqlType"] == "timestamptz:ms" {
                                1000
                            } else {
                                1
                            }
                        )
                    } else {
                        format!("${}::text::{ty}", i + 1)
                    });
                }
                sqlx::query(&format!("CREATE TEMP TABLE {name} ({})", fields.join(", ")))
                    .execute(&mut db)
                    .await
                    .map_err(|e| e.to_string())?;
                let insert = format!("INSERT INTO {name} VALUES ({})", slots.join(", "));
                for row in array(&table["rows"])? {
                    let mut q = sqlx::query(&insert);
                    for col in cols {
                        let cell = &row[text(&col["name"])?];
                        let value = if cell.is_null() {
                            None
                        } else {
                            Some(match term(cell)?.value() {
                                Value::String(s) => s,
                                Value::Int64(n) => n.to_string(),
                                Value::Boolean(b) => b.to_string(),
                                _ => return Err("Unexpected array".into()),
                            })
                        };
                        q = q.bind(value);
                    }
                    q.execute(&mut db).await.map_err(|e| e.to_string())?;
                }
                if let Some(indexes) = table["indexes"].as_array() {
                    for index in indexes {
                        let fields = array(&index["columns"])?
                            .iter()
                            .map(|c| text(c).map(quote))
                            .collect::<Result<Vec<_>, _>>()?;
                        sqlx::query(&format!(
                            "CREATE INDEX {} ON {name} USING btree ({})",
                            quote(text(&index["name"])?),
                            fields.join(", ")
                        ))
                        .execute(&mut db)
                        .await
                        .map_err(|e| e.to_string())?;
                    }
                }
            }
            Ok::<_, String>(())
        })?;
        Ok(Self { db, rt })
    }
    pub fn run(
        &mut self,
        stmt: &Statement,
        explain: &mut Vec<Json>,
    ) -> Result<Vec<Vec<Value>>, String> {
        self.rt.block_on(execute(&mut self.db, stmt, explain))
    }
}
pub(super) async fn execute(
    db: &mut PgConnection,
    stmt: &Statement,
    explain: &mut Vec<Json>,
) -> Result<Vec<Vec<Value>>, String> {
    let rows = stmt.execute_pg(&mut *db).await?;
    let sql = format!(
        "EXPLAIN (ANALYZE, FORMAT JSON, COSTS OFF, TIMING OFF) {}",
        stmt.sql
    );
    let row = useverdict::postgres::bind(&sql, &stmt.params)?
        .fetch_one(&mut *db)
        .await
        .map_err(|e| e.to_string())?;
    let plans: Vec<Json> = row
        .try_get::<Json, _>(0)
        .map_err(|e| e.to_string())?
        .as_array()
        .ok_or("Expected EXPLAIN array")?
        .clone();
    explain.extend(plans);
    Ok(rows)
}
