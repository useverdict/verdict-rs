#[path = "pg.rs"]
mod pg;
use conformance_worker::{OperationOutput, Telemetry};
use rusqlite::{Connection, params_from_iter};
use serde_json::{Value as Json, json};
use std::collections::{BTreeMap, BTreeSet};
use useverdict::{
    AuthorizationClient, Column, Fact, GroundTerm, Inputs, Predicate, Query, Term, Value,
    sqlite::{SqliteSplitFactStore, Statement, parameter, quote},
};

fn text(v: &Json) -> Result<&str, String> {
    v.as_str().ok_or_else(|| "Expected string".into())
}
fn array(v: &Json) -> Result<&[Json], String> {
    v.as_array()
        .map(Vec::as_slice)
        .ok_or_else(|| "Expected array".into())
}
fn term(v: &Json) -> Result<GroundTerm, String> {
    Ok(match text(&v["kind"])? {
        "identity" => GroundTerm::Identity {
            type_name: text(&v["entityType"])?.into(),
            id: text(&v["id"])?.into(),
        },
        "int" => GroundTerm::Constant(Value::Int64(
            text(&v["value"])?.parse().map_err(|_| "Invalid integer")?,
        )),
        "string" => GroundTerm::Constant(Value::String(text(&v["value"])?.into())),
        "bool" => GroundTerm::Constant(Value::Boolean(
            v["value"].as_bool().ok_or("Invalid boolean")?,
        )),
        _ => return Err("Unsupported value".into()),
    })
}
fn wire(v: &GroundTerm) -> Json {
    match v {
        GroundTerm::Identity { type_name, id } => {
            json!({"kind":"identity","entityType":type_name,"id":id})
        }
        GroundTerm::Constant(Value::Int64(n)) => json!({"kind":"int","value":n.to_string()}),
        GroundTerm::Constant(Value::String(s)) => json!({"kind":"string","value":s}),
        GroundTerm::Constant(Value::Array(_)) => unreachable!(),
        GroundTerm::Constant(Value::Boolean(b)) => json!({"kind":"bool","value":b}),
    }
}
fn terms(v: &Json) -> Result<Vec<GroundTerm>, String> {
    array(v)?.iter().map(term).collect()
}
fn fact(v: &Json) -> Result<Fact, String> {
    Ok(Fact {
        name: text(v.get("relation").unwrap_or(&v["predicate"]))?.into(),
        terms: terms(&v["terms"])?,
    })
}
fn provision(db: &Connection, bundle: &Json) -> Result<(), String> {
    if bundle["level"] == "deductive" {
        let store = SqliteSplitFactStore::create(db)?;
        for row in array(&bundle["groundFacts"])? {
            store.insert(&fact(row)?)?;
        }
        return Ok(());
    }
    for table in array(&bundle["physicalTables"])? {
        let name = quote(text(&table["tableName"])?);
        let cols = array(&table["columns"])?;
        let ddl = cols
            .iter()
            .map(|col| {
                let ty = match text(&col["sqlType"])? {
                    "text" => "TEXT",
                    "integer" | "int" => "INTEGER",
                    "boolean" => "BOOLEAN",
                    other => return Err(format!("Unknown type {other}")),
                };
                Ok(format!(
                    "{} {ty}{}",
                    quote(text(&col["name"])?),
                    if col["nullable"] == false {
                        " NOT NULL"
                    } else {
                        ""
                    }
                ))
            })
            .collect::<Result<Vec<_>, String>>()?;
        db.execute_batch(&format!("CREATE TABLE {name} ({})", ddl.join(", ")))
            .map_err(|e| e.to_string())?;
        let mut insert = db
            .prepare(&format!(
                "INSERT INTO {name} VALUES ({})",
                vec!["?"; cols.len()].join(", ")
            ))
            .map_err(|e| e.to_string())?;
        for row in array(&table["rows"])? {
            let values = cols
                .iter()
                .map(|col| {
                    let cell = &row[text(&col["name"])?];
                    if cell.is_null() {
                        Ok(rusqlite::types::Value::Null)
                    } else {
                        Ok(parameter(&term(cell)?.value()))
                    }
                })
                .collect::<Result<Vec<_>, String>>()?;
            insert
                .execute(params_from_iter(values))
                .map_err(|e| e.to_string())?;
        }
        if let Some(indexes) = table["indexes"].as_array() {
            for index in indexes {
                let fields = array(&index["columns"])?
                    .iter()
                    .map(|c| text(c).map(quote))
                    .collect::<Result<Vec<_>, _>>()?;
                db.execute_batch(&format!(
                    "CREATE INDEX {} ON {name} ({})",
                    quote(text(&index["name"])?),
                    fields.join(", ")
                ))
                .map_err(|e| e.to_string())?;
            }
        }
    }
    Ok(())
}

pub fn evaluate(bundle: &Json, mode: &str) -> Result<Vec<Json>, String> {
    let policy = text(&bundle["renderedPolicyVd"])?;
    let client = match mode {
        "shared" | "specialized" => {
            let selection = if mode == "shared" {
                useverdict_build::ModeSelection::Shared
            } else {
                useverdict_build::ModeSelection::Specialized
            };
            useverdict_build::compile_catalog(policy, selection, |client| {
                evaluate_requests(bundle, client, &mut Database::Prepare, false)?;
                Ok(())
            })?
        }
        _ => AuthorizationClient::new(policy)?,
    };
    let mut db = if bundle["level"] == "deductive"
        || bundle["capabilities"]
            .as_array()
            .is_some_and(|caps| caps.iter().any(|v| v == "core-mapped-sqlite"))
    {
        let db = Connection::open_in_memory().map_err(|e| e.to_string())?;
        provision(&db, bundle)?;
        client.general().verify_tables(&db)?;
        Database::SQLite(db)
    } else {
        Database::Postgres(Box::new(pg::Pg::open(bundle, &client)?))
    };
    evaluate_requests(bundle, &client, &mut db, mode == "inline")
}
fn evaluate_requests(
    bundle: &Json,
    client: &AuthorizationClient,
    db: &mut Database,
    inline: bool,
) -> Result<Vec<Json>, String> {
    let mut requests = vec![];
    for request in array(&bundle["requests"])? {
        let inputs = Inputs {
            globals: request["runtimeBindings"]
                .as_object()
                .ok_or("Expected runtime bindings")?
                .iter()
                .map(|(name, v)| Ok((name.clone(), term(v)?)))
                .collect::<Result<_, String>>()?,
            context: array(&request["contextFacts"])?
                .iter()
                .map(fact)
                .collect::<Result<_, _>>()?,
        };
        let mut operations = vec![];
        for op in array(&request["operations"])? {
            let mut runner = Runner {
                client,
                inline,
                db,
                inputs: &inputs,
                sql: vec![],
                params: 0,
                explain: vec![],
            };
            let result = runner
                .operation(op)
                .map_err(|e| format!("{}: {e}", op["id"]))?;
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

enum Database {
    Prepare,
    SQLite(Connection),
    Postgres(Box<pg::Pg>),
}
struct Runner<'a> {
    client: &'a AuthorizationClient,
    inline: bool,
    db: &'a mut Database,
    inputs: &'a Inputs,
    sql: Vec<String>,
    params: usize,
    explain: Vec<Json>,
}
impl Runner<'_> {
    fn run(&mut self, stmt: &Statement) -> Result<Vec<Vec<Value>>, String> {
        let rows = match self.db {
            Database::Prepare => return Ok(vec![]),
            Database::SQLite(db) => {
                self.explain
                    .extend(stmt.explain(db)?.into_iter().map(Json::String));
                stmt.execute(db)?
            }
            Database::Postgres(db) => db.run(stmt, &mut self.explain)?,
        };
        self.params += stmt.params.len();
        self.sql.push(stmt.sql.clone());
        Ok(rows)
    }
    fn operation(&mut self, op: &Json) -> Result<Json, String> {
        let kind = text(&op["kind"])?;
        if kind == "query" {
            let mut names = vec![];
            let mut args = vec![];
            for arg in array(&op["args"])? {
                if let Some(bound) = arg.get("bound") {
                    args.push(Term::Ground(term(bound)?));
                } else {
                    let name = text(&arg["free"])?.to_owned();
                    if !names.contains(&name) {
                        names.push(name.clone());
                    }
                    args.push(Term::Variable {
                        name,
                        qualifier: arg["typeName"].as_str().map(|ty| {
                            if ty == "bool" {
                                "boolean".into()
                            } else {
                                ty.into()
                            }
                        }),
                    });
                }
            }
            let name = text(&op["predicate"])?.into();
            let query = Query::new(Predicate { name, terms: args }, names.clone());
            let stmt = self.client.general().query(&query, self.inputs)?;
            let tuples = self
                .run(&stmt)?
                .iter()
                .map(|row| stmt.decode(row))
                .collect::<Result<Vec<_>, _>>()?;
            return Ok(json!({"kind":"tuples","tuples":canonical(tuples)}));
        }
        if kind == "prove" {
            let stmt = self.client.general().prove(&fact(op)?, self.inputs)?;
            let rows = self.run(&stmt)?;
            let mut steps = stmt.witness(&rows)?.unwrap_or_default();
            // The wire certificate accepts only positive atom derivations.
            // A true goal requiring a guard has no positive certificate.
            if !steps.is_empty() || matches!(self.db, Database::Prepare) {
                let positive = self
                    .client
                    .general()
                    .positive_proof(&fact(op)?, self.inputs)?;
                if positive.sql != stmt.sql {
                    let positive_rows = self.run(&positive)?;
                    steps = positive.witness(&positive_rows)?.unwrap_or_default();
                }
            }
            let steps=steps.iter().map(|fact|json!({"predicate":fact.name,"terms":fact.terms.iter().map(wire).collect::<Vec<_>>()})).collect::<Vec<_>>();
            return Ok(json!({"kind":"proof","value":!rows.is_empty(),"steps":steps}));
        }
        if op.get("pairs").is_some() {
            return self.pairs(op);
        }
        let actor = term(&op["actor"])?;
        let action = text(&op["action"])?;
        if kind == "authorize" {
            let stmt = self
                .client
                .authorize(actor, action, term(&op["resource"])?, self.inputs)?;
            let rows = self.run(&stmt)?;
            return Ok(
                json!({"kind":"boolean","value":matches!(rows.first().and_then(|r|r.first()),Some(Value::Int64(1)|Value::Boolean(true)))}),
            );
        }
        if kind == "filter" {
            let candidates = terms(&op["candidates"])?;
            let mut allowed = BTreeSet::new();
            for (ty, group) in groups(&candidates) {
                let stmt = self
                    .client
                    .filter(actor.clone(), action, ty, group, self.inputs)?;
                for raw in self.run(&stmt)? {
                    allowed.extend(stmt.decode(&raw)?);
                }
            }
            return Ok(
                json!({"kind":"values","values":candidates.iter().filter(|v|allowed.contains(*v)).map(wire).collect::<Vec<_>>()}),
            );
        }
        if kind == "enumerate" {
            let stmt =
                self.client
                    .enumerate(actor, action, text(&op["resourceType"])?, self.inputs)?;
            let values = self
                .run(&stmt)?
                .iter()
                .map(|raw| stmt.decode(raw))
                .collect::<Result<Vec<_>, _>>()?;
            return Ok(
                json!({"kind":"values","values":canonical(values).into_iter().flatten().collect::<Vec<_>>()}),
            );
        }
        self.fragment(op, actor, action)
    }

    fn pairs(&mut self, op: &Json) -> Result<Json, String> {
        let pairs = array(&op["pairs"])?;
        let actions = if let Some(fragments) = op["fragments"].as_array() {
            fragments
                .iter()
                .map(|f| text(&f["action"]))
                .collect::<Result<Vec<_>, _>>()?
        } else {
            vec![text(&op["action"])?]
        };
        let mut groups = BTreeMap::<(String, String), Vec<(GroundTerm, GroundTerm)>>::new();
        for pair in pairs {
            let [a, r] = array(pair)? else {
                return Err("Expected actor and resource".into());
            };
            let (a, r) = (term(a)?, term(r)?);
            groups
                .entry((a.type_name().into(), r.type_name().into()))
                .or_default()
                .push((a, r));
        }
        let pg = self.client.general().program().database.as_deref() == Some("postgres");
        let bind = if pg { "$" } else { "?" };
        let mut tuples = vec![];
        for ((actor_ty, resource_ty), group) in groups {
            let actor = Column {
                alias: "c",
                name: "column1",
                ty: &actor_ty,
            };
            let resource = Column {
                alias: "c",
                name: "column2",
                ty: &resource_ty,
            };
            let mut stmt = Statement {
                sql: String::new(),
                params: vec![],
                columns: vec![actor_ty.clone(), resource_ty.clone()],
            };
            let mut projections = vec!["c.column1".into(), "c.column2".into()];
            let shared = actions.len() > 1;
            let mut prefix = String::new();
            if shared {
                let relation =
                    self.client
                        .sql()
                        .paired_actions(actor, resource, self.inputs, &actions)?;
                stmt.params = relation.params;
                prefix = format!(
                    "WITH authorized_pairs(actor,action,resource) AS ({}) ",
                    relation.sql
                );
            }
            for action in &actions {
                if shared {
                    stmt.params.push(Value::String((*action).into()));
                    let slot = stmt.params.len();
                    let operand = |name: &str, ty: &str| {
                        if pg && self.client.general().uses_uuid(ty) {
                            format!("c.{name}::uuid")
                        } else if pg {
                            format!(r#"c.{name} COLLATE "C""#)
                        } else {
                            format!("c.{name} COLLATE BINARY")
                        }
                    };
                    let actor = operand("column1", &actor_ty);
                    let resource = operand("column2", &resource_ty);
                    let action = if pg {
                        format!(r#"{bind}{slot} COLLATE "C""#)
                    } else {
                        format!("{bind}{slot} COLLATE BINARY")
                    };
                    let predicate = if op["mode"] == "semi-join" {
                        format!(
                            "({actor}, {resource}) IN (SELECT actor,resource FROM authorized_pairs WHERE action = {action})"
                        )
                    } else {
                        format!(
                            "EXISTS (SELECT 1 FROM authorized_pairs WHERE actor = {actor} AND resource = {resource} AND action = {action})"
                        )
                    };
                    projections.push(predicate);
                } else {
                    let fragment = if op["mode"] == "semi-join" {
                        self.client.sql().paired_membership(
                            actor,
                            action,
                            resource,
                            self.inputs,
                            stmt.params.len(),
                        )?
                    } else {
                        self.client.sql().paired_at(
                            actor,
                            action,
                            resource,
                            self.inputs,
                            op["traversal"].as_str().map(str::to_owned),
                            stmt.params.len(),
                        )?
                    };
                    projections.push(fragment.sql);
                    stmt.params.extend(fragment.params);
                }
                stmt.columns.push("boolean".into());
            }
            let mut rows = vec![];
            for (a, r) in group {
                let start = stmt.params.len() + 1;
                rows.push(format!("({bind}{start}, {bind}{})", start + 1));
                stmt.params.extend([a.value(), r.value()]);
            }
            let columns = if pg { "(column1,column2)" } else { "" };
            stmt.sql = format!(
                "{prefix}SELECT {} FROM (VALUES {}) AS c{columns}",
                projections.join(", "),
                rows.join(", ")
            );
            for raw in self.run(&stmt)? {
                tuples.push(stmt.decode(&raw)?);
            }
        }
        Ok(json!({"kind":"tuples","tuples":canonical(tuples)}))
    }

    fn fragment(&mut self, op: &Json, actor: GroundTerm, action: &str) -> Result<Json, String> {
        let pg = self.client.general().program().database.as_deref() == Some("postgres");
        let bind = if pg { "$" } else { "?" };
        let domain = terms(&op["candidateDomain"])?;
        if self.inline
            && self
                .client
                .general()
                .program()
                .definitions
                .values()
                .any(|d| d.context)
        {
            return Ok(json!({"kind":"unsupported","reason":"context-relation"}));
        }
        let mut values = vec![];
        for (ty, group) in groups(&domain) {
            let mut stmt = if op["kind"] == "sql.enumerate" {
                if ty != text(&op["resourceType"])? {
                    continue;
                }
                let mut ids =
                    self.client
                        .sql()
                        .authorized_ids(actor.clone(), action, ty, self.inputs)?;
                let cast = if pg && self.client.general().uses_uuid(ty) && !ids.params.is_empty() {
                    "::uuid"
                } else if pg && !matches!(ty, "int" | "boolean") {
                    r#" COLLATE "C""#
                } else {
                    ""
                };
                ids.sql = format!("c.column1{cast} IN ({})", ids.sql);
                ids
            } else {
                self.client.sql().is_authorized(
                    actor.clone(),
                    action,
                    Column {
                        alias: "c",
                        name: "column1",
                        ty,
                    },
                    self.inputs,
                    op["correlated"] == true,
                )?
            };
            if self.inline {
                let mut params = vec![actor.value()];
                let mut extras = String::new();
                for (name, value) in &self.inputs.globals {
                    params.push(value.value());
                    extras.push_str(&format!(", {name} => ${}", params.len()));
                }
                let action = action.replace('\'', "''");
                let marker = if op["kind"] == "sql.enumerate" {
                    format!(
                        "c.column1 {} IN (verdict.authorized_ids({}($1), '{action}', {ty}{extras}))",
                        if self.client.general().uses_uuid(ty) && !stmt.params.is_empty() {
                            "::uuid"
                        } else {
                            ""
                        },
                        actor.type_name()
                    )
                } else {
                    if op["correlated"] == true {
                        extras.push_str(", correlated => true");
                    }
                    format!(
                        "verdict.is_authorized({}($1), '{action}', {ty}(c.column1){extras})",
                        actor.type_name()
                    )
                };
                let slots = (params.len() + 1..=params.len() + group.len())
                    .map(|n| format!("(${n})"))
                    .collect::<Vec<_>>()
                    .join(", ");
                params.extend(group.iter().map(GroundTerm::value));
                let template =
                    format!("SELECT c.column1 FROM (VALUES {slots}) AS c(column1) WHERE {marker}");
                let sql =
                    useverdict_build::sqlgen::expand(self.client, &template, &BTreeMap::new())?;
                let mut used = BTreeSet::new();
                let tokens = useverdict::source::tokenize(&sql)?;
                for token in &tokens {
                    if let Some(n) = token
                        .strip_prefix('$')
                        .and_then(|s| s.parse::<usize>().ok())
                    {
                        used.insert(n);
                    }
                }
                let mut compact = String::new();
                let mut last = 0;
                for token in tokens {
                    if let Some(n) = token
                        .strip_prefix('$')
                        .and_then(|s| s.parse::<usize>().ok())
                    {
                        let pos = token.as_ptr() as usize - sql.as_ptr() as usize;
                        compact.push_str(&sql[last..pos]);
                        compact.push_str(&format!("${}", used.range(..=n).count()));
                        last = pos + token.len();
                    }
                }
                compact.push_str(&sql[last..]);
                stmt.sql = compact;
                stmt.params = used.into_iter().map(|n| params[n - 1].clone()).collect();
                stmt.columns = vec![ty.into()];
                for raw in self.run(&stmt)? {
                    values.push(stmt.decode(&raw)?);
                }
                continue;
            }
            let first = stmt.params.len() + 1;
            let slots = (first..first + group.len())
                .map(|i| format!("({bind}{i})"))
                .collect::<Vec<_>>()
                .join(", ");
            stmt.params.extend(group.iter().map(GroundTerm::value));
            let columns = if pg { "(column1)" } else { "" };
            stmt.sql = format!(
                "SELECT c.column1 FROM (VALUES {slots}) AS c{columns} WHERE {}",
                stmt.sql
            );
            stmt.columns = vec![ty.into()];
            for raw in self.run(&stmt)? {
                values.push(stmt.decode(&raw)?);
            }
        }
        Ok(
            json!({"kind":"values","values":canonical(values).into_iter().flatten().collect::<Vec<_>>()}),
        )
    }
}
fn groups(values: &[GroundTerm]) -> BTreeMap<&str, Vec<GroundTerm>> {
    let mut groups = BTreeMap::<_, Vec<_>>::new();
    for value in values {
        groups
            .entry(value.type_name())
            .or_default()
            .push(value.clone());
    }
    groups
}
fn canonical(mut values: Vec<Vec<GroundTerm>>) -> Vec<Vec<Json>> {
    fn rank(v: &GroundTerm) -> u8 {
        match v {
            GroundTerm::Constant(Value::Array(_)) => unreachable!(),
            GroundTerm::Constant(Value::Boolean(_)) => 0,
            GroundTerm::Constant(Value::Int64(_)) => 1,
            GroundTerm::Constant(Value::String(_)) => 2,
            GroundTerm::Identity { .. } => 3,
        }
    }
    values.sort_by(|a, b| {
        a.iter()
            .zip(b)
            .map(|(a, b)| rank(a).cmp(&rank(b)).then_with(|| a.cmp(b)))
            .find(|c| !c.is_eq())
            .unwrap_or_else(|| a.len().cmp(&b.len()))
    });
    values.dedup();
    values
        .iter()
        .map(|row| row.iter().map(wire).collect())
        .collect()
}
