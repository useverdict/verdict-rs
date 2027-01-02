use super::*;
use std::collections::BTreeSet;
use useverdict::{GroundTerm, Term, clause::Program};

/// Generate a typed SDK and a dispatch function for the wire shapes in this
/// bundle. The compiled functions read every binding from the input frame.
pub fn module(bundle: &Value, mode: ModeSelection) -> Result<String, String> {
    let policy = text(&bundle["renderedPolicyVd"])?;
    let client = useverdict::GeneralClient::postgres(policy)?;
    let program = client.program();
    for request in array(&bundle["requests"])? {
        for value in array(&request["contextFacts"])? {
            let row = fact(value)?;
            let def = program
                .definitions
                .get(&(row.name.clone(), row.terms.len()))
                .filter(|def| def.context)
                .ok_or_else(|| format!("Unknown context predicate or arity for {}", row.name))?;
            if def
                .types
                .iter()
                .zip(&row.terms)
                .any(|(ty, v)| ty != v.type_name())
            {
                return Err(format!("Invalid context type for {}", row.name));
            }
        }
    }
    let mut actions = BTreeSet::new();
    let mut pairs = BTreeSet::new();
    let mut queries = vec![];
    let mut dispatch = String::new();
    let mut index = 0;
    for request in array(&bundle["requests"])? {
        for op in array(&request["operations"])? {
            let kind = text(&op["kind"])?;
            let code = match kind {
                "query" => {
                    let query = runtime::query(op)?;
                    let args = query
                        .predicate()
                        .terms
                        .iter()
                        .enumerate()
                        .filter_map(|(i, arg)| {
                            let Term::Ground(value) = arg else {
                                return None;
                            };
                            Some(format!(
                                "&{}",
                                convert(
                                    value.type_name(),
                                    &format!("term(&op[\"args\"][{i}][\"bound\"])?")
                                )
                            ))
                        })
                        .collect::<Vec<_>>()
                        .join(",");
                    let call = format!(
                        "sdk.query_{}({args}).with_connection(runner).await.map_err(|e|e.to_string())?",
                        queries.len()
                    );
                    let call = if query.projection().is_empty() {
                        format!(
                            r#"let rows:Vec<Vec<Json>>=if {call}{{vec![vec![]]}}else{{vec![]}};Ok(json!({{"kind":"tuples","tuples":rows}}))"#
                        )
                    } else {
                        format!(r#"Ok(json!({{"kind":"tuples","tuples":canonical({call})}}))"#)
                    };
                    queries.push(query);
                    call
                }
                "prove" => proof(program, request, op)?,
                _ if op.get("pairs").is_some() => paired(op, &mut pairs, &mut actions)?,
                _ => {
                    let actor = term(&op["actor"])?;
                    let action = text(&op["action"])?;
                    actions.insert(action.into());
                    let mut resources = BTreeSet::new();
                    match kind {
                        "authorize" => {
                            resources.insert(term(&op["resource"])?.type_name().to_owned());
                        }
                        "enumerate" | "sql.enumerate" => {
                            resources.insert(text(&op["resourceType"])?.into());
                        }
                        "filter" | "sql.exists" => {
                            let key = if kind == "filter" {
                                "candidates"
                            } else {
                                "candidateDomain"
                            };
                            for value in terms(&op[key])? {
                                resources.insert(value.type_name().into());
                            }
                        }
                        _ => return Err(format!("Unknown operation {kind}")),
                    }
                    let mut calls = String::new();
                    for resource in resources {
                        pairs.insert((actor.type_name().into(), resource.clone()));
                        calls.push_str(&authorization(
                            &client,
                            kind,
                            actor.type_name(),
                            action,
                            &resource,
                        ));
                    }
                    match kind {
                        "filter" => format!(
                            "let candidates=terms(&op[\"candidates\"])?;let mut allowed=BTreeSet::<GroundTerm>::new();{calls} Ok(json!({{\"kind\":\"values\",\"values\":candidates.iter().filter(|v|allowed.contains(*v)).map(wire).collect::<Vec<_>>()}}))"
                        ),
                        "sql.exists" | "sql.enumerate" => format!(
                            "let domain=terms(&op[\"candidateDomain\"])?;let mut rows=Vec::new();{calls} Ok(values(rows))"
                        ),
                        _ => calls,
                    }
                }
            };
            writeln!(dispatch, "{index}=>{{{code}}},").unwrap();
            index += 1;
        }
    }
    let sdk = useverdict_build::generate_batch_for(
        policy,
        mode,
        &actions.into_iter().collect::<Vec<_>>(),
        &queries,
        &pairs.into_iter().collect::<Vec<_>>(),
    )
    .map_err(|e| e.to_string())?;
    let bind = bindings(program);
    Ok(format!(
        r#"{sdk}
    pub fn run(bundle:&Json)->Result<Vec<Json>,String>{{
        let mut pg=pg::Pg::open(bundle)?;
        pg.rt.block_on(Verdict::default().verify_tables(&mut pg.db)).map_err(|e|e.to_string())?;
        pg.rt.block_on(execute(bundle,&mut pg.db,async |runner,index,request,op|{{
            let sdk=Verdict::default(){bind};
            match index{{{dispatch} _=>Err("Unexpected operation".into())}}
        }}))
    }}"#
    ))
}

fn convert(ty: &str, source: &str) -> String {
    let (variant, wrap) = match ty {
        "boolean" | "bool" => ("Boolean", ""),
        "int" => ("Int64", ""),
        "string" => ("String", ""),
        _ => ("String", ty),
    };
    let ty = if ty == "bool" { "boolean" } else { ty };
    format!(
        "{{let value=&({source});if value.type_name()!={ty:?}{{return Err(\"Binding type mismatch\".into())}}let Value::{variant}(v)=value.value() else{{return Err(\"Binding type mismatch\".into())}};{wrap}(v)}}"
    )
}

fn bindings(program: &Program) -> String {
    let mut fields = String::new();
    if !program.globals.is_empty() {
        fields.push_str("globals:Globals{");
        for (name, ty) in &program.globals {
            let field = convert(
                ty,
                &format!("term(&request[\"runtimeBindings\"][{name:?}])?"),
            );
            write!(fields, "{name}:{field},").unwrap();
        }
        fields.push_str("},");
    }
    let context = program
        .definitions
        .iter()
        .filter(|(_, def)| def.context)
        .collect::<Vec<_>>();
    if !context.is_empty() {
        fields.push_str("context:Context{");
        for ((name, _), def) in context {
            let tuple = def
                .types
                .iter()
                .enumerate()
                .map(|(i, ty)| {
                    format!(
                        "{},",
                        convert(
                            ty,
                            &format!("row.terms.get({i}).ok_or(\"Missing context term\")?")
                        )
                    )
                })
                .collect::<String>();
            write!(fields,r#"{name}:{{let mut rows=Vec::new();for input in array(&request["contextFacts"])?{{let row=fact(input)?;if row.name=={name:?}{{rows.push(({tuple}));}}}}rows}},"#).unwrap();
        }
        fields.push_str("},");
    }
    if fields.is_empty() {
        String::new()
    } else {
        format!(".bind(Bindings{{{fields}}})")
    }
}

fn authorization(
    client: &useverdict::GeneralClient,
    kind: &str,
    actor: &str,
    action: &str,
    resource: &str,
) -> String {
    // A statically denied call needs neither a generated statement nor a
    // round trip. Mixed candidate domains still execute their live groups.
    if useverdict::internal::static_denial(client.program(), actor, action, resource) {
        return match kind {
            "authorize" => r#"Ok(json!({"kind":"boolean","value":false}))"#.into(),
            "enumerate" => "Ok(values(Vec::new()))".into(),
            _ => String::new(),
        };
    }
    let name = format!("{actor}_{action}_{resource}")
        .to_ascii_lowercase()
        .replace('-', "_");
    let actor = convert(actor, r#"term(&op["actor"])?"#);
    let arg = convert(resource, r#"term(&op["resource"])?"#);
    let error = ".map_err(|e|e.to_string())?";
    match kind {
        "authorize" => format!(
            r#"Ok(json!({{"kind":"boolean","value":sdk.authorize_{name}(&{actor},&{arg}).with_connection(runner).await{error}}}))"#
        ),
        "enumerate" => format!(
            "Ok(values(sdk.enumerate_{name}(&{actor}).with_connection(runner).await{error}.into_iter().map(|id|GroundTerm::Identity{{type_name:{resource:?}.into(),id:id.0}}).collect()))"
        ),
        "filter" => format!(
            r#"if let Some(group)=groups(&candidates).get({resource:?}){{
            let ids=group.iter().map(|v|Ok({})).collect::<Result<Vec<_>,String>>()?;
            allowed.extend(sdk.filter_{name}(&{actor},&ids).with_connection(runner).await{error}.into_iter().map(|id|GroundTerm::Identity{{type_name:{resource:?}.into(),id:id.0}}));
        }}"#,
            convert(resource, "v")
        ),
        _ => {
            let ids = kind == "sql.enumerate";
            let call = if ids {
                format!("sdk.sql().authorized_ids_{name}(&{actor})")
            } else {
                format!(
                    r#"sdk.sql().is_authorized_{name}(&{actor},Column{{alias:"c",name:"column1"}},op["correlated"]==true)"#
                )
            };
            let uuid = client.uses_uuid(resource);
            format!(
                "if let Some(group)=groups(&domain).get({resource:?}){{rows.extend(runner.fragment({call}{error},{resource:?},group,{ids},{uuid}).await?);}}"
            )
        }
    }
}

/// Compile one proof statement with symbolic bindings.
fn proof(program: &Program, request: &Value, op: &Value) -> Result<String, String> {
    use useverdict::plan::{self, Argument, Mode, Origin};
    let goal = fact(op)?;
    let inputs = useverdict::Inputs {
        globals: request["runtimeBindings"]
            .as_object()
            .ok_or("Missing globals")?
            .iter()
            .map(|(k, v)| Ok((k.clone(), term(v)?)))
            .collect::<Result<_, String>>()?,
        context: array(&request["contextFacts"])?
            .iter()
            .map(fact)
            .collect::<Result<_, _>>()?,
    };
    let req = inputs.request(
        &goal.name,
        goal.terms.into_iter().map(Argument::Bound).collect(),
        Mode::Proof,
    );
    let plan = plan::build(program, &req, plan::DialectProfile::POSTGRES)?;
    let sql = useverdict::postgres::emit(&plan);
    let params=plan.origins.into_iter().map(|origin|match origin{
            Origin::Argument(i)=>Ok(format!(r#"term(&op["terms"][{i}])?.value()"#)),
            Origin::Global(key)=>Ok(format!(r#"term(&request["runtimeBindings"][{key:?}])?.value()"#)),
            Origin::ContextArray(name,types,j)=>{
                let rows=req.context.iter().enumerate().filter(|(_, (predicate,row))| predicate==&name && row.iter().map(GroundTerm::type_name).eq(types.iter().map(String::as_str))).map(|(i,_)|i.to_string()).collect::<Vec<_>>().join(",");
                Ok(format!(r#"Value::Array([{rows}].into_iter().map(|i|term(&request["contextFacts"][i]["terms"][{j}]).map(|v|v.value())).collect::<Result<_,_>>()?)"#))
            }
            Origin::ContextColumn(rows,j)=>Ok(format!(r#"Value::Array([{}].into_iter().map(|i|term(&request["contextFacts"][i]["terms"][{j}]).map(|v|v.value())).collect::<Result<_,_>>()?)"#,rows.iter().map(usize::to_string).collect::<Vec<_>>().join(","))),
            _=>Err("Unexpected proof input"),
        }).collect::<Result<Vec<_>,_>>()?.join(",");
    Ok(format!(
        "runner.proof(Statement{{sql:{sql:?}.into(),params:vec![{params}],columns:vec![]}}).await"
    ))
}

fn paired(
    op: &Value,
    pairs: &mut BTreeSet<(String, String)>,
    actions: &mut BTreeSet<String>,
) -> Result<String, String> {
    let names = if let Some(fragments) = op["fragments"].as_array() {
        fragments
            .iter()
            .map(|f| text(&f["action"]))
            .collect::<Result<Vec<_>, _>>()?
    } else {
        vec![text(&op["action"])?]
    };
    actions.extend(names.iter().map(|s| s.to_string()));
    let mut body = String::from("let mut tuples=Vec::new();");
    for (actor, resource) in pair_groups(op)?.keys() {
        pairs.insert((actor.clone(), resource.clone()));
        let mut calls = String::new();
        for action in &names {
            let name = format!("{actor}_{action}_{resource}")
                .to_ascii_lowercase()
                .replace('-', "_");
            let call = if op["mode"] == "semi-join" {
                format!("sdk.sql().paired_membership_{name}(actor,resource)")
            } else {
                format!(r#"sdk.sql().paired_{name}(actor,resource,op["traversal"].as_str())"#)
            };
            write!(calls, "{call}.map_err(|e|e.to_string())?,").unwrap();
        }
        write!(body,r#"let actor=Column{{alias:"c",name:"column1"}};let resource=Column{{alias:"c",name:"column2"}};
        if let Some(group)=pair_groups(op)?.get(&({actor:?}.into(),{resource:?}.into())){{
            tuples.extend(runner.paired(group,vec![{calls}]).await?);
        }}"#).unwrap();
    }
    body.push_str(r#"Ok(json!({"kind":"tuples","tuples":canonical(tuples)}))"#);
    Ok(body)
}
