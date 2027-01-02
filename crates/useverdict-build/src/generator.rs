use super::{Error, ModeSelection, dummy};
use std::{
    collections::{BTreeMap, BTreeSet},
    fmt::Write,
};
use useverdict::{
    GroundTerm, Inputs, Query, Value,
    clause::Term,
    plan::{self, Argument, Mode, Origin, Request},
};
mod queries;
pub use queries::QueryConfig;

/// Generate typed PostgreSQL authorization methods for the selected actions.
pub fn generate(program: &str, mode: ModeSelection, actions: &[String]) -> Result<String, Error> {
    generate_with_queries(program, mode, actions, &[])
}
/// Generate numbered query methods for a finite set of argument shapes.
pub fn generate_batch(
    program: &str,
    mode: ModeSelection,
    actions: &[String],
    queries: &[Query],
) -> Result<String, Error> {
    generate_batch_for(program, mode, actions, queries, &[])
}
/// Include explicit actor and resource pairs when program signatures are polymorphic.
pub fn generate_batch_for(
    program: &str,
    mode: ModeSelection,
    actions: &[String],
    queries: &[Query],
    pairs: &[(String, String)],
) -> Result<String, Error> {
    let mut g = Generator::new(program, mode)?;
    if !actions.is_empty() {
        g.authorization(actions, pairs, true)?;
    }
    for (i, q) in queries.iter().enumerate() {
        g.batch_query(i, q)?;
    }
    g.finish()
}
/// Generate authorization methods and named checks or projected queries.
pub fn generate_with_queries(
    program: &str,
    mode: ModeSelection,
    actions: &[String],
    queries: &[QueryConfig],
) -> Result<String, Error> {
    let mut g = Generator::new(program, mode)?;
    g.authorization(actions, &[], false)?;
    for q in queries {
        g.query(q)?;
    }
    g.finish()
}

struct Generator {
    client: useverdict::GeneralClient,
    shared: bool,
    inputs: Inputs,
    entities: BTreeSet<String>,
    names: BTreeSet<String>,
    sql: BTreeMap<String, usize>,
    fragment_sql: BTreeMap<String, usize>,
    declarations: String,
    real: String,
    fake: String,
    fake_fields: String,
    fragments: String,
    bound: bool,
}
fn rust_type(ty: &str) -> &str {
    match ty {
        "int" => "i64",
        "boolean" => "bool",
        "string" => "String",
        other => other,
    }
}
fn value(ty: &str, expr: &str) -> String {
    match ty {
        "int" => format!("useverdict::Value::Int64(*{expr})"),
        "boolean" => format!("useverdict::Value::Boolean(*{expr})"),
        "string" => format!("useverdict::Value::String({expr}.clone())"),
        _ => format!("useverdict::Value::String({expr}.0.clone())"),
    }
}
fn ident(name: &str) -> Result<&str, Error> {
    if name.is_empty()
        || name.starts_with(|c: char| c.is_ascii_digit())
        || !name.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_')
        || matches!(
            name,
            "self"
                | "Self"
                | "super"
                | "crate"
                | "_"
                | "type"
                | "fn"
                | "mod"
                | "match"
                | "mut"
                | "ref"
                | "as"
                | "async"
                | "await"
                | "use"
                | "const"
                | "static"
                | "struct"
                | "enum"
                | "trait"
                | "impl"
                | "pub"
                | "where"
                | "let"
                | "in"
                | "for"
                | "if"
                | "else"
                | "loop"
                | "while"
                | "move"
                | "return"
                | "break"
                | "continue"
                | "true"
                | "false"
                | "unsafe"
                | "dyn"
                | "extern"
                | "gen"
                | "box"
                | "try"
                | "yield"
                | "abstract"
                | "become"
                | "do"
                | "final"
                | "macro"
                | "override"
                | "priv"
                | "typeof"
                | "unsized"
                | "virtual"
                | "union"
        )
    {
        return Err(Error::Generation(format!("Invalid Rust identifier {name}")));
    }
    Ok(name)
}
impl Generator {
    fn new(source: &str, mode: ModeSelection) -> Result<Self, Error> {
        let client = useverdict::GeneralClient::postgres(source).map_err(Error::Policy)?;
        let program = client.program();
        let mut inputs = Inputs::default();
        let mut entities = BTreeSet::new();
        let mut globals = String::new();
        let mut context = String::new();
        for (name, ty) in &program.globals {
            ident(name)?;
            entities.insert(ty.clone());
            inputs.globals.insert(name.clone(), dummy(ty));
            write!(globals, "pub {name}:{},", rust_type(ty)).unwrap();
        }
        for ((name, _), def) in &program.definitions {
            if !def.context {
                continue;
            }
            ident(name)?;
            if def
                .mappings
                .iter()
                .any(|m| m.literals.iter().any(Option::is_some))
                || def
                    .types
                    .iter()
                    .any(|t| t.is_empty() || matches!(t.as_str(), "any" | "primitive"))
                || inputs.context.iter().any(|f| f.name == *name)
            {
                return Err(Error::Generation(format!(
                    "Expected a single concrete context signature for {name}"
                )));
            }
            entities.extend(def.types.iter().cloned());
            let types = def
                .types
                .iter()
                .map(|t| rust_type(t))
                .collect::<Vec<_>>()
                .join(",");
            write!(context, "pub {name}:Vec<({types},)>,").unwrap();
            inputs.context.push(useverdict::Fact {
                name: name.clone(),
                terms: def.types.iter().map(|t| dummy(t)).collect(),
            });
        }
        let bound = !globals.is_empty() || !context.is_empty();
        for ty in &entities {
            ident(ty)?;
        }
        let mut declarations =
            String::from("#[allow(unused_imports)] pub use useverdict::aot::{Column,Error};\n");
        let mut real = String::new();
        let mut fake = String::new();
        if bound {
            let mut fields = String::new();
            for (name, ty, body) in [
                ("globals", "Globals", globals),
                ("context", "Context", context),
            ] {
                if !body.is_empty() {
                    writeln!(declarations,"#[derive(Clone,Debug,Default,Eq,PartialEq,Ord,PartialOrd)] pub struct {ty}{{{body}}}").unwrap();
                    write!(fields, "pub {name}:{ty},").unwrap();
                }
            }
            writeln!(declarations,"#[derive(Clone,Debug,Default,Eq,PartialEq,Ord,PartialOrd)] pub struct Bindings{{{fields}}}").unwrap();
            declarations.push_str(
                "#[derive(Clone,Default)] pub struct Verdict{bindings:Option<Bindings>}\n",
            );
            real.push_str("pub fn bind(mut self,bindings:Bindings)->Self{self.bindings=Some(bindings);self}\n");
            fake.push_str("pub fn bind(mut self,bindings:Bindings)->Self{self.bindings=Some(bindings);self}\n");
        } else {
            declarations.push_str("#[derive(Clone,Default)] pub struct Verdict;\n");
        }
        let columns = client
            .mapped_columns()
            .collect::<BTreeSet<_>>()
            .into_iter()
            .collect::<Vec<_>>();
        writeln!(real,"pub async fn verify_tables(&self,db:&mut impl useverdict::postgres::PgExecutor)->Result<(),Error>{{useverdict::aot::verify_tables(db,{columns:?}).await}}").unwrap();
        real.push_str("pub fn sql(&self)->Sql<'_>{Sql(self)}\n");
        fake.push_str("pub async fn verify_tables(&self,_db:&mut impl useverdict::postgres::PgExecutor)->Result<(),Error>{Ok(())}\n");
        Ok(Self {
            client,
            shared: mode == ModeSelection::Shared,
            inputs,
            entities,
            names: BTreeSet::new(),
            sql: BTreeMap::new(),
            fragment_sql: BTreeMap::new(),
            declarations,
            real,
            fake,
            fake_fields: String::new(),
            fragments: String::new(),
            bound,
        })
    }
    fn finish(mut self) -> Result<String, Error> {
        for name in [
            "Verdict",
            "FakeVerdict",
            "Sql",
            "Error",
            "Column",
            "Bindings",
            "Globals",
            "Context",
            "String",
            "Vec",
            "Option",
            "Result",
        ] {
            if self.entities.contains(name) {
                return Err(Error::Generation(format!("Reserved entity name {name}")));
            }
        }
        for entity in self.entities {
            if entity.starts_with(char::is_uppercase) {
                writeln!(self.declarations,"#[derive(Clone,Debug,Default,Eq,PartialEq,Ord,PartialOrd,Hash)] pub struct {entity}(pub String);").unwrap();
            }
        }
        for (sql, i) in self.sql {
            writeln!(self.declarations, "const SQL_{i}: &str = {sql:?};").unwrap();
        }
        for (sql, i) in self.fragment_sql {
            writeln!(self.declarations, "const FRAGMENT_{i}: &str = {sql:?};").unwrap();
        }
        let bindings = if self.bound {
            "bindings:Option<Bindings>,"
        } else {
            ""
        };
        let key = if self.bound { "Option<Bindings>" } else { "()" };
        Ok(format!(
            "{}\n#[derive(Clone,Default)] pub struct FakeVerdict{{{bindings} {} decisions:std::collections::BTreeMap<(&'static str,{key},String,String),bool>}}\npub struct Sql<'a>(&'a Verdict);\n#[allow(unused_variables)] impl Verdict{{{}}}\nimpl FakeVerdict{{{}}}\n#[allow(unused_variables)] impl Sql<'_>{{{}}}\n",
            self.declarations, self.fake_fields, self.real, self.fake, self.fragments
        ))
    }
    fn statement(&mut self, request: &Request, arguments: &[String]) -> Result<String, Error> {
        let plan = plan::build(
            self.client.program(),
            request,
            plan::DialectProfile::POSTGRES,
        )?;
        self.render(
            plan,
            arguments,
            !request.outer.is_empty()
                || (matches!(request.args.first(), Some(Argument::Free(_)))
                    && request.predicate == "authorize"),
        )
    }
    fn render(
        &mut self,
        plan: plan::SqlPlan,
        arguments: &[String],
        paired: bool,
    ) -> Result<String, Error> {
        let sql = useverdict::postgres::emit(&plan);
        let (pool, prefix) = if paired {
            (&mut self.fragment_sql, "FRAGMENT")
        } else {
            (&mut self.sql, "SQL")
        };
        let next = pool.len();
        let index = pool.entry(sql).or_insert(next);
        let mut params = Vec::new();
        let mut arrays = Vec::new();
        for origin in plan.origins {
            let (expression,array) = match origin {
                Origin::Argument(i) => (arguments[i].clone(),""),
                Origin::Global(name) => (
                    value(&self.client.program().globals[&name], &format!("(&bindings.globals.{name})")),
                    "",
                ),
                Origin::Candidates => (
                    "useverdict::Value::Array(candidates.iter().map(|id|useverdict::Value::String(id.0.clone())).collect())".into(),
                    "text",
                ),
                Origin::ContextArray(name,types,j) => {
                    let ty=&types[j];
                    let array=match ty.as_str() {"int"=>"bigint","boolean"=>"boolean",_=>"text"};
                    let expr=value(ty,&format!("(&row.{j})"));
                    (format!("useverdict::Value::Array(bindings.context.{name}.iter().map(|row|{expr}).collect())"),array)
                }
                Origin::ContextColumn(rows, j) => {
                    let fact = &self.inputs.context[rows[0]];
                    let ty = fact.terms[j].type_name();
                    let array = match ty {
                        "int" => "bigint",
                        "boolean" => "boolean",
                        _ => "text",
                    };
                    let expr = value(ty, &format!("(&row.{j})"));
                    (format!("useverdict::Value::Array(bindings.context.{}.iter().map(|row|{expr}).collect())",fact.name), array)
                }
                _ => return Err(Error::Generation("Unsupported parameter origin".into())),
            };
            params.push(expression);
            arrays.push(array);
        }
        let bind = if params.iter().any(|s| s.contains("bindings.")) {
            "let bindings=self.bindings.as_ref().ok_or_else(||Error::InvalidInput(\"Missing bindings\".into()))?;"
        } else {
            ""
        };
        Ok(format!(
            "(||->Result<useverdict::postgres::Statement,Error>{{{bind}useverdict::aot::statement({prefix}_{index},vec![{}],&{:?},&{arrays:?})}})()",
            params.join(","),
            plan.columns
        ))
    }
    fn authorization(
        &mut self,
        actions: &[String],
        pairs: &[(String, String)],
        batch: bool,
    ) -> Result<(), Error> {
        let program = self.client.program();
        if program.profile.as_deref() == Some("general") {
            return Ok(());
        }
        let mut methods = BTreeSet::new();
        let mut types = BTreeSet::new();
        if let Some(def) = program.definitions.get(&("allow".into(), 3)) {
            for clause in &def.clauses {
                let [actor, _, resource] = clause.head.types.as_slice() else {
                    continue;
                };
                if !actor.starts_with(char::is_uppercase)
                    || !resource.starts_with(char::is_uppercase)
                {
                    if batch {
                        continue;
                    }
                    return Err(Error::Generation(
                        "Authorization methods require concrete entity types".into(),
                    ));
                }
                types.insert((actor.clone(), resource.clone()));
                match &clause.head.terms[1] {
                    Term::Literal(_, action) if actions.is_empty() || actions.contains(action) => {
                        methods.insert((actor.clone(), action.clone(), resource.clone()));
                    }
                    Term::Literal(..) => (),
                    _ if actions.is_empty() => {
                        return Err(Error::Generation(
                            "Configure actions for variable action rules".into(),
                        ));
                    }
                    _ => {
                        for action in actions {
                            methods.insert((actor.clone(), action.clone(), resource.clone()));
                        }
                    }
                }
            }
        }
        types.extend(pairs.iter().cloned());
        if batch {
            for (actor, resource) in types {
                for action in actions {
                    methods.insert((actor.clone(), action.clone(), resource.clone()));
                }
            }
        }
        for (actor, action, resource) in methods {
            self.auth_method(&actor, &action, &resource)?;
        }
        Ok(())
    }
    fn auth_method(&mut self, actor: &str, action: &str, resource: &str) -> Result<(), Error> {
        ident(actor)?;
        ident(resource)?;
        if !actor.starts_with(char::is_uppercase) || !resource.starts_with(char::is_uppercase) {
            return Err(Error::Generation(
                "Expected concrete authorization entities".into(),
            ));
        }
        self.entities.extend([actor.into(), resource.into()]);
        let name = format!("{actor}_{action}_{resource}")
            .to_ascii_lowercase()
            .replace('-', "_");
        ident(&name)?;
        for prefix in [
            "check",
            "authorize",
            "enforce",
            "enumerate",
            "filter",
            "set",
        ] {
            if !self.names.insert(format!("{prefix}_{name}")) {
                return Err(Error::Generation(format!("Duplicate method {name}")));
            }
        }
        let mut request = self.inputs.request(
            "authorize",
            vec![
                Argument::Bound(dummy(actor)),
                Argument::Bound(GroundTerm::Constant(Value::String(action.into()))),
                Argument::Bound(dummy(resource)),
            ],
            Mode::Check,
        );
        request.shared_action = self.shared;
        let arguments = [
            value(actor, "actor"),
            format!("useverdict::Value::String({action:?}.into())"),
            value(resource, "resource"),
        ];
        let check = self.statement(&request, &arguments)?;
        request.mode = Mode::Bindings;
        request.args[2] = Argument::Free(resource.into());
        let enumerate = self.statement(&request, &arguments)?;
        request.candidates.push(dummy(resource));
        let filter = self.statement(&request, &arguments)?;
        request.candidates.clear();
        writeln!(self.real,r#"
        fn check_{name}(&self,actor:&{actor},resource:&{resource})->Result<useverdict::postgres::Statement,Error>{{{check}}}
        pub fn authorize_{name}(&self,actor:&{actor},resource:&{resource})->useverdict::aot::Request<bool>{{useverdict::aot::check(self.check_{name}(actor,resource))}}
        pub fn enforce_{name}(&self,actor:&{actor},resource:&{resource})->useverdict::aot::Request<()>{{useverdict::aot::enforce(self.check_{name}(actor,resource),{name:?})}}
        pub fn enumerate_{name}(&self,actor:&{actor})->useverdict::aot::Request<Vec<{resource}>>{{useverdict::aot::ids({enumerate},{resource},None)}}
        pub fn filter_{name}(&self,actor:&{actor},candidates:&[{resource}])->useverdict::aot::Request<Vec<{resource}>>{{useverdict::aot::ids({filter},{resource},Some(candidates.to_vec()))}}
        "#).unwrap();
        let key = if self.bound {
            "self.bindings.clone()"
        } else {
            "()"
        };
        writeln!(self.fake,r#"
        pub fn set_{name}(&mut self,actor:&{actor},resource:&{resource},allowed:bool){{self.decisions.insert(({name:?},{key},actor.0.clone(),resource.0.clone()),allowed);}}
        pub async fn authorize_{name}(&self,actor:&{actor},resource:&{resource})->Result<bool,Error>{{Ok(self.decisions.get(&({name:?},{key},actor.0.clone(),resource.0.clone())).copied().unwrap_or(false))}}
        pub async fn enforce_{name}(&self,actor:&{actor},resource:&{resource})->Result<(),Error>{{if self.authorize_{name}(actor,resource).await?{{Ok(())}}else{{Err(Error::Denied{{operation:{name:?}}})}}}}
        pub async fn enumerate_{name}(&self,actor:&{actor})->Result<Vec<{resource}>,Error>{{Ok(self.decisions.iter().filter(|((op,b,a,_),allowed)|*op=={name:?}&&*b=={key}&&a==&actor.0&&**allowed).map(|((_,_,_,id),_)|{resource}(id.clone())).collect())}}
        pub async fn filter_{name}(&self,actor:&{actor},candidates:&[{resource}])->Result<Vec<{resource}>,Error>{{let mut ids=Vec::new();for id in candidates{{if self.authorize_{name}(actor,id).await?{{ids.push(id.clone())}}}}Ok(ids)}}
        "#).unwrap();
        self.fragments(&name, actor, resource, request, &arguments, &enumerate)
    }
}
mod fragments;
