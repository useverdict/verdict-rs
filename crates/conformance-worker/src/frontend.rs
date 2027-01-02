use serde::Deserialize;
use serde_json::{Value, json};
use std::collections::BTreeSet;
use useverdict::{
    clause::{Program, Term},
    language,
};

#[derive(Deserialize)]
#[serde(rename_all = "camelCase")]
struct Request {
    id: String,
    op: String,
    policy_vd: String,
    #[serde(default)]
    profile: String,
    #[serde(default)]
    dialect: String,
    #[serde(default)]
    host_mode: String,
}

/// Keep the stream usable even if the compiler panics on a mutated input.
pub fn evaluate(line: &[u8]) -> Option<Value> {
    let request: Request = serde_json::from_slice(line).ok()?;
    if request.op != "frontend" || request.id.is_empty() {
        return None;
    }
    let result = std::panic::catch_unwind(|| {
        let program = if request.host_mode == "mapped" {
            language::compile_mapped(&request.policy_vd)
        } else {
            language::compile(&request.policy_vd)
        }?;
        Ok::<_, String>(describe(&program, &request))
    });
    Some(match result {
        Ok(Ok(description)) => {
            json!({"id":request.id,"ok":true,"accepted":true,"describe":description})
        }
        Ok(Err(message)) => {
            json!({"id":request.id,"ok":true,"accepted":false,"errorMessage":message})
        }
        Err(_) => {
            json!({"id":request.id,"ok":true,"accepted":false,"errorMessage":"compiler panic"})
        }
    })
}

/// Report the metadata available from the compiled clauses and mappings.
fn describe(program: &Program, request: &Request) -> Value {
    let profile = program
        .profile
        .as_deref()
        .unwrap_or(if request.profile.is_empty() {
            "authorization"
        } else {
            &request.profile
        });
    let dialect = program
        .database
        .as_deref()
        .unwrap_or(if request.dialect.is_empty() {
            "postgres"
        } else {
            &request.dialect
        });
    let mut predicates = BTreeSet::new();
    let mut entities = BTreeSet::new();
    let mut actions = BTreeSet::new();
    let mut tables = Vec::new();
    let mut contexts = Vec::new();
    let mut signatures = Vec::new();
    let globals: Vec<_> = program
        .globals
        .iter()
        .map(|(name, ty)| json!({"name":name,"type":ty}))
        .collect();
    let mut types = program.globals.values().collect::<Vec<_>>();
    for ((name, arity), def) in &program.definitions {
        if name.starts_with('#') {
            continue;
        }
        predicates.insert(name.as_str());
        types.extend(&def.types);
        let mut variants = BTreeSet::new();
        if def.declared {
            variants.insert(&def.types);
        }
        for clause in &def.clauses {
            variants.insert(&clause.head.types);
            types.extend(&clause.head.types);
            if profile == "authorization"
                && matches!(name.as_str(), "allow" | "deny")
                && *arity == 3
                && let Some(Term::Literal(ty, value)) = clause.head.terms.get(1)
                && ty == "string"
            {
                actions.insert(value);
            }
        }
        if def.context {
            contexts.push(json!({"predicate":name,"argumentTypes":def.types}));
        }
        for mapping in &def.mappings {
            let columns: Vec<_> = mapping
                .columns
                .iter()
                .map(|(name, ty)| json!({"name":name,"sqlType":ty}))
                .collect();
            let mut table = json!({"tableName":mapping.table,"predicate":name,"columns":columns});
            if let Some(key) = mapping.primary_key.first() {
                table["primaryKey"] = json!(key);
            }
            tables.push(table);
        }
        let variants: Vec<_> = variants
            .into_iter()
            .map(|v| {
                v.iter()
                    .map(|ty| if ty.is_empty() { "any" } else { ty })
                    .collect::<Vec<_>>()
            })
            .collect();
        signatures.push(json!({"predicate":name,"arity":arity,"signatures":variants}));
    }
    entities.extend(
        types
            .into_iter()
            .filter(|ty| ty.starts_with(char::is_uppercase)),
    );
    if profile == "authorization" {
        predicates.insert("authorize");
        let allow = signatures
            .iter()
            .find(|s| s["predicate"] == "allow" && s["arity"] == 3)
            .map(|s| s["signatures"].clone())
            .unwrap_or_else(|| json!([]));
        signatures.push(json!({"predicate":"authorize","arity":3,"signatures":allow}));
        signatures.sort_by_cached_key(|s| s["predicate"].to_string());
    }
    json!({"protocolVersion":1,"dialect":dialect,"profile":profile,"tables":tables,
        "contextPredicates":contexts,"globals":globals,"predicates":predicates,"entityTypes":entities,
        "actions":actions,"predicateSignatures":signatures,"authorizations":[],"dataInvariants":[]})
}
