use serde::Deserialize;
use serde_json::{Value, json};
use std::collections::{BTreeMap, BTreeSet};
use useverdict::clause::{Clause, Relation, Term, Test};
use useverdict::language::{ParseOptions, Program, Signatures, parse_program, signatures};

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
    #[serde(default)]
    ignore_database_directives: bool,
    #[serde(default)]
    synthesize_undeclared_facts: bool,
}

/// A rejected program is a successful protocol response.
pub fn evaluate(line: &[u8]) -> Option<Value> {
    let request: Request = serde_json::from_slice(line).ok()?;
    if request.op != "frontend" || request.id.is_empty() {
        return None;
    }
    let options = ParseOptions {
        host_mode: &request.host_mode,
        profile: &request.profile,
        dialect: &request.dialect,
        ignore_database_directives: request.ignore_database_directives,
        synthesize_undeclared_facts: request.synthesize_undeclared_facts,
    };
    let result =
        parse_program(&request.policy_vd, options).and_then(|program| describe(&program, &request));
    Some(match result {
        Ok(description) => {
            json!({"id":request.id,"ok":true,"accepted":true,"describe":description})
        }
        Err(message) => json!({"id":request.id,"ok":true,"accepted":false,"errorMessage":message}),
    })
}

/// Describe public relations before exposing any compiler-generated helpers.
fn describe(program: &Program, request: &Request) -> Result<Value, String> {
    let clauses = &program.program;
    let profile = clauses.profile.as_deref().unwrap_or("authorization");
    let auth = profile == "authorization";
    let logical = matches!(request.host_mode.as_str(), "managed" | "test");
    let dialect = if request.dialect == "sqlite" {
        "sqlite"
    } else {
        clauses.database.as_deref().unwrap_or("postgres")
    };
    let mut tables = Vec::new();
    let mut contexts = Vec::new();
    let mut variants = program.signatures.clone();
    for declaration in &program.declarations {
        let name = &declaration.relation.0;
        let source = &declaration.mapping;
        if declaration.context {
            contexts.push(json!({"predicate":name,"argumentTypes":source.types}));
        } else if !logical {
            let implicit = source.table.is_empty();
            let columns: Vec<_> = if implicit {
                source
                    .types
                    .iter()
                    .enumerate()
                    .map(|(i, ty)| {
                        let storage = match ty.as_str() {
                            "int" => "bigint",
                            "boolean" | "timestamptz" => ty,
                            _ => "text",
                        };
                        json!({"name":format!("c{i}"),"sqlType":storage})
                    })
                    .collect()
            } else {
                source
                    .columns
                    .iter()
                    .map(|(col, ty)| json!({"name":col,"sqlType":ty}))
                    .collect()
            };
            let table = if implicit { name } else { &source.table };
            let mut entry = json!({"tableName":table,"predicate":name,"columns":columns});
            if let Some(key) = source.primary_key.first() {
                entry["primaryKey"] = json!(key);
            }
            tables.push(entry);
        }
    }
    tables.sort_by_cached_key(|t| {
        (
            t["tableName"].to_string(),
            t["predicate"].to_string(),
            t.to_string(),
        )
    });
    contexts.sort_by_cached_key(|c| (c["predicate"].to_string(), c.to_string()));
    let globals: Vec<_> = clauses
        .globals
        .iter()
        .map(|(name, ty)| json!({"name":name,"type":ty}))
        .collect();
    let mut predicates = BTreeSet::new();
    let mut actions = BTreeSet::new();
    for (relation, def) in &clauses.definitions {
        if !relation.0.starts_with(['@', '#']) {
            predicates.insert(relation.0.clone());
        }
        if auth && relation.1 == 3 && matches!(relation.0.as_str(), "allow" | "deny") {
            for clause in &def.clauses {
                if let Term::Literal(ty, value) = &clause.head.terms[1] {
                    if ty == "string" {
                        actions.insert(value);
                    }
                }
            }
        }
    }
    let authorizations = if auth {
        authorizations(program, &variants)?
    } else {
        vec![]
    };
    if auth {
        predicates.insert("authorize".into());
        let allow = variants
            .get(&("allow".into(), 3))
            .cloned()
            .unwrap_or_default();
        variants.insert(("authorize".into(), 3), allow);
    }
    let signatures: Vec<_> = variants
        .into_iter()
        .filter(|((name, _), _)| predicates.contains(name))
        .map(|((name, arity), types)| {
            let types: BTreeSet<_> = types
                .into_iter()
                .map(|signature| {
                    signature
                        .into_iter()
                        .map(|ty| if ty.is_empty() { "any".into() } else { ty })
                        .collect::<Vec<_>>()
                })
                .collect();
            json!({"predicate":name,"arity":arity,"signatures":types})
        })
        .collect();
    let data_invariants: Vec<_> = program
        .data_invariants
        .iter()
        .map(|item| {
            let mut entry = json!({"id":item.id, "rule":item.rule, "predicates":item.predicates,
            "contextPredicates":item.context_predicates});
            if let Some(label) = &item.label {
                entry["label"] = json!(label);
            }
            if let Some(rationale) = &item.rationale {
                entry["rationale"] = json!(rationale);
            }
            entry
        })
        .collect();
    Ok(
        json!({"dataInvariants":data_invariants,"protocolVersion":1,"dialect":dialect,"profile":profile,"tables":tables,
        "contextPredicates":contexts,"globals":globals,"predicates":predicates,"entityTypes":program.entity_types,
        "actions":actions,"predicateSignatures":signatures,"authorizations":authorizations}),
    )
}

#[derive(Clone, Default)]
struct Domain {
    open: bool,
    values: BTreeSet<String>,
}

impl Domain {
    fn union(&mut self, other: Self) -> bool {
        let changed = other.open && !self.open || !other.values.is_subset(&self.values);
        self.open |= other.open;
        self.values.extend(other.values);
        changed
    }
    fn intersect(&mut self, other: &Self) {
        if self.open {
            *self = other.clone();
        } else if !other.open {
            self.values.retain(|v| other.values.contains(v));
        }
    }
    fn literal(term: &Term) -> Self {
        match term {
            Term::Literal(ty, value) if ty == "string" => Self {
                open: false,
                values: BTreeSet::from([value.clone()]),
            },
            _ => Self {
                open: true,
                ..Default::default()
            },
        }
    }
}

type Domains = BTreeMap<(Relation, usize), Domain>;

/// Equality aliases and positive joins constrain the same action variable.
fn domain(clause: &Clause, term: &Term, domains: &Domains) -> Domain {
    let Some(name) = term.variable() else {
        return Domain::literal(term);
    };
    let mut aliases = BTreeSet::from([name]);
    loop {
        let count = aliases.len();
        for test in &clause.tests {
            if let Test::Compare(Term::Var(a), op, Term::Var(b)) = test {
                if op == "=" && (aliases.contains(a.as_str()) || aliases.contains(b.as_str())) {
                    aliases.extend([a.as_str(), b.as_str()]);
                }
            }
        }
        if aliases.len() == count {
            break;
        }
    }
    let mut result = Domain {
        open: true,
        ..Default::default()
    };
    let matches = |t: &Term| t.variable().is_some_and(|v| aliases.contains(v));
    for atom in &clause.joins {
        for (i, arg) in atom.terms.iter().enumerate() {
            if matches(arg) {
                result.intersect(
                    domains
                        .get(&(atom.relation.clone(), i))
                        .unwrap_or(&Domain::default()),
                );
            }
        }
    }
    for test in &clause.tests {
        if let Test::Compare(a, op, b) = test {
            if op == "=" {
                for (left, right) in [(a, b), (b, a)] {
                    if matches(left) && right.variable().is_none() {
                        result.intersect(&Domain::literal(right));
                    }
                }
            }
        }
    }
    for (arg, choices) in &clause.literal_filters {
        if matches(arg) {
            let mut choice = Domain::default();
            for value in choices {
                choice.union(Domain::literal(value));
            }
            result.intersect(&choice);
        }
    }
    result
}

/// Compute finite string domains to a fixed point, then group grants by endpoint types.
fn authorizations(program: &Program, variants: &Signatures) -> Result<Vec<Value>, String> {
    let clauses = &program.program;
    let allow = ("allow".to_owned(), 3);
    let Some(grants) = clauses.definitions.get(&allow) else {
        return Ok(vec![]);
    };
    let mut domains = Domains::new();
    for declaration in &program.declarations {
        for (i, ty) in declaration.mapping.types.iter().enumerate() {
            if ty == "string" {
                domains
                    .entry((declaration.relation.clone(), i))
                    .or_default()
                    .open = true;
            }
        }
    }
    loop {
        let mut changed = false;
        for (relation, def) in &clauses.definitions {
            for clause in &def.clauses {
                for (i, term) in clause.head.terms.iter().enumerate() {
                    if variants[relation].iter().any(|types| types[i] == "string") {
                        let next = domain(clause, term, &domains);
                        changed |= domains
                            .entry((relation.clone(), i))
                            .or_default()
                            .union(next);
                    }
                }
            }
        }
        if !changed {
            break;
        }
    }
    let mut groups = BTreeMap::<_, Domain>::new();
    for clause in &grants.clauses {
        let actions = domain(clause, &clause.head.terms[1], &domains);
        for types in signatures(clause, variants)? {
            let public = |i: usize| {
                if types[i].is_empty() {
                    "any".to_owned()
                } else {
                    types[i].clone()
                }
            };
            groups
                .entry((public(0), public(2)))
                .or_default()
                .union(actions.clone());
        }
    }
    Ok(groups.into_iter().filter(|(_,d)| d.open || !d.values.is_empty()).map(|((actor,resource),d)| {
        json!({"actorType":actor,"resourceType":resource,"actions":d.values,"openAction":d.open})
    }).collect())
}

#[cfg(test)]
mod tests {
    use super::*;

    fn frontend(source: &str, mode: &str) -> Value {
        let frame = json!({"id":"test","op":"frontend","policyVd":source,"hostMode":mode});
        evaluate(&serde_json::to_vec(&frame).unwrap()).unwrap()
    }

    #[test]
    fn invariant_metadata_preserves_source_and_assumption_ordinals() {
        let source = r#"
            @database("sqlite");
            @context seen: declare active(User);
            @context declare has_attribute(User, string, int);
            const $limit = 18;
            ignored: assume (active(u) and active(v));
            @data_invariant("age limit") check: assume not not active(u:User)
                if active(u) and gt(u.age, $limit);
            assume active(u);
            @data_invariant("") assume not (active(User:"a b") and active(User:"42"));
        "#;
        for mode in ["", "mapped", "test"] {
            let response = frontend(source, mode);
            assert_eq!(response["accepted"], true, "{response}");
            assert_eq!(
                response["describe"]["dataInvariants"],
                json!([
                    {"id":"check","label":"check","rationale":"age limit",
                     "rule":"assume active(u:User) if active(u) and u.age > $limit",
                     "predicates":["active","has_attribute"],"contextPredicates":["active","has_attribute"]},
                    {"id":"#assume_4","rule":"assume not (active(User:\"a b\") and active(User:42))",
                     "predicates":["active"],"contextPredicates":["active"]}
                ])
            );
        }
        let managed = frontend(&source.replace(r#"@database("sqlite");"#, ""), "managed");
        assert_eq!(managed["accepted"], true, "{managed}");
        assert_eq!(
            frontend("p(1);", "")["describe"]["dataInvariants"],
            json!([])
        );
    }

    #[test]
    fn invariant_checks_each_branch_and_declaration_signature() {
        let source = r#"declare p(User); declare p(int); declare q(int);
            @data_invariant assume q(x) if (p(x) or q(x)) and x >= 0;"#;
        let result = frontend(source, "");
        assert_eq!(result["accepted"], true, "{result}");
        assert_eq!(
            result["describe"]["dataInvariants"][0]["rule"],
            "assume q(x) if p(x) and x >= 0 or q(x) and x >= 0"
        );
        for invalid in [
            "assume p(x);",
            "assume p(x) and p(y) if p(x) and p(y);",
            "assume not (p(x) or p(y));",
            "assume not (p(x) and not p(y));",
            "assume not p(x) if p(x) or q(y);",
            "assume not p(x) if not p(x);",
            "assume not p(x:User) if q(x:int);",
            "assume not p(x:User) if q(x);",
            "assume not p(x) if q(x) and x = true;",
            "assume not p(x:User) if p(x) and x < User:a;",
            "assume not p($runtime);",
            "assume not p($unknown);",
            "assume not missing(x);",
            "assume not derived(x);",
            "assume not allow(x);",
            "assume not deny(x);",
            "assume not authorize(x);",
            "assume not p(x) #tag;",
            "assume not p(x)",
            "() assume not p(x);",
            "(1) assume not p(x);",
            r#"("a", "b") assume not p(x);"#,
        ] {
            let source = format!(
                "declare p(User); declare p(int); declare q(int); declare allow(int); declare deny(int); declare $runtime: int; derived(x) if q(x); @data_invariant {invalid}"
            );
            for mode in ["", "managed", "test"] {
                assert_eq!(
                    frontend(&source, mode)["accepted"],
                    false,
                    "{mode}: {invalid}"
                );
            }
        }
        for source in [
            r#"invariant "old" {}"#,
            "@tag(#a) { declare p(int); @data_invariant assume not p(x); }",
        ] {
            assert_eq!(frontend(source, "")["accepted"], false, "{source}");
        }
    }

    #[test]
    fn labels_apply_before_statement_dispatch_and_share_root_scope() {
        let source = r#"
            @profile("general"); @database("sqlite");
            @table("t", id: "integer") @primary_key("id") @where(id > 0) d1: declare p(int);
            @context d2: declare q(int);
            g: declare $value: int; k: const $one = 1;
            a: assume p(x) if q(x);
            v: verify "proof" { assert p(1); }
            t: test "example" { assert p(1); }
            @tag(#policy) { rule: r(x) if p(x); }
            l1: verify(1); l2: query(1); l3: commit(1); l4: assume(1);
            delete: test(1); declare: const(1);
        "#;
        let response = frontend(source, "mapped");
        assert_eq!(response["accepted"], true, "{response}");
        assert_eq!(frontend("d: declare p(int);", "")["accepted"], true);
        for invalid in [
            "l: commit {}",
            "l: delete p(1);",
            "l: let $x = 1;",
            "l: query {}",
            "l: assert p(1);",
            "l: p(1)?;",
            "l: @tag(#a) { p(1); }",
            "@tag(#a) { p(1); dangling: }",
            r#"l: @profile("general") p(1);"#,
            r#"l: @database("sqlite") p(1);"#,
            "l: declare p(int); @tag(#x) { l: q(1); }",
            r#"l: test "ok" {} l: verify "ok" {}"#,
            r#"@tag(#x) { l: test "ok" {} }"#,
            r#"@tag(#x) { l: verify "ok" {} }"#,
            "@tag(#x) { l: assume p(x); }",
            "l: const $x = 1; @data_invariant l: assume not p(1);",
        ] {
            assert_eq!(frontend(invalid, "")["accepted"], false, "{invalid}");
        }
    }
}
