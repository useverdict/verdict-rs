use serde_json::{Value as Json, json};
use std::collections::BTreeMap;
use useverdict::{Fact, GroundTerm, Value};
pub fn text(v: &Json) -> Result<&str, String> {
    v.as_str().ok_or_else(|| "Expected string".into())
}
pub fn array(v: &Json) -> Result<&[Json], String> {
    v.as_array()
        .map(Vec::as_slice)
        .ok_or_else(|| "Expected array".into())
}
pub fn term(v: &Json) -> Result<GroundTerm, String> {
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
pub fn wire(v: &GroundTerm) -> Json {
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
pub fn terms(v: &Json) -> Result<Vec<GroundTerm>, String> {
    array(v)?.iter().map(term).collect()
}
pub fn fact(v: &Json) -> Result<Fact, String> {
    Ok(Fact {
        name: text(v.get("relation").unwrap_or(&v["predicate"]))?.into(),
        terms: terms(&v["terms"])?,
    })
}
pub fn groups(values: &[GroundTerm]) -> BTreeMap<&str, Vec<GroundTerm>> {
    let mut groups = BTreeMap::<_, Vec<_>>::new();
    for value in values {
        groups
            .entry(value.type_name())
            .or_default()
            .push(value.clone());
    }
    groups
}
pub fn canonical(mut values: Vec<Vec<GroundTerm>>) -> Vec<Vec<Json>> {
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

pub type PairGroups = BTreeMap<(String, String), Vec<(GroundTerm, GroundTerm)>>;
pub fn pair_groups(op: &Json) -> Result<PairGroups, String> {
    let mut groups = PairGroups::new();
    for pair in array(&op["pairs"])? {
        let [a, r] = array(pair)? else {
            return Err("Expected actor and resource".into());
        };
        let (a, r) = (term(a)?, term(r)?);
        groups
            .entry((a.type_name().into(), r.type_name().into()))
            .or_default()
            .push((a, r));
    }
    Ok(groups)
}

/// Serialize the selected certificate with source metadata only when cited.
pub fn proof_result(
    stmt: &useverdict::sqlite::Statement,
    rows: &[Vec<Value>],
) -> Result<Json, String> {
    let witness = stmt.proof_witness(rows)?.unwrap_or_default();
    let steps=witness.steps.iter().map(|step|{
        let mut value=json!({"predicate":step.fact.name,"terms":step.fact.terms.iter().map(wire).collect::<Vec<_>>()});
        if let Some(id)=&step.assumed_by {value["assumedBy"]=json!(id);}
        value
    }).collect::<Vec<_>>();
    let mut result = json!({"kind":"proof","value":!rows.is_empty(),"steps":steps});
    if !witness.assumptions.is_empty() {
        result["assumptions"] = Json::Array(
            witness
                .assumptions
                .iter()
                .map(|source| {
                    let mut value = json!({"id":source.id,"rule":source.rule});
                    if let Some(label) = &source.label {
                        value["label"] = json!(label);
                    }
                    if let Some(rationale) = &source.rationale {
                        value["rationale"] = json!(rationale);
                    }
                    value
                })
                .collect(),
        );
    }
    Ok(result)
}
