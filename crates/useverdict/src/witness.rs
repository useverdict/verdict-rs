use crate::{GroundTerm, Value};

/// Resolve each breadth-first layer before expanding its chosen derivations.
pub(crate) fn decode_witness(
    rows: &[Vec<Value>],
    positive: bool,
    decode: &impl Fn(&serde_json::Value, Value) -> Result<GroundTerm, String>,
) -> Result<Option<Vec<crate::Fact>>, String> {
    use serde_json::Value as Json;
    use std::collections::{BTreeMap, BTreeSet};
    let mut goals = Vec::new();
    let mut edges = Vec::new();
    let mut children = BTreeMap::<String, Vec<usize>>::new();
    let mut frontier = Vec::new();
    for row in rows {
        let [Value::String(vertex), Value::String(raw)] = row.as_slice() else {
            return Err("Invalid proof result".into());
        };
        let array: Vec<Json> = serde_json::from_str(raw).map_err(|e| e.to_string())?;
        let mut pending = array.into_iter().rev().collect::<Vec<_>>();
        let mut parts = Vec::new();
        while let Some(part) = pending.pop() {
            match part {
                Json::Array(items) if items.last().is_some_and(Json::is_array) => {
                    pending.extend(items.into_iter().rev())
                }
                other => parts.push(other),
            }
        }
        // A null premise marks a rule with a comparison or negation.
        // It contributes to the decision but cannot certify a positive proof.
        if positive && parts.iter().any(Json::is_null) {
            if vertex.is_empty() {
                goals.push(Vec::new());
            }
            continue;
        }
        parts.retain(|part| !part.is_null());
        if vertex.is_empty() {
            goals.push(parts);
            continue;
        }
        let (walk, key) = vertex.split_once(':').ok_or("Invalid proof vertex")?;
        if walk.is_empty() || key.is_empty() {
            return Err("Invalid proof vertex".into());
        }
        let mut parents = parts
            .iter()
            .filter_map(Json::as_str)
            .filter(|key| key.split_once(':').is_some_and(|(name, _)| name == walk));
        let index = edges.len();
        if let Some(parent) = parents.next() {
            if parents.next().is_some() {
                return Err("Multiple recursive parents".into());
            }
            children.entry(parent.into()).or_default().push(index);
        } else {
            frontier.push(index);
        }
        let order = Json::Array(parts.clone())
            .to_string()
            .encode_utf16()
            .collect::<Vec<_>>();
        edges.push((vertex.as_str(), parts, order));
    }
    if goals.is_empty() {
        return Ok(None);
    }
    // Choose all winners at a depth before following any outgoing edge.
    let mut chosen = BTreeMap::<&str, usize>::new();
    while !frontier.is_empty() {
        let mut layer = BTreeMap::<&str, usize>::new();
        for index in frontier.drain(..) {
            let (vertex, _, order) = &edges[index];
            if !chosen.contains_key(vertex)
                && layer.get(vertex).is_none_or(|old| order < &edges[*old].2)
            {
                layer.insert(vertex, index);
            }
        }
        for (vertex, index) in layer {
            chosen.insert(vertex, index);
            if let Some(next) = children.get(vertex) {
                frontier.extend(next);
            }
        }
    }
    let mut best = None;
    for goal in &goals {
        let mut stack = goal.iter().rev().collect::<Vec<_>>();
        let mut expanded = BTreeSet::new();
        let mut seen = BTreeSet::new();
        let mut facts = Vec::new();
        while let Some(part) = stack.pop() {
            if let Some(key) = part.as_str() {
                if expanded.insert(key) {
                    let Some(index) = chosen.get(key) else {
                        if positive {
                            facts.clear();
                            break;
                        }
                        return Err("Missing proof derivation".into());
                    };
                    stack.extend(edges[*index].1.iter().rev());
                }
            } else if seen.insert(part.to_string()) {
                facts.push(part);
            }
        }
        let order = serde_json::to_string(&facts)
            .map_err(|e| e.to_string())?
            .encode_utf16()
            .collect::<Vec<_>>();
        let rank = (facts.len(), order);
        if !facts.is_empty() && best.as_ref().is_none_or(|(old, _)| &rank < old) {
            best = Some((rank, facts));
        }
    }
    let mut steps = Vec::new();
    for root in best.map(|(_, facts)| facts).unwrap_or_default() {
        let (name, fields) = root
            .as_array()
            .and_then(|fields| fields.split_first())
            .ok_or("Invalid proof step")?;
        if fields.len() % 2 != 0 {
            return Err("Incomplete proof term".into());
        }
        let mut terms = vec![];
        for pair in fields.chunks_exact(2) {
            let value = if let Some(b) = pair[1].as_bool() {
                Value::Boolean(b)
            } else if let Some(n) = pair[1].as_i64() {
                Value::Int64(n)
            } else {
                Value::String(pair[1].as_str().ok_or("Invalid proof payload")?.into())
            };
            terms.push(decode(&pair[0], value)?);
        }
        steps.push(crate::Fact {
            name: name.as_str().ok_or("Invalid proof predicate")?.into(),
            terms,
        });
    }
    Ok(Some(steps))
}
