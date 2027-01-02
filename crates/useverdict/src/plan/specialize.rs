use super::*;

type Signatures = BTreeMap<Relation, Vec<Vec<String>>>;
type Vars = BTreeMap<String, String>;

/// Discover signatures from the base producers upwards. A recursive rule
/// contributes a new variant only after its inputs have a signature.
pub(super) fn expand(program: &Program) -> Result<Option<Program>, String> {
    let mut signatures = Signatures::new();
    for (id, def) in &program.definitions {
        let choices = signatures.entry(id.clone()).or_default();
        for mapping in &def.mappings {
            if !choices.contains(&mapping.types) {
                choices.push(mapping.types.clone());
            }
        }
        for types in &def.context_types {
            if !choices.contains(types) {
                choices.push(types.clone());
            }
        }
        if ((def.context && def.context_types.is_empty())
            || (def.declared && !def.context && def.mappings.is_empty()))
            && !choices.contains(&def.types)
        {
            choices.push(def.types.clone());
        }
    }
    let rules = loop {
        let mut changed = false;
        let mut expanded = BTreeMap::<Relation, Vec<Clause>>::new();
        for (id, def) in &program.definitions {
            for rule in &def.clauses {
                for item in alternatives(rule, &signatures, program)? {
                    let choices = signatures.get_mut(id).unwrap();
                    if !choices.contains(&item.head.types) {
                        choices.push(item.head.types.clone());
                        changed = true;
                    }
                    expanded.entry(id.clone()).or_default().push(item);
                }
            }
        }
        if !changed {
            break expanded;
        }
    };
    if signatures.values().all(|choices| choices.len() < 2) {
        return Ok(None);
    }
    let mut result = program.clone();
    for (id, def) in &program.definitions {
        let choices = &signatures[id];
        let mut union = def.clone();
        union.clauses.clear();
        if choices.len() < 2 {
            union.clauses = rules.get(id).cloned().unwrap_or_default();
            result.definitions.insert(id.clone(), union);
            continue;
        }
        union.mappings.clear();
        union.declared = false;
        union.context = false;
        union.context_types.clear();
        for (index, types) in choices.iter().enumerate() {
            let variant = variant(id, index);
            let mut source = Definition {
                types: types.clone(),
                declared: def.declared && def.types == *types,
                context: def.context_types.contains(types)
                    || (def.context && def.context_types.is_empty() && def.types == *types),
                context_types: def
                    .context_types
                    .iter()
                    .filter(|t| *t == types)
                    .cloned()
                    .collect(),
                mappings: def
                    .mappings
                    .iter()
                    .filter(|m| m.types == *types)
                    .cloned()
                    .collect(),
                ..Definition::default()
            };
            for rule in rules
                .get(id)
                .into_iter()
                .flatten()
                .filter(|r| r.head.types == *types)
            {
                let mut item = rule.clone();
                item.head.relation = variant.clone();
                source.clauses.push(item);
            }
            result.definitions.insert(variant.clone(), source);
            let head = Atom {
                relation: id.clone(),
                terms: (0..id.1).map(|i| Term::Var(format!("v{i}"))).collect(),
                types: types.clone(),
            };
            union.clauses.push(Clause {
                joins: vec![Atom {
                    relation: variant,
                    ..head.clone()
                }],
                head,
                ..Clause::default()
            });
        }
        result.definitions.insert(id.clone(), union);
    }
    for invariant in &mut result.invariants {
        for atom in invariant
            .body
            .atoms_mut()
            .chain(invariant.conclusion.iter_mut())
            .chain(invariant.violation.atoms_mut())
        {
            if let Some(choices) = signatures.get(&atom.relation)
                && choices.len() > 1
                && let Some(i) = choices.iter().position(|types| *types == atom.types)
            {
                atom.relation = variant(&atom.relation, i);
            }
        }
    }
    result.stratify()?;
    Ok(Some(result))
}

fn variant(id: &Relation, index: usize) -> Relation {
    (format!("{}#{index}", id.0), id.1)
}

/// Carry variable types through the positive body. Compatible negative
/// variants are conjunctive exclusions, never alternative grants.
fn alternatives(
    rule: &Clause,
    signatures: &Signatures,
    program: &Program,
) -> Result<Vec<Clause>, String> {
    let mut initial = Vars::new();
    for (term, ty) in rule.head.terms.iter().zip(&rule.head.types) {
        if let Some(name) = term.variable().filter(|_| concrete(ty)) {
            initial.insert(name.into(), ty.clone());
        }
    }
    let mut branches = vec![(rule.clone(), initial)];
    for (index, atom) in rule.joins.iter().enumerate() {
        let choices = &signatures[&atom.relation];
        let mut next = Vec::new();
        for (branch, vars) in branches {
            for (i, types) in choices.iter().enumerate() {
                let mut vars = vars.clone();
                if !matches_types(atom, types, &mut vars) {
                    continue;
                }
                let mut item = branch.clone();
                if choices.len() > 1 {
                    item.joins[index].relation = variant(&atom.relation, i);
                }
                item.joins[index].types.clone_from(types);
                next.push((item, vars));
                if next.len() > 4096 {
                    return Err("too many typed alternatives".into());
                }
            }
        }
        branches = next;
    }
    let mut result = Vec::new();
    for (mut item, mut vars) in branches {
        item.infer_equalities(&program.globals, &mut vars);
        for (term, ty) in item.head.terms.iter().zip(&mut item.head.types) {
            if let Some(known) = term.variable().and_then(|name| vars.get(name)) {
                ty.clone_from(known);
            }
        }
        item.tests.clear();
        for test in &rule.tests {
            let Test::Not(atom) = test else {
                item.tests.push(test.clone());
                continue;
            };
            let choices = &signatures[&atom.relation];
            for (i, types) in choices.iter().enumerate() {
                if matches_types(atom, types, &mut vars.clone()) {
                    let mut child = atom.clone();
                    if choices.len() > 1 {
                        child.relation = variant(&atom.relation, i);
                    }
                    child.types.clone_from(types);
                    item.tests.push(Test::Not(child));
                }
            }
        }
        item.recursive = false;
        result.push(item);
    }
    Ok(result)
}

fn matches_types(atom: &Atom, types: &[String], vars: &mut Vars) -> bool {
    for ((term, declared), ty) in atom.terms.iter().zip(&atom.types).zip(types) {
        if !compatible(declared, ty) {
            return false;
        }
        if let Some(name) = term.variable().filter(|_| concrete(ty)) {
            if vars.get(name).is_some_and(|prior| prior != ty) {
                return false;
            }
            vars.insert(name.into(), ty.clone());
        }
    }
    true
}
