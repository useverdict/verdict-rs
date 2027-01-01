use super::*;

type Key = (Relation, Vec<Option<Term>>);

/// Intern policy literals before counting uses. Each state is visited once,
/// including recursive calls that change a literal argument.
pub(super) fn slice(
    program: &Program,
    root: &Relation,
    deny: Option<&Relation>,
    demand: &Demand,
) -> Result<Option<Program>, String> {
    let literals = demand
        .iter()
        .map(|slot| match slot.as_ref()?.value {
            Expr::Text(ref text) if slot.as_ref()?.ty() == "string" => {
                Some(Term::Literal("string".into(), text.clone()))
            }
            _ => None,
        })
        .collect::<Vec<_>>();
    let mut ids = BTreeMap::<Key, Relation>::new();
    let mut states = Vec::new();
    for id in std::iter::once(root).chain(deny) {
        let key = (id.clone(), literals.clone());
        ids.insert(key.clone(), id.clone());
        states.push(key);
    }
    let mut definitions = BTreeMap::new();
    let mut split = false;
    let mut index = 0;
    while index < states.len() {
        let (relation, known) = states[index].clone();
        index += 1;
        let Some(original) = program.definitions.get(&relation) else {
            continue;
        };
        let id = ids[&(relation.clone(), known.clone())].clone();
        let mut def = original.clone();
        def.clauses.retain_mut(|rule| {
            let mut vars = BTreeMap::new();
            for (term, value) in rule.head.terms.iter().zip(&known) {
                let Some(value) = value else { continue };
                match term {
                    Term::Literal(..) if term != value => return false,
                    Term::Var(name)
                        if vars
                            .insert(name.clone(), value.clone())
                            .is_some_and(|old| old != *value) =>
                    {
                        return false;
                    }
                    _ => (),
                }
            }
            rule.head.relation = id.clone();
            rule.recursive = false;
            for atom in rule.atoms_mut().skip(1) {
                let values = atom
                    .terms
                    .iter()
                    .map(|term| match term {
                        Term::Literal(ty, _) if ty == "string" => Some(term.clone()),
                        Term::Var(name) => vars.get(name).cloned(),
                        _ => None,
                    })
                    .collect::<Vec<_>>();
                // A producer with a variable head still needs the caller's
                // equality. Reuse its physical scan across those demands.
                let mut values = values;
                let target = &program.definitions[&atom.relation];
                for (i, value) in values.iter_mut().enumerate() {
                    if target.clauses.is_empty()
                        || target
                            .clauses
                            .iter()
                            .any(|c| !matches!(c.head.terms[i], Term::Literal(..)))
                    {
                        *value = None;
                    }
                }
                let key = (atom.relation.clone(), values);
                if let Some(existing) = ids.get(&key) {
                    atom.relation = existing.clone();
                    continue;
                }
                let mut target = atom.relation.clone();
                if ids.values().any(|existing| existing == &target) {
                    split = true;
                    target.0.push_str(&format!("#slice_{}", states.len()));
                }
                ids.insert(key.clone(), target.clone());
                states.push(key);
                atom.relation = target;
            }
            true
        });
        definitions.insert(id, def);
    }
    if !split {
        return Ok(None);
    }
    let mut result = Program {
        definitions,
        ..program.clone()
    };
    result.stratify()?;
    Ok(Some(result))
}
