use super::*;

/// Propagate physical types along variable bindings. Mixed UUID/text
/// producers meet at a text boundary, while unrelated relations keep
/// their native columns even when they share a logical identity type.
pub(super) fn infer(program: &Program) -> BTreeMap<Relation, Vec<bool>> {
    let mut types = BTreeMap::<Relation, Vec<Option<bool>>>::new();
    for (id, def) in &program.definitions {
        let mut columns = vec![None; id.1];
        for mapping in &def.mappings {
            for (column, (_, storage)) in columns.iter_mut().zip(&mapping.columns) {
                merge(column, storage == "uuid");
            }
        }
        if def.context && def.mappings.is_empty() {
            columns.fill(Some(false));
        }
        types.insert(id.clone(), columns);
    }
    loop {
        let mut changed = false;
        for (id, def) in &program.definitions {
            let mut columns = types[id].clone();
            for rule in &def.clauses {
                for (column, term) in columns.iter_mut().zip(&rule.head.terms) {
                    let Some(name) = term.variable() else {
                        if matches!(term, Term::Wildcard) {
                            continue;
                        }
                        if !matches!(term, Term::Literal(ty, _) if !primitive(ty)) {
                            merge(column, false);
                        }
                        continue;
                    };
                    for atom in &rule.joins {
                        for (term, storage) in atom.terms.iter().zip(&types[&atom.relation]) {
                            if term.variable() == Some(name) {
                                if let Some(uuid) = storage {
                                    merge(column, *uuid);
                                }
                            }
                        }
                    }
                }
            }
            if columns != types[id] {
                types.insert(id.clone(), columns);
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }
    types
        .into_iter()
        .map(|(id, fields)| {
            (
                id,
                fields
                    .into_iter()
                    .map(|field| field == Some(true))
                    .collect(),
            )
        })
        .collect()
}

fn merge(column: &mut Option<bool>, uuid: bool) {
    *column = Some(column.unwrap_or(true) && uuid);
}
