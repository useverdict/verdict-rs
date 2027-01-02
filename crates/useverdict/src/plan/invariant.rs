//! Chase typed dependencies before demand slicing. Inferred atoms are used
//! for containment proofs only and never become additional SQL scans.
use super::*;
use crate::clause::{Evidence, Invariant};

type Bindings = BTreeMap<String, Term>;

/// Apply only active dependencies. An empty context disables its assumptions
/// even when a table supplies rows of the same public predicate.
pub(super) fn optimize(program: &Program, request: &Request) -> Option<Program> {
    if program.invariants.is_empty() {
        return None;
    }
    let normalized = dependencies(program, request)
        .into_iter()
        .map(normalize)
        .collect::<Vec<_>>();
    let deps = normalized.iter().collect::<Vec<_>>();
    if deps.is_empty() {
        return None;
    }
    let mut result = program.clone();
    let mut denied = Vec::new();
    for (id, def) in &mut result.definitions {
        def.clauses.retain_mut(|rule| {
            if rule.joins.is_empty() || rule.recursive || !rule.literal_filters.is_empty() {
                return true;
            }
            let mut base = rule.clone();
            let mut serial = 0;
            for atom in &mut base.joins {
                for term in &mut atom.terms {
                    if *term == Term::Wildcard {
                        serial += 1;
                        *term = Term::Var(format!("#w{serial}"));
                    }
                }
            }
            let mut proof = chase(base, &deps, false);
            if !proof.conflict && deps.iter().any(|d| d.conclusion.is_some()) {
                let closure = chase(proof.rule.clone(), &deps, true);
                if closure.conflict && !closure.rule.evidence.is_empty() {
                    proof = closure;
                }
            }
            if proof.conflict && !proof.rule.evidence.is_empty() {
                if predicate_name(id) == "deny" {
                    denied.extend(proof.rule.evidence);
                }
                return false;
            }
            if proof.conflict || !safe(&proof.rule) {
                return true;
            }
            let mut candidate = proof.rule;
            if !candidate.evidence.is_empty() {
                let mut seen = Vec::new();
                candidate.joins.retain(|atom| {
                    if seen.contains(atom) {
                        return false;
                    }
                    seen.push(atom.clone());
                    true
                });
            }
            elide(program, &deps, &mut candidate);
            if !candidate.evidence.is_empty() {
                *rule = candidate;
            }
            true
        });
        if def.clauses.len() > 1 {
            let rules = def.clauses.clone();
            let mut removed = BTreeSet::new();
            let mut index = 0;
            def.clauses.retain(|rule| {
                let i = index;
                index += 1;
                if rule.recursive || rule.joins.is_empty() {
                    return true;
                }
                let proof = chase(rule.clone(), &deps, true);
                if proof.conflict || proof.rule.evidence.is_empty() {
                    return true;
                }
                let subsumed = rules.iter().enumerate().any(|(j, other)| {
                    j != i
                        && !removed.contains(&j)
                        && !other.recursive
                        && other.literal_filters.is_empty()
                        && (j < i || other.evidence.is_empty())
                        && subsumes(other, &proof.rule)
                });
                // A removed arm cannot justify deleting its equivalent successor.
                if subsumed {
                    removed.insert(i);
                }
                !subsumed
            });
        }
    }
    if request.predicate == "authorize" {
        prune_denies(&mut result, &deps, denied);
    }
    Some(result)
}

fn dependencies<'a>(program: &'a Program, request: &Request) -> Vec<&'a Invariant> {
    program
        .invariants
        .iter()
        .filter(|d| {
            (d.denial || d.equality.is_some() || d.conclusion.is_some())
                && d.body
                    .tests
                    .iter()
                    .all(|t| matches!(t,Test::Compare(_,op,_) if op=="=" || op=="!="))
                && d.body.joins.iter().chain(d.conclusion.iter()).all(|a| {
                    let def = &program.definitions[&a.relation];
                    let key = (predicate_name(&a.relation).to_owned(), a.relation.1);
                    if !def.context && !def.context_types.contains(&a.types) {
                        return true;
                    }
                    if let Some(mode) = program.context_modes.get(&key) {
                        return *mode == crate::client::ContextMode::Present;
                    }
                    !def.context
                        || request.context.iter().any(|(name, row)| {
                            name == predicate_name(&a.relation)
                                && row.len() == a.relation.1
                                && def.accepts_context(row)
                        })
                })
        })
        .collect::<Vec<_>>()
}

/// Resolve equality aliases that are absent from the positive relational body.
/// Keep comparisons between bound variables as match requirements.
fn normalize(dep: &Invariant) -> Invariant {
    let mut dep = dep.clone();
    let bound = dep
        .body
        .joins
        .iter()
        .flat_map(|a| &a.terms)
        .filter_map(Term::variable)
        .map(str::to_owned)
        .collect::<BTreeSet<_>>();
    loop {
        let alias = dep.body.tests.iter().find_map(|test| {
            let Test::Compare(a, op, b) = test else {
                return None;
            };
            if op != "=" {
                return None;
            }
            [(a, b), (b, a)]
                .into_iter()
                .find(|(x, y)| {
                    x.variable().is_some_and(|v| !bound.contains(v))
                        && y.variable().is_none_or(|v| bound.contains(v))
                })
                .map(|(x, y)| (x.clone(), y.clone()))
        });
        let Some((from, to)) = alias else {
            break;
        };
        let replace = |t: &mut Term| {
            if *t == from {
                *t = to.clone();
            }
        };
        for atom in dep.conclusion.iter_mut() {
            for term in &mut atom.terms {
                replace(term);
            }
        }
        if let Some((a, b)) = &mut dep.equality {
            replace(a);
            replace(b);
        }
        for test in &mut dep.body.tests {
            if let Test::Compare(a, _, b) = test {
                replace(a);
                replace(b);
            }
        }
    }
    dep
}

/// An eliminated scan must be reconstructible from the remaining bindings.
/// A context scan additionally needs a nonempty witness forced by an EGD.
fn elide(program: &Program, deps: &[&Invariant], rule: &mut Clause) {
    let mut i = 0;
    while i < rule.joins.len() {
        let atom = rule.joins[i].clone();
        let def = &program.definitions[&atom.relation];
        if (!def.declared && def.mappings.is_empty()) || !def.clauses.is_empty() {
            i += 1;
            continue;
        }
        let mut rest = rule.clone();
        rest.joins.remove(i);
        if !safe(&rest) {
            i += 1;
            continue;
        }
        let mut trial = rest.clone();
        if def.context {
            if atom.terms.len() != 1 || !def.mappings.is_empty() {
                i += 1;
                continue;
            }
            let mut witness = atom.clone();
            witness.terms[0] = Term::Var("#context".into());
            trial.joins.push(witness);
        }
        let proof = chase(trial, deps, true);
        let mut needed = vec![atom.clone()];
        let mut selected = Vec::new();
        if !proof.conflict && proof.rule.joins.contains(&atom) {
            for step in proof.trace.iter().rev() {
                if needed.contains(&step.fact) {
                    needed.extend(step.premises.clone());
                    selected.push(Evidence {
                        source: step.source.clone(),
                        premises: step.premises.clone(),
                        fact: (!step.equality || (def.context && step.fact == atom))
                            .then(|| step.fact.clone()),
                    });
                }
            }
        }
        if selected.is_empty() {
            i += 1;
            continue;
        }
        rest.evidence.extend(selected.into_iter().rev());
        if safe(&rest) && order_evidence(&mut rest) {
            *rule = rest;
        } else {
            i += 1;
        }
    }
}

/// Keep certificates topologically ordered, rejecting circular support.
fn order_evidence(rule: &mut Clause) -> bool {
    let mut known = rule.joins.clone();
    let mut pending = std::mem::take(&mut rule.evidence);
    let inferred = pending
        .iter()
        .filter_map(|e| e.fact.clone())
        .collect::<Vec<_>>();
    while !pending.is_empty() {
        let Some(i) = pending.iter().position(|e| {
            e.premises
                .iter()
                .all(|atom| known.contains(atom) || !inferred.contains(atom))
        }) else {
            return false;
        };
        let item = pending.remove(i);
        if let Some(atom) = &item.fact {
            known.push(atom.clone());
        }
        rule.evidence.push(item);
    }
    true
}

fn safe(rule: &Clause) -> bool {
    let bound = rule
        .joins
        .iter()
        .flat_map(|a| &a.terms)
        .filter_map(Term::variable)
        .chain(rule.equalities.iter().map(|(v, _)| v.as_str()))
        .collect::<BTreeSet<_>>();
    let valid = |t: &Term| t.variable().is_none_or(|v| bound.contains(v));
    rule.head
        .terms
        .iter()
        .enumerate()
        .all(|(i, t)| rule.unbound.contains(&i) || valid(t))
        && rule.tests.iter().all(|t| match t {
            Test::Compare(a, _, b) => valid(a) && valid(b),
            Test::Not(a) => a.terms.iter().all(valid),
        })
        && rule
            .evidence
            .iter()
            .filter_map(|e| e.fact.as_ref())
            .all(|a| a.terms.iter().all(valid))
}

struct Inference {
    source: crate::clause::DataInvariant,
    fact: Atom,
    premises: Vec<Atom>,
    equality: bool,
}
struct Chase {
    rule: Clause,
    conflict: bool,
    trace: Vec<Inference>,
}

/// Restart after substitution. Exhausting the search budget only loses
/// opportunities to rewrite, never establishes a contradiction.
fn chase(rule: Clause, deps: &[&Invariant], full: bool) -> Chase {
    let mut result = Chase {
        rule,
        conflict: false,
        trace: vec![],
    };
    let mut fuel = 100_000;
    'restart: while fuel > 0 {
        fuel -= 1;
        for test in result.rule.tests.clone() {
            if let Test::Compare(a, op, b) = test {
                if inconsistent(&a, &op, &b) {
                    result.conflict = true;
                    return result;
                }
                if op == "=" && unify(&mut result.rule, &a, &b) {
                    continue 'restart;
                }
            }
        }
        for dep in deps {
            if !full && dep.conclusion.is_some() {
                continue;
            }
            for (bindings, premises) in
                matches_body(&dep.body, &result.rule, Bindings::new(), &mut fuel)
            {
                let source = dep.source.clone();
                if dep.denial {
                    result.rule.evidence.push(Evidence {
                        source,
                        fact: None,
                        premises: vec![],
                    });
                    result.conflict = true;
                    return result;
                }
                if let Some((x, y)) = &dep.equality {
                    let a = resolve(x, &bindings);
                    let b = resolve(y, &bindings);
                    if inconsistent(&a, "=", &b) {
                        result.rule.evidence.push(Evidence {
                            source,
                            fact: None,
                            premises: vec![],
                        });
                        result.conflict = true;
                        return result;
                    }
                    let before = result.rule.joins.clone();
                    if unify(&mut result.rule, &a, &b) {
                        for (old, new) in before.iter().zip(&result.rule.joins) {
                            if old != new {
                                let mut support = premises.clone();
                                support.push(old.clone());
                                result.trace.push(Inference {
                                    source: source.clone(),
                                    fact: new.clone(),
                                    premises: support,
                                    equality: true,
                                });
                            }
                        }
                        result.rule.evidence.push(Evidence {
                            source,
                            fact: None,
                            premises: vec![],
                        });
                        continue 'restart;
                    }
                } else if let Some(head) = &dep.conclusion {
                    let mut fact = head.clone();
                    for term in &mut fact.terms {
                        *term = resolve(term, &bindings);
                    }
                    if head.terms.iter().any(|t| {
                        *t == Term::Wildcard
                            || t.variable().is_some_and(|v| !bindings.contains_key(v))
                    }) {
                        continue;
                    }
                    if !result.rule.joins.contains(&fact) {
                        result.trace.push(Inference {
                            source: source.clone(),
                            fact: fact.clone(),
                            premises,
                            equality: false,
                        });
                        result.rule.joins.push(fact);
                        result.rule.evidence.push(Evidence {
                            source,
                            fact: None,
                            premises: vec![],
                        });
                        continue 'restart;
                    }
                }
            }
        }
        break;
    }
    result
        .rule
        .tests
        .retain(|t| !matches!(t,Test::Compare(a,op,b) if op=="=" && a==b));
    result
}

fn inconsistent(a: &Term, op: &str, b: &Term) -> bool {
    (a == b && matches!(op, "!=" | "<" | ">"))
        || (op == "=" && a != b && matches!((a, b), (Term::Literal(..), Term::Literal(..))))
}

fn resolve(term: &Term, bindings: &Bindings) -> Term {
    term.variable()
        .and_then(|v| bindings.get(v))
        .unwrap_or(term)
        .clone()
}

/// Substitute only variables, preserving literal and global identity.
fn unify(rule: &mut Clause, a: &Term, b: &Term) -> bool {
    if a == b {
        return false;
    }
    let (from, to) = match (a, b) {
        (Term::Var(_), Term::Var(v)) if v == "#context" => (b, a),
        (Term::Var(_), Term::Var(_) | Term::Literal(..)) => (a, b),
        (Term::Literal(..), Term::Var(_)) => (b, a),
        _ => return false,
    };
    let replace = |term: &mut Term| {
        if term == from {
            *term = to.clone();
        }
    };
    for atom in rule.atoms_mut() {
        for term in &mut atom.terms {
            replace(term);
        }
    }
    for atom in rule
        .evidence
        .iter_mut()
        .flat_map(|e| e.fact.iter_mut().chain(&mut e.premises))
    {
        for term in &mut atom.terms {
            replace(term);
        }
    }
    for test in &mut rule.tests {
        if let Test::Compare(x, _, y) = test {
            replace(x);
            replace(y);
        }
    }
    rule.equalities.retain_mut(|(name, t)| {
        replace(t);
        Some(name.as_str()) != from.variable()
    });
    true
}

fn match_atom(pattern: &Atom, target: &Atom, bindings: &mut Bindings, head: bool) -> bool {
    pattern.relation == target.relation
        && pattern
            .terms
            .iter()
            .zip(&target.terms)
            .enumerate()
            .all(|(i, (x, y))| {
                let a = &pattern.types[i];
                let b = &target.types[i];
                if !a.is_empty() && !b.is_empty() && a != b {
                    return false;
                }
                match x {
                    Term::Wildcard => !head || *y == Term::Wildcard,
                    Term::Var(v) => {
                        *y != Term::Wildcard
                            && bindings.entry(v.clone()).or_insert_with(|| y.clone()) == y
                    }
                    _ => x == y,
                }
            })
}

fn matches_body(
    pattern: &Clause,
    target: &Clause,
    seed: Bindings,
    fuel: &mut usize,
) -> Vec<(Bindings, Vec<Atom>)> {
    let mut states = vec![(seed, Vec::new())];
    for atom in &pattern.joins {
        let mut next = Vec::new();
        for (state, selected) in states {
            for candidate in &target.joins {
                if *fuel == 0 {
                    return Vec::new();
                }
                *fuel -= 1;
                let mut bindings = state.clone();
                if match_atom(atom, candidate, &mut bindings, false) {
                    let mut premises = selected.clone();
                    premises.push(candidate.clone());
                    next.push((bindings, premises));
                }
            }
        }
        states = next;
    }
    states.retain(|(bindings, _)| {
        pattern.tests.iter().all(|test| match test {
            Test::Compare(a, op, b) => {
                let x = resolve(a, bindings);
                let y = resolve(b, bindings);
                (op == "=" && x == y)
                    || (op == "!=" && inconsistent(&x, "=", &y))
                    || target
                        .tests
                        .contains(&Test::Compare(x.clone(), op.clone(), y.clone()))
                    || (op == "!=" && target.tests.contains(&Test::Compare(y, op.clone(), x)))
            }
            Test::Not(atom) => {
                let mut negative = atom.clone();
                for term in &mut negative.terms {
                    *term = resolve(term, bindings);
                }
                target.tests.contains(&Test::Not(negative))
            }
        })
    });
    states
}

fn subsumes(other: &Clause, rule: &Clause) -> bool {
    let mut bindings = Bindings::new();
    match_atom(&other.head, &rule.head, &mut bindings, true)
        && !matches_body(other, rule, bindings, &mut 100_000).is_empty()
}

/// Expand positive helpers with fresh variables. A recursive or oversized
/// expansion cannot establish disjointness, so retain the original deny.
fn unfold_rules(
    definitions: &BTreeMap<Relation, Definition>,
    rule: &Clause,
) -> Option<Vec<Clause>> {
    let mut pending = vec![rule.clone()];
    let mut result = Vec::new();
    let mut steps = 0;
    while let Some(mut arm) = pending.pop() {
        let Some(i) = arm.joins.iter().position(|a| {
            let def = &definitions[&a.relation];
            !def.declared && !def.context && def.mappings.is_empty()
        }) else {
            result.push(arm);
            continue;
        };
        steps += 1;
        if steps > 64 {
            return None;
        }
        let call = arm.joins.remove(i);
        for helper in &definitions[&call.relation].clauses {
            if helper.recursive
                || !helper.literal_filters.is_empty()
                || pending.len() + result.len() >= 64
            {
                return None;
            }
            let mut child = helper.clone();
            rename(&mut child, &format!("#h{steps}:"));
            let mut branch = arm.clone();
            join_heads(&mut branch, &call, &child.head);
            branch.joins.extend(child.joins);
            branch.tests.extend(child.tests);
            pending.push(branch);
        }
    }
    Some(result)
}

fn join_heads(rule: &mut Clause, left: &Atom, right: &Atom) {
    for (a, b) in left.terms.iter().zip(&right.terms) {
        if *a != Term::Wildcard && *b != Term::Wildcard {
            rule.tests
                .push(Test::Compare(a.clone(), "=".into(), b.clone()));
        }
    }
}

/// A deny is removable only when every grant is disjoint from it. Preserve
/// the contradiction on the grant that supplied its premises.
fn prune_denies(program: &mut Program, deps: &[&Invariant], culled: Vec<Evidence>) {
    let allow = ("allow".into(), 3);
    let deny = ("deny".into(), 3);
    let Some(grants) = program.definitions.get(&allow).cloned() else {
        return;
    };
    if grants.declared || !grants.mappings.is_empty() {
        return;
    }
    let mut citations = vec![culled; grants.clauses.len()];
    let mut arms = Vec::new();
    for (index, grant) in grants.clauses.iter().enumerate() {
        let Some(expanded) = unfold_rules(&program.definitions, grant) else {
            return;
        };
        arms.extend(expanded.into_iter().map(|arm| (index, arm)));
        if arms.len() > 64 {
            return;
        }
    }
    let catalog = program.definitions.clone();
    if let Some(denials) = program.definitions.get_mut(&deny) {
        denials.clauses.retain(|d| {
            let Some(denied) = unfold_rules(&catalog, d) else {
                return true;
            };
            let mut reasons = vec![Vec::new(); grants.clauses.len()];
            for other in &denied {
                for (index, grant) in &arms {
                    let mut combined = grant.clone();
                    combined.evidence.clear();
                    let mut other = other.clone();
                    rename(&mut other, "#deny:");
                    join_heads(&mut combined, &grant.head, &other.head);
                    combined.joins.extend(other.joins);
                    combined.tests.extend(other.tests);
                    let proof = chase(combined, deps, true);
                    if !proof.conflict {
                        return true;
                    }
                    reasons[*index].extend(proof.rule.evidence);
                }
            }
            if reasons.iter().all(Vec::is_empty) {
                return true;
            }
            for (items, reason) in citations.iter_mut().zip(reasons) {
                items.extend(d.evidence.iter().chain(&reason).map(|e| Evidence {
                    source: e.source.clone(),
                    premises: vec![],
                    fact: None,
                }));
            }
            false
        });
    }
    for (grant, items) in program
        .definitions
        .get_mut(&allow)
        .unwrap()
        .clauses
        .iter_mut()
        .zip(citations)
    {
        grant.evidence.extend(items);
    }
}

/// Remove absent context sources while keeping any mapped table arms.
pub(super) fn prune_context(program: &Program) -> Option<Program> {
    if !program
        .context_modes
        .values()
        .any(|mode| *mode == crate::ContextMode::Absent)
    {
        return None;
    }
    let mut configured = program.clone();
    for (id, def) in &mut configured.definitions {
        if def.context
            && program
                .context_modes
                .get(&(predicate_name(id).into(), id.1))
                == Some(&crate::ContextMode::Absent)
        {
            def.context = false;
            def.declared = !def.mappings.is_empty();
        }
    }
    Some(configured)
}

/// Compare two copies of a single projected arm. Each scanned key must be
/// determined by the shared head, including any equality dependencies.
pub(super) fn unique_projection(program: &Program, id: &Relation, request: &Request) -> bool {
    let Some(def) = program.definitions.get(id) else {
        return false;
    };
    let [rule] = def.clauses.as_slice() else {
        return false;
    };
    if rule.joins.is_empty() || !def.mappings.is_empty() || !rule.literal_filters.is_empty() {
        return false;
    }
    let mut slots = Vec::new();
    let mut keys = Vec::new();
    let mut seen = BTreeSet::new();
    for atom in &rule.joins {
        let scan = &program.definitions[&atom.relation];
        let [mapping] = scan.mappings.as_slice() else {
            return false;
        };
        if scan.context || !scan.clauses.is_empty() {
            return false;
        }
        let [key] = mapping.primary_key.as_slice() else {
            return false;
        };
        let Some(slot) = mapping.columns.iter().position(|(name, _)| name == key) else {
            return false;
        };
        slots.push(slot);
        if !seen.insert(&atom.relation) {
            continue;
        }
        let mut left = atom.clone();
        let mut right = atom.clone();
        for i in 0..atom.terms.len() {
            left.terms[i] = Term::Var(format!("#pkL{i}"));
            right.terms[i] = if i == slot {
                left.terms[i].clone()
            } else {
                Term::Var(format!("#pkR{i}"))
            };
        }
        for i in 0..atom.terms.len() {
            if i != slot {
                keys.push(Invariant {
                    source: Default::default(),
                    body: Clause {
                        joins: vec![left.clone(), right.clone()],
                        ..Default::default()
                    },
                    conclusion: None,
                    equality: Some((left.terms[i].clone(), right.terms[i].clone())),
                    denial: false,
                    violation: Clause::default(),
                });
            }
        }
    }
    let mut pair = rule.clone();
    let mut right = rule.clone();
    let mut serial = 0;
    for atom in &mut pair.joins {
        for term in &mut atom.terms {
            if *term == Term::Wildcard {
                serial += 1;
                *term = Term::Var(format!("#w{serial}"));
            }
        }
    }
    right.joins.clone_from(&pair.joins);
    rename(&mut right, "#right:");
    for (x, y) in pair.head.terms.iter().zip(&right.head.terms) {
        if *x != Term::Wildcard {
            pair.tests
                .push(Test::Compare(x.clone(), "=".into(), y.clone()));
        }
    }
    pair.joins.extend(right.joins);
    pair.tests.extend(right.tests);
    let mut deps = keys.iter().collect::<Vec<_>>();
    deps.extend(
        dependencies(program, request)
            .into_iter()
            .filter(|d| d.equality.is_some()),
    );
    let proof = chase(pair, &deps, false);
    proof.conflict
        || slots.iter().enumerate().all(|(i, &slot)| {
            proof.rule.joins[i].terms[slot] == proof.rule.joins[i + slots.len()].terms[slot]
        })
}

fn rename(rule: &mut Clause, prefix: &str) {
    let rename = |t: &mut Term| {
        if let Term::Var(v) = t {
            v.insert_str(0, prefix);
        }
    };
    for atom in rule.atoms_mut() {
        for term in &mut atom.terms {
            rename(term);
        }
    }
    for test in &mut rule.tests {
        if let Test::Compare(a, _, b) = test {
            rename(a);
            rename(b);
        }
    }
}
