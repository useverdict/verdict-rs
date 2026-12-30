//! Typed Horn clauses. A relation's arity is part of its identity.
use std::collections::{BTreeMap, BTreeSet};

pub type Relation = (String, usize);

#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct Program {
    pub profile: Option<String>,
    pub database: Option<String>,
    pub globals: BTreeMap<String, String>,
    pub definitions: BTreeMap<Relation, Definition>,
}

#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct Definition {
    pub declared: bool,
    pub types: Vec<String>,
    pub mappings: Vec<Mapping>,
    pub context: bool,
    pub clauses: Vec<Clause>,
}

#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct Mapping {
    pub table: String,
    pub columns: Vec<(String, String)>,
    pub primary_key: Vec<String>,
    pub filters: Vec<(String, String, Term)>,
    pub where_expr: Option<Where>,
    pub types: Vec<String>,
    pub literals: Vec<Option<Term>>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum Where {
    Compare(String, String, Term),
    And(Box<Where>, Box<Where>),
    Or(Box<Where>, Box<Where>),
}

#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct Clause {
    pub rule_index: Option<usize>,
    pub head: Atom,
    pub joins: Vec<Atom>,
    pub tests: Vec<Test>,
    pub equalities: Vec<(String, Term)>,
    pub literal_filters: Vec<(Term, Vec<Term>)>,
    pub recursive: bool,
    pub unbound: Vec<usize>,
}

#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct Atom {
    pub relation: Relation,
    pub terms: Vec<Term>,
    pub types: Vec<String>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum Test {
    Not(Atom),
    Compare(Term, String, Term),
}

#[derive(Clone, Debug, Eq, PartialEq, Ord, PartialOrd)]
pub enum Term {
    Var(String),
    Global(String),
    /// Logical type and canonical literal spelling.
    Literal(String, String),
    Wildcard,
}

impl Term {
    pub fn variable(&self) -> Option<&str> {
        match self {
            Self::Var(name) => Some(name),
            _ => None,
        }
    }
    pub fn literal_type(&self) -> &str {
        match self {
            Self::Literal(ty, _) => ty,
            _ => "",
        }
    }
}

impl Clause {
    pub fn inputs(&self) -> impl Iterator<Item = (&Atom, bool)> {
        self.joins
            .iter()
            .map(|a| (a, false))
            .chain(self.tests.iter().filter_map(|t| match t {
                Test::Not(a) => Some((a, true)),
                _ => None,
            }))
    }

    /// Establish binding obligations before eliminating equalities.
    fn bind(&mut self) -> Result<(), String> {
        let mut bound: BTreeSet<String> = self
            .joins
            .iter()
            .flat_map(|a| &a.terms)
            .filter_map(Term::variable)
            .map(str::to_owned)
            .collect();
        loop {
            let before = bound.len();
            for test in &self.tests {
                if let Test::Compare(l, op, r) = test {
                    if op != "=" {
                        continue;
                    }
                    for (target, source) in [(l, r), (r, l)] {
                        if let Term::Var(name) = target {
                            if source.variable().is_none_or(|v| bound.contains(v))
                                && bound.insert(name.clone())
                            {
                                self.equalities.push((name.clone(), source.clone()));
                            }
                        }
                    }
                }
            }
            if before == bound.len() {
                break;
            }
        }
        let missing = |t: &Term| t.variable().is_some_and(|v| !bound.contains(v));
        for (index, t) in self.head.terms.iter().enumerate() {
            if missing(t) || *t == Term::Wildcard {
                self.unbound.push(index)
            }
        }
        let missing = |t: &Term| missing(t) && !self.head.terms.contains(t);
        for test in &self.tests {
            let invalid = match test {
                Test::Compare(l, _, r) => missing(l) || missing(r),
                Test::Not(a) => a.terms.iter().any(missing),
            };
            if invalid {
                return Err(format!("unbound test in {}", self.head.relation.0));
            }
        }
        if self.head.relation.0 == "allow"
            && self.unbound.iter().any(|&i| {
                self.head.terms[i] != Term::Wildcard && (i != 0 || self.head.types[i].is_empty())
            })
        {
            return Err("unbound allow output".into());
        }
        Ok(())
    }
}

impl Program {
    pub(crate) fn validate(&mut self) -> Result<(), String> {
        if self.definitions.is_empty() {
            return Err("empty policy".into());
        }
        for def in self.definitions.values_mut() {
            for clause in &mut def.clauses {
                clause.bind()?
            }
        }
        for def in self.definitions.values() {
            for clause in &def.clauses {
                for (atom, _) in clause.inputs() {
                    if !self.definitions.contains_key(&atom.relation) {
                        return Err(format!(
                            "unknown predicate {}/{}",
                            atom.relation.0, atom.relation.1
                        ));
                    }
                }
            }
        }
        self.infer_types();
        self.stratify()?;
        self.linearize_closures();
        Ok(())
    }

    /// A binary closure can advance by one original edge at a time.
    /// Keep every seed producer, including declared facts and derived rules.
    fn linearize_closures(&mut self) {
        let mut seeds = Vec::new();
        for (id, def) in &mut self.definitions {
            if id.1 != 2 {
                continue;
            }
            let mut recursive = def.clauses.iter().filter(|c| c.recursive);
            if recursive.next().is_none() || recursive.next().is_some() {
                continue;
            }
            let mut seed = def.clone();
            seed.clauses.retain(|c| !c.recursive);
            let mut used = false;
            let edge = (format!("#edge_{}", id.0), 2);
            for clause in &mut def.clauses {
                let [first, second] = clause.joins.as_mut_slice() else {
                    continue;
                };
                if first.relation != *id
                    || second.relation != *id
                    || !clause.recursive
                    || !clause.literal_filters.is_empty()
                {
                    continue;
                }
                let [Term::Var(x), Term::Var(z)] = clause.head.terms.as_slice() else {
                    continue;
                };
                if x == z {
                    continue;
                }
                let (left, right) = if first.terms[0] == Term::Var(x.clone()) {
                    (first, second)
                } else {
                    (second, first)
                };
                let [Term::Var(a), Term::Var(y)] = left.terms.as_slice() else {
                    continue;
                };
                let [Term::Var(alias), Term::Var(b)] = right.terms.as_slice() else {
                    continue;
                };
                if a != x || b != z || [x, z].contains(&y) || [x, z].contains(&alias) {
                    continue;
                }
                let linked = match clause.tests.as_slice() {
                    [] => y == alias,
                    [Test::Compare(Term::Var(l), op, Term::Var(r))] => {
                        op == "=" && ((l == y && r == alias) || (r == y && l == alias))
                    }
                    _ => false,
                };
                if linked {
                    right.relation = edge.clone();
                    used = true;
                }
            }
            if used {
                for clause in &mut seed.clauses {
                    clause.head.relation = edge.clone()
                }
                seeds.push((edge, seed));
            }
        }
        self.definitions.extend(seeds);
    }

    /// Propagate a type only when all producers agree. A heterogeneous
    /// relation keeps each occurrence's own constraints.
    fn infer_types(&mut self) {
        let mut signatures = BTreeMap::new();
        loop {
            let mut changed = false;
            for (relation, def) in &mut self.definitions {
                for clause in &mut def.clauses {
                    let mut known = BTreeMap::new();
                    let atoms = std::iter::once(&mut clause.head)
                        .chain(&mut clause.joins)
                        .chain(clause.tests.iter_mut().filter_map(|test| match test {
                            Test::Not(a) => Some(a),
                            _ => None,
                        }));
                    for (position, atom) in atoms.enumerate() {
                        let signature: Option<&Vec<String>> = signatures.get(&atom.relation);
                        let is_head = position == 0;
                        for (i, (term, ty)) in atom.terms.iter().zip(&mut atom.types).enumerate() {
                            if !is_head && ty.is_empty() {
                                if let Some(sig) = signature {
                                    ty.clone_from(&sig[i])
                                }
                            }
                            if let Term::Var(v) = term {
                                if !ty.is_empty() {
                                    known.insert(v.clone(), ty.clone());
                                }
                            }
                        }
                    }
                    for (name, source) in &clause.equalities {
                        let ty = match source {
                            Term::Global(g) => self.globals.get(g),
                            Term::Var(v) => known.get(v),
                            Term::Literal(ty, _) => Some(ty),
                            Term::Wildcard => None,
                        };
                        if let Some(ty) = ty {
                            known.insert(name.clone(), ty.clone());
                        }
                    }
                    let atoms = std::iter::once(&mut clause.head)
                        .chain(&mut clause.joins)
                        .chain(clause.tests.iter_mut().filter_map(|test| match test {
                            Test::Not(a) => Some(a),
                            _ => None,
                        }));
                    for atom in atoms {
                        for (term, ty) in atom.terms.iter().zip(&mut atom.types) {
                            if ty.is_empty() {
                                if let Term::Var(v) = term {
                                    if let Some(inferred) = known.get(v).filter(|ty| !ty.is_empty())
                                    {
                                        ty.clone_from(inferred);
                                        changed = true
                                    }
                                }
                            }
                        }
                    }
                }
                let mut types = def.types.clone();
                if !def.clauses.is_empty() {
                    for (i, ty) in types.iter_mut().enumerate() {
                        let mut known = def
                            .clauses
                            .iter()
                            .map(|c| &c.head.types[i])
                            .filter(|t| !t.is_empty());
                        let Some(first) = known.next() else {
                            ty.clear();
                            continue;
                        };
                        if def.declared && ty != first {
                            ty.clear();
                            continue;
                        }
                        if known.all(|t| t == first)
                            && def.clauses.iter().all(|c| {
                                !c.head.types[i].is_empty()
                                    || c.joins.iter().any(|a| {
                                        a.relation == *relation && a.terms[i] == c.head.terms[i]
                                    })
                            })
                        {
                            ty.clone_from(first)
                        } else {
                            ty.clear()
                        }
                    }
                }
                if signatures.get(relation) != Some(&types) {
                    signatures.insert(relation.clone(), types);
                    changed = true
                }
            }
            if !changed {
                break;
            }
        }
        for (rel, types) in signatures {
            if let Some(def) = self.definitions.get_mut(&rel) {
                def.types = types
            }
        }
    }

    /// Follow only edges whose literal and type constraints overlap.
    fn stratify(&mut self) -> Result<(), String> {
        let mut edges = BTreeMap::<(&Relation, usize), Vec<((&Relation, usize), bool)>>::new();
        for (rel, def) in &self.definitions {
            for (i, clause) in def.clauses.iter().enumerate() {
                for (atom, negative) in clause.inputs() {
                    let (target, def) = self
                        .definitions
                        .get_key_value(&atom.relation)
                        .ok_or("missing relation")?;
                    for (j, other) in def.clauses.iter().enumerate() {
                        if compatible(atom, &other.head) {
                            edges
                                .entry((rel, i))
                                .or_default()
                                .push(((target, j), negative));
                        }
                    }
                }
            }
        }
        let mut recursive = BTreeSet::new();
        for &start in edges.keys() {
            let mut stack = vec![(start, false)];
            let mut seen = BTreeSet::new();
            while let Some((key, neg)) = stack.pop() {
                if !seen.insert((key, neg)) {
                    continue;
                }
                for &(next, negative) in edges.get(&key).into_iter().flatten() {
                    if next == start {
                        if neg || negative {
                            return Err(format!("cyclic negation in {}", start.0.0));
                        }
                        recursive.insert((start.0.clone(), start.1));
                    }
                    stack.push((next, negative || neg));
                }
            }
        }
        drop(edges);
        for (relation, i) in recursive {
            self.definitions
                .get_mut(&relation)
                .ok_or("missing relation")?
                .clauses[i]
                .recursive = true;
        }
        Ok(())
    }
}

pub fn compatible(a: &Atom, b: &Atom) -> bool {
    a.types
        .iter()
        .zip(&b.types)
        .all(|(l, r)| l.is_empty() || r.is_empty() || l == r)
        && a.terms
            .iter()
            .zip(&b.terms)
            .all(|(l, r)| !matches!((l,r),(Term::Literal(..),Term::Literal(..)) if l!=r))
}

/// A recursive clause advances one argument across a binary relation.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct LinearStep {
    pub moving: usize,
    pub edge: Relation,
    pub from: usize,
    pub rule: Clause,
}

/// A nonrecursive consumer can furnish fixed walk arguments from these joins.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SeedJoin {
    pub joins: Vec<Atom>,
    pub keys: Vec<(usize, String)>,
}

impl Definition {
    pub fn linear_step(&self) -> Option<LinearStep> {
        let mut recursive = self.clauses.iter().filter(|c| c.recursive);
        let rule = recursive.next()?;
        if recursive.next().is_some()
            || !matches!(rule.head.terms.len(), 2 | 3)
            || !rule.tests.is_empty()
            || !rule.equalities.is_empty()
            || !rule.literal_filters.is_empty()
        {
            return None;
        }
        let [first, second] = rule.joins.as_slice() else {
            return None;
        };
        let (prior, edge) = if first.relation == rule.head.relation {
            (first, second)
        } else {
            (second, first)
        };
        if prior.relation != rule.head.relation
            || edge.relation == rule.head.relation
            || edge.terms.len() != 2
        {
            return None;
        }
        let mut moving = None;
        for (i, (head, previous)) in rule.head.terms.iter().zip(&prior.terms).enumerate() {
            if head == previous
                && (head.variable().is_some()
                    || (matches!(head, Term::Literal(..))
                        && !self.declared
                        && self
                            .clauses
                            .iter()
                            .all(|c| c.recursive || c.head.terms[i] == *head)))
            {
                continue;
            }
            if moving.replace(i).is_some() {
                return None;
            }
        }
        let moving = moving?;
        let head = &rule.head.terms[moving];
        let previous = &prior.terms[moving];
        head.variable()?;
        previous.variable()?;
        if rule.head.terms.contains(previous) || prior.terms.contains(head) {
            return None;
        }
        let from = (0..2).find(|&i| edge.terms[i] == *head && edge.terms[1 - i] == *previous)?;
        Some(LinearStep {
            moving,
            edge: edge.relation.clone(),
            from,
            rule: rule.clone(),
        })
    }

    /// A strict closure starts with the same edge as its recursive step.
    pub fn strict_closure(&self, step: &LinearStep) -> bool {
        if self.declared || self.clauses.len() != 2 || step.rule.head.terms.len() != 2 {
            return false;
        }
        self.clauses
            .iter()
            .find(|c| !c.recursive)
            .is_some_and(|seed| {
                let [edge] = seed.joins.as_slice() else {
                    return false;
                };
                seed.tests.is_empty()
                    && seed.literal_filters.is_empty()
                    && seed.equalities.is_empty()
                    && seed.head.terms.iter().all(|t| t.variable().is_some())
                    && seed.head.terms[0] != seed.head.terms[1]
                    && edge.relation == step.edge
                    && edge.terms[step.from] == seed.head.terms[step.moving]
                    && edge.terms[1 - step.from] == seed.head.terms[1 - step.moving]
            })
    }
}

impl Program {
    /// Exclude seeds that depend on the walk itself. Every call site must
    /// provide a fixed key, otherwise restricting the seed loses answers.
    pub fn walk_seeds(&self, id: &Relation, step: &LinearStep) -> Vec<SeedJoin> {
        let mut blocked = BTreeSet::from([id]);
        loop {
            let before = blocked.len();
            for (name, def) in &self.definitions {
                if def
                    .clauses
                    .iter()
                    .flat_map(Clause::inputs)
                    .any(|(atom, _)| blocked.contains(&atom.relation))
                {
                    blocked.insert(name);
                }
            }
            if blocked.len() == before {
                break;
            }
        }
        let mut seeds = Vec::new();
        for clause in self.definitions.values().flat_map(|d| &d.clauses) {
            if clause == &step.rule {
                continue;
            }
            if clause
                .tests
                .iter()
                .any(|test| matches!(test,Test::Not(a) if a.relation==*id))
            {
                return Vec::new();
            }
            for call in clause.joins.iter().filter(|a| a.relation == *id) {
                if clause.recursive {
                    return Vec::new();
                }
                let joins: Vec<_> = clause
                    .joins
                    .iter()
                    .filter(|a| !blocked.contains(&a.relation))
                    .cloned()
                    .collect();
                let keys: Vec<_> = call
                    .terms
                    .iter()
                    .enumerate()
                    .filter_map(|(index, term)| {
                        let name = term.variable()?;
                        (index != step.moving && joins.iter().any(|a| a.terms.contains(term)))
                            .then(|| (index, name.to_owned()))
                    })
                    .collect();
                if keys.is_empty() {
                    return Vec::new();
                }
                seeds.push(SeedJoin { joins, keys });
            }
        }
        seeds
    }
}
