use super::{Atom, Parser, Signatures, Term, match_types, name};
use crate::clause::{self, Clause, Test};
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write;

/// One source declaration, regardless of the number of premise alternatives.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct DataInvariant {
    pub id: String,
    pub label: Option<String>,
    pub rule: String,
    pub rationale: Option<String>,
    pub predicates: BTreeSet<String>,
    pub context_predicates: BTreeSet<String>,
}

pub(super) struct Invariant {
    negated: bool,
    source: DataInvariant,
    premises: Vec<Vec<FormulaAtom>>,
    conclusion: Vec<FormulaAtom>,
}

#[derive(Clone)]
struct FormulaAtom {
    atom: Atom,
    op: Option<String>,
    negated: bool,
}

impl Parser {
    pub(super) fn data_invariant(&mut self) -> Result<(), String> {
        if !self.scopes.is_empty() {
            return Err("invariant inside tag block".into());
        }
        let rationale = if self.take("(") {
            let text = self.quoted()?;
            self.expect(")")?;
            Some(text).filter(|s| !s.is_empty())
        } else {
            None
        };
        let label = self.statement_label()?;
        self.expect("assume")?;
        let mut negated = false;
        while self.take("not") {
            negated = !negated;
        }
        let mut conclusions = self.condition(0)?;
        if conclusions.len() != 1 || (!negated && conclusions[0].len() != 1) {
            return Err("invalid invariant conclusion".into());
        }
        let conclusion = conclusions.remove(0);
        if conclusion.iter().any(|a| a.negated) {
            return Err("nested negation in invariant conclusion".into());
        }
        let premises = if self.take("if") {
            self.condition(0)?
        } else if negated {
            vec![Vec::new()]
        } else {
            return Err("expected invariant premise".into());
        };
        self.expect(";")?;
        let mut rule = String::from("assume ");
        let rendered = render_arm(&conclusion);
        if negated && conclusion.len() > 1 {
            rule.push_str(&format!("not ({rendered})"));
        } else {
            if negated {
                rule.push_str("not ");
            }
            rule.push_str(&rendered);
        }
        if !premises[0].is_empty() {
            rule.push_str(" if ");
            rule.push_str(
                &premises
                    .iter()
                    .map(|arm| render_arm(arm))
                    .collect::<Vec<_>>()
                    .join(" or "),
            );
        }
        let id = label
            .clone()
            .unwrap_or_else(|| format!("#assume_{}", self.assumption_count));
        let source = DataInvariant {
            id,
            label,
            rule,
            rationale,
            predicates: BTreeSet::new(),
            context_predicates: BTreeSet::new(),
        };
        self.invariants.push(Invariant {
            negated,
            source,
            premises,
            conclusion,
        });
        Ok(())
    }

    /// Discard plain assumptions without expanding their conjunctions.
    pub(super) fn skip_formula(&mut self, depth: usize) -> Result<(), String> {
        if depth > 64 {
            return Err("excess nesting".into());
        }
        loop {
            while self.take("not") {}
            if self.take("(") {
                self.skip_formula(depth + 1)?;
                self.expect(")")?;
            } else {
                self.formula_atom()?;
                self.lookups.clear();
            }
            if !self.take("and") && !self.take("or") {
                return Ok(());
            }
        }
    }

    /// Expand in source order without SQL helper extraction or filter folding.
    fn condition(&mut self, depth: usize) -> Result<Vec<Vec<FormulaAtom>>, String> {
        if depth > 64 {
            return Err("excess nesting".into());
        }
        let mut branches = Vec::new();
        let mut product = vec![vec![]];
        loop {
            let mut negated = false;
            while self.take("not") {
                negated = !negated;
            }
            let alternatives = if self.take("(") {
                if negated {
                    return Err("negated compound".into());
                }
                let nested = self.condition(depth + 1)?;
                self.expect(")")?;
                nested
            } else {
                let (atom, op) = self.formula_atom()?;
                if atom.terms.is_empty()
                    || (op.is_some() && (negated || atom.terms.contains(&Term::Wildcard)))
                {
                    return Err("invalid invariant atom".into());
                }
                let mut arm: Vec<_> = self
                    .lookups
                    .drain(..)
                    .map(|atom| FormulaAtom {
                        atom,
                        op: None,
                        negated: false,
                    })
                    .collect();
                arm.push(FormulaAtom { atom, op, negated });
                vec![arm]
            };
            if product.len() * alternatives.len() > 4096 {
                return Err("too many alternatives".into());
            }
            product = product
                .into_iter()
                .flat_map(|prefix| {
                    alternatives.iter().map(move |suffix| {
                        let mut arm = prefix.clone();
                        arm.extend_from_slice(suffix);
                        arm
                    })
                })
                .collect();
            if self.take("and") {
                continue;
            }
            branches.append(&mut product);
            if !self.take("or") {
                return Ok(branches);
            }
            product.push(vec![]);
        }
    }
}

/// Restore attribute paths from their generated lookups before rendering each arm.
fn render_arm(arm: &[FormulaAtom]) -> String {
    let mut attributes = BTreeMap::new();
    let mut parts = Vec::new();
    for item in arm {
        let atom = &item.atom;
        let args: Vec<_> = atom
            .terms
            .iter()
            .zip(&atom.types)
            .map(|(term, ty)| render_term(term, ty, &attributes))
            .collect();
        if let Some(op) = &item.op {
            parts.push(format!("{} {op} {}", args[0], args[1]));
        } else if let [_, Term::Literal(_, property), Term::Var(name)] = atom.terms.as_slice()
            && atom.relation.0 == "has_attribute"
            && name.starts_with("@attribute")
        {
            attributes.insert(name.as_str(), format!("{}.{property}", args[0]));
        } else {
            let prefix = if item.negated { "not " } else { "" };
            parts.push(format!("{prefix}{}({})", atom.relation.0, args.join(", ")));
        }
    }
    parts.join(" and ")
}

fn render_term(term: &Term, ty: &str, attributes: &BTreeMap<&str, String>) -> String {
    match term {
        Term::Global(key) => format!("{}{}", '$', key),
        Term::Literal(kind, value) if kind == "string" => quote(value),
        Term::Literal(kind, value) if kind.starts_with(char::is_uppercase) => {
            let digits = value.strip_prefix('-').unwrap_or(value);
            let id = if name(value)
                || (!digits.is_empty() && digits.bytes().all(|b| b.is_ascii_digit()))
            {
                value.clone()
            } else {
                quote(value)
            };
            format!("{kind}:{id}")
        }
        Term::Literal(_, value) => value.clone(),
        Term::Var(variable) if attributes.contains_key(variable.as_str()) => {
            attributes[variable.as_str()].clone()
        }
        Term::Var(_) | Term::Wildcard => {
            let variable = term.variable().unwrap_or("_");
            if ty.is_empty() {
                variable.into()
            } else {
                format!("{variable}:{ty}")
            }
        }
    }
}

fn quote(value: &str) -> String {
    let mut result = String::from("\"");
    for c in value.chars() {
        match c {
            '"' => result.push_str("\\\""),
            '\\' => result.push_str("\\\\"),
            '\n' => result.push_str("\\n"),
            '\r' => result.push_str("\\r"),
            '\t' => result.push_str("\\t"),
            c if c < ' ' => write!(result, "\\u{:04x}", c as u32).unwrap(),
            c => result.push(c),
        }
    }
    result.push('"');
    result
}

/// Resolve constants after rendering. Each premise must independently supply
/// all variables and admit at least one consistent signature assignment.
pub(super) fn validate(
    parser: &mut Parser,
    signatures: &Signatures,
) -> Result<Vec<DataInvariant>, String> {
    let mut result = Vec::new();
    for mut invariant in std::mem::take(&mut parser.invariants) {
        let mut branches = Vec::new();
        for premise in &mut invariant.premises {
            let split = premise.len();
            premise.extend_from_slice(&invariant.conclusion);
            for item in premise.iter_mut() {
                let atom = &mut item.atom;
                for (term, ty) in atom.terms.iter_mut().zip(&mut atom.types) {
                    if let Term::Global(key) = term {
                        *term = parser
                            .constants
                            .get(key)
                            .ok_or("expected invariant constant")?
                            .clone();
                        *ty = term.literal_type().into();
                    }
                }
                if item.op.is_some() {
                    continue;
                }
                let relation = &atom.relation;
                if parser.program.profile.as_deref() != Some("general")
                    && matches!(relation.0.as_str(), "allow" | "deny" | "authorize")
                {
                    return Err("terminal predicate in invariant".into());
                }
                let def = parser
                    .program
                    .definitions
                    .get(relation)
                    .ok_or("unknown invariant predicate")?;
                if def.clauses.iter().any(|c| {
                    !c.joins.is_empty() || !c.tests.is_empty() || !c.literal_filters.is_empty()
                }) {
                    return Err("derived predicate in invariant".into());
                }
                invariant.source.predicates.insert(relation.0.clone());
            }
            let bindings = if split == 0 {
                &premise[..]
            } else {
                &premise[..split]
            };
            validate_bindings(bindings, premise)?;
            for typed in validate_types(premise, signatures)? {
                for item in typed.iter().filter(|a| a.op.is_none()) {
                    let def = &parser.program.definitions[&item.atom.relation];
                    if def.context_types.contains(&item.atom.types) {
                        invariant
                            .source
                            .context_predicates
                            .insert(item.atom.relation.0.clone());
                    }
                }
                branches.push(lower_branch(
                    &typed,
                    split,
                    invariant.negated,
                    &invariant.source,
                ));
            }
        }
        for mut branch in branches {
            branch.source = invariant.source.clone();
            parser.program.invariants.push(branch);
        }
        result.push(invariant.source);
    }
    Ok(result)
}

fn validate_bindings(bindings: &[FormulaAtom], atoms: &[FormulaAtom]) -> Result<(), String> {
    let mut bound: BTreeSet<_> = bindings
        .iter()
        .filter(|a| !a.negated && a.op.is_none())
        .flat_map(|a| &a.atom.terms)
        .filter_map(Term::variable)
        .collect();
    loop {
        let before = bound.len();
        for item in bindings.iter().filter(|a| a.op.as_deref() == Some("=")) {
            let terms = &item.atom.terms;
            for i in 0..2 {
                if let Some(name) = terms[i].variable()
                    && terms[1 - i].variable().is_none_or(|v| bound.contains(v))
                {
                    bound.insert(name);
                }
            }
        }
        if bound.len() == before {
            break;
        }
    }
    if atoms
        .iter()
        .flat_map(|a| &a.atom.terms)
        .filter_map(Term::variable)
        .any(|v| !bound.contains(v))
    {
        return Err("unbound invariant variable".into());
    }
    Ok(())
}

type Variables<'a> = BTreeMap<&'a str, &'a str>;

fn validate_types(
    atoms: &[FormulaAtom],
    signatures: &Signatures,
) -> Result<Vec<Vec<FormulaAtom>>, String> {
    let mut qualifiers = Variables::new();
    for item in atoms {
        for (term, ty) in item.atom.terms.iter().zip(&item.atom.types) {
            if let Some(name) = term.variable()
                && !ty.is_empty()
                && qualifiers.insert(name, ty).is_some_and(|old| old != ty)
            {
                return Err("conflicting invariant qualifiers".into());
            }
        }
    }
    let mut branches = vec![(qualifiers, Vec::new())];
    for item in atoms.iter().filter(|a| a.op.is_none()) {
        let variants = signatures
            .get(&item.atom.relation)
            .ok_or("missing invariant declaration")?;
        let mut next = Vec::new();
        for (branch, choices) in branches {
            for types in variants {
                let mut candidate = branch.clone();
                if match_types(&item.atom, types, &mut candidate) {
                    let mut chosen = choices.clone();
                    chosen.push(types.clone());
                    next.push((candidate, chosen));
                }
                if next.len() > 4096 {
                    return Err("too many typed invariant alternatives".into());
                }
            }
        }
        branches = next;
    }
    let mut typed = Vec::new();
    for (vars, choices) in branches {
        if !compatible_comparisons(atoms, vars) {
            continue;
        }
        let mut branch = atoms.to_vec();
        for (item, types) in branch.iter_mut().filter(|a| a.op.is_none()).zip(choices) {
            item.atom.types = types;
        }
        typed.push(branch);
    }
    if !typed.is_empty() {
        Ok(typed)
    } else {
        Err("no matching invariant declaration".into())
    }
}

fn operand_type<'a>(atom: &'a Atom, index: usize, vars: &Variables<'a>) -> &'a str {
    let ty = &atom.types[index];
    if ty.is_empty() {
        atom.terms[index]
            .variable()
            .and_then(|v| vars.get(v).copied())
            .unwrap_or("")
    } else {
        ty
    }
}

fn compatible_comparisons<'a>(atoms: &'a [FormulaAtom], mut vars: Variables<'a>) -> bool {
    loop {
        let before = vars.len();
        for item in atoms.iter().filter(|a| a.op.as_deref() == Some("=")) {
            for i in 0..2 {
                let ty = operand_type(&item.atom, 1 - i, &vars);
                if let Some(v) = item.atom.terms[i].variable()
                    && !ty.is_empty()
                {
                    vars.entry(v).or_insert(ty);
                }
            }
        }
        if vars.len() == before {
            break;
        }
    }
    atoms.iter().all(|item| {
        let Some(op) = item.op.as_deref() else {
            return true;
        };
        let left = operand_type(&item.atom, 0, &vars);
        let right = operand_type(&item.atom, 1, &vars);
        !left.is_empty()
            && left == right
            && (!left.starts_with(char::is_uppercase) || matches!(op, "=" | "!="))
    })
}

/// Build the dependency and its independent violation query from a typed arm.
fn lower_branch(
    items: &[FormulaAtom],
    split: usize,
    denial: bool,
    source: &DataInvariant,
) -> clause::Invariant {
    let mut body = Clause::default();
    let mut conclusion = None;
    let mut equality = None;
    let mut violation = Clause::default();
    let mut bound = BTreeSet::new();
    for item in &items[..if denial { items.len() } else { split }] {
        if item.op.is_none() && !item.negated {
            bound.extend(item.atom.terms.iter().filter_map(Term::variable));
        }
    }
    for (i, item) in items.iter().enumerate() {
        let atom = &item.atom;
        let invert = i >= split && !denial;
        if let Some(op) = &item.op {
            let a = atom.terms[0].clone();
            let b = atom.terms[1].clone();
            if invert {
                if op == "=" {
                    equality = Some((a.clone(), b.clone()));
                }
                let inverse = match op.as_str() {
                    "=" => "!=",
                    "!=" => "=",
                    "<" => ">=",
                    "<=" => ">",
                    ">" => "<=",
                    ">=" => "<",
                    _ => unreachable!(),
                };
                violation.tests.push(Test::Compare(a, inverse.into(), b));
            } else {
                let test = Test::Compare(a, op.clone(), b);
                body.tests.push(test.clone());
                violation.tests.push(test);
            }
        } else if invert {
            conclusion = Some(atom.clone());
            violation.tests.push(Test::Not(atom.clone()));
        } else if item.negated {
            body.tests.push(Test::Not(atom.clone()));
            violation.tests.push(Test::Not(atom.clone()));
        } else {
            body.joins.push(atom.clone());
            violation.joins.push(atom.clone());
        }
    }
    loop {
        let before = bound.len();
        for test in &body.tests {
            if let Test::Compare(a, op, b) = test
                && op == "="
            {
                for (left, right) in [(a, b), (b, a)] {
                    if let Some(name) = left.variable()
                        && right.variable().is_none_or(|v| bound.contains(v))
                        && bound.insert(name)
                    {
                        violation.equalities.push((name.into(), right.clone()));
                    }
                }
            }
        }
        if before == bound.len() {
            break;
        }
    }
    clause::Invariant {
        source: source.clone(),
        body,
        conclusion,
        equality,
        denial,
        violation,
    }
}
