use crate::clause::*;
use std::collections::{BTreeMap, BTreeSet};

/// Validate a program that requires a mapped database.
pub fn compile_mapped(src: &str) -> Result<Program, String> {
    let program = compile_with_options(src, true)?;
    if program.database.is_none() {
        return Err("expected @database at root scope".into());
    }
    Ok(program)
}

/// Parse a policy, resolve its constants and verify the resulting clauses.
pub fn compile(src: &str) -> Result<Program, String> {
    compile_with_options(src, false)
}

fn compile_with_options(src: &str, strict: bool) -> Result<Program, String> {
    let mut parser = Parser {
        tokens: lex(src)?,
        strict,
        ..Parser::default()
    };
    parser.parse()?;
    parser.resolve()?;
    parser.program.validate()?;
    Ok(parser.program)
}

fn lex(source: &str) -> Result<Vec<String>, String> {
    if source.contains('\0') {
        return Err("NUL in policy".into());
    }
    let mut tokens = Vec::new();
    let mut input = source.chars().peekable();
    while let Some(ch) = input.next() {
        if ch.is_whitespace() {
            continue;
        }
        let mut tok = String::from(ch);
        if ch == '/' && input.next_if_eq(&'/').is_some() {
            for c in input.by_ref() {
                if c == '\n' {
                    break;
                }
            }
            continue;
        }
        if ch == '"' {
            loop {
                let next = input.next().ok_or("unterminated string")?;
                if next == '"' {
                    break;
                }
                if next == '\\' {
                    match input.next().ok_or("unterminated escape")? {
                        'n' => tok.push('\n'),
                        't' => tok.push('\t'),
                        'r' => tok.push('\r'),
                        c @ ('"' | '\\') => tok.push(c),
                        c => {
                            tok.push('\\');
                            tok.push(c)
                        }
                    }
                } else {
                    tok.push(next)
                }
            }
        } else if ch.is_alphanumeric() || matches!(ch, '_' | '$' | '@' | '-') {
            while let Some(next) = input.next_if(|c| c.is_alphanumeric() || *c == '_') {
                tok.push(next)
            }
        } else if matches!(ch, '<' | '>' | '=' | '!') && input.next_if_eq(&'=').is_some() {
            tok.push('=')
        }
        tokens.push(tok);
    }
    Ok(tokens)
}

#[derive(Default)]
struct Parser {
    strict: bool,
    tokens: Vec<String>,
    pos: usize,
    program: Program,
    constants: BTreeMap<String, Term>,
    attribute: usize,
    lookups: Vec<Atom>,
    helper: usize,
}

#[derive(Clone)]
enum Part {
    Join(Atom),
    Test(Test),
    Filter(Term, Vec<Term>),
}
type Arms = Vec<Vec<Part>>;

fn valid_type(name: &str) -> bool {
    matches!(name, "int" | "boolean" | "string" | "primitive")
        || (name.starts_with(char::is_uppercase)
            && !matches!(
                name.to_ascii_lowercase().as_str(),
                "integer" | "int" | "bool" | "boolean" | "string" | "number"
            ))
}

fn name(token: &str) -> bool {
    token.starts_with(|ch: char| ch.is_alphabetic() || ch == '_')
        && token.chars().all(|ch| ch.is_alphanumeric() || ch == '_')
}

impl Parser {
    fn peek(&self) -> &str {
        self.tokens.get(self.pos).map_or("", String::as_str)
    }
    fn next_is(&self, s: &str) -> bool {
        self.tokens.get(self.pos + 1).is_some_and(|t| t == s)
    }
    fn take(&mut self, s: &str) -> bool {
        if self.peek() == s {
            self.pos += 1;
            true
        } else {
            false
        }
    }
    fn expect(&mut self, s: &str) -> Result<(), String> {
        if self.take(s) {
            Ok(())
        } else {
            Err(format!("expected {s}, got {:?}", self.peek()))
        }
    }
    fn token(&mut self) -> Result<String, String> {
        let token = self
            .tokens
            .get(self.pos)
            .ok_or("unexpected end of policy")?
            .clone();
        self.pos += 1;
        Ok(token)
    }
    fn identifier(&mut self) -> Result<String, String> {
        let s = self.token()?;
        if !name(&s) {
            return Err(format!("invalid identifier {s}"));
        }
        Ok(s)
    }
    fn quoted(&mut self) -> Result<String, String> {
        self.token()?
            .strip_prefix('"')
            .map(str::to_owned)
            .ok_or_else(|| "expected quoted string".into())
    }
    fn column(&mut self) -> Result<String, String> {
        let s = if self.peek().starts_with('"') {
            self.quoted()?
        } else {
            self.identifier()?
        };
        if s.is_empty() {
            return Err("empty column".into());
        }
        Ok(s)
    }
    fn parse(&mut self) -> Result<(), String> {
        while !self.peek().is_empty() {
            match self.peek() {
                "@profile" | "@database" => {
                    let profile = self.token()? == "@profile";
                    self.expect("(")?;
                    let value = self.quoted()?;
                    self.expect(")")?;
                    self.take(";");
                    let slot = if profile {
                        if !matches!(value.as_str(), "authorization" | "general") {
                            return Err("unknown profile".into());
                        }
                        &mut self.program.profile
                    } else {
                        if !matches!(value.as_str(), "sqlite" | "postgres") {
                            return Err("unknown database".into());
                        }
                        &mut self.program.database
                    };
                    if slot.replace(value).is_some() {
                        return Err("duplicate root annotation".into());
                    }
                }
                "declare" | "const"
                    if self
                        .tokens
                        .get(self.pos + 1)
                        .is_some_and(|t| t.starts_with('$')) =>
                {
                    self.scalar()?
                }
                "declare" | "@table" | "@context" => self.declare()?,
                "invariant" | "test"
                    if self
                        .tokens
                        .get(self.pos + 1)
                        .is_some_and(|t| t.starts_with('"')) =>
                {
                    self.token()?;
                    self.quoted()?;
                    self.expect("{")?;
                    self.block()?;
                }
                "assume" if !self.next_is(":") && !self.next_is("(") => {
                    self.token()?;
                    while !self.take(";") {
                        if self.take("{") {
                            self.block()?;
                            break;
                        }
                        self.token()?;
                    }
                }
                _ => self.rule()?,
            }
        }
        Ok(())
    }
    fn block(&mut self) -> Result<(), String> {
        let mut depth = 1;
        while depth > 0 {
            match self.token()?.as_str() {
                "{" => depth += 1,
                "}" => depth -= 1,
                "@database" | "@profile" => return Err("root annotation in block".into()),
                _ => {}
            }
        }
        self.take(";");
        Ok(())
    }
    fn scalar(&mut self) -> Result<(), String> {
        let constant = self.token()? == "const";
        let raw = self.token()?;
        let key = &raw[1..];
        if !name(key) || self.constants.contains_key(key) || self.program.globals.contains_key(key)
        {
            return Err(format!("invalid or duplicate global {raw}"));
        }
        if constant {
            self.expect("=")?;
            let (term, _) = self.term(false)?;
            if !matches!(term, Term::Literal(..)) {
                return Err("constant requires a literal".into());
            }
            self.constants.insert(key.into(), term);
        } else {
            self.expect(":")?;
            let ty = self.identifier()?;
            if !valid_type(&ty) || ty == "primitive" {
                return Err("invalid global type".into());
            }
            self.program.globals.insert(key.into(), ty);
        }
        self.expect(";")
    }
    fn declare(&mut self) -> Result<(), String> {
        let context = self.take("@context");
        let mut mapping = if self.take("@table") {
            Some(self.mapping()?)
        } else {
            None
        };
        self.expect("declare")?;
        let predicate = self.identifier()?;
        self.expect("(")?;
        let mut types = Vec::new();
        let mut literals = Vec::new();
        while self.peek() != ")" {
            if self.next_is(":") && self.peek().starts_with(char::is_lowercase) {
                self.identifier()?;
                self.expect(":")?;
            }
            if valid_type(self.peek()) && !self.next_is(":") {
                types.push(self.token()?);
                literals.push(None);
            } else {
                let (term, ty) = self.term(false)?;
                if !matches!(term, Term::Literal(..)) {
                    return Err("expected declaration type or literal".into());
                }
                types.push(ty);
                literals.push(Some(term));
            }
            if !self.take(",") {
                break;
            }
        }
        self.expect(")")?;
        self.expect(";")?;
        if types.is_empty() {
            return Err("Expected at least one declared term".into());
        }
        let relation = relation(predicate, types.len())?;
        let def = self.program.definitions.entry(relation).or_default();
        if def.declared && !context && mapping.is_none() || context && def.context {
            return Err("duplicate declaration".into());
        }
        def.declared = true;
        def.context |= context;
        if def.types.is_empty() {
            def.types = types.clone()
        } else {
            for (old, new) in def.types.iter_mut().zip(&types) {
                if old != new {
                    old.clear()
                }
            }
        }
        if let Some(mut source) = mapping.take() {
            if source.columns.len() != types.len() {
                return Err("table arity mismatch".into());
            }
            for ((_, storage), logical) in source.columns.iter().zip(&types) {
                let valid = match logical.as_str() {
                    "int" => matches!(
                        storage.as_str(),
                        "int" | "integer" | "bigint" | "timestamptz:s" | "timestamptz:ms"
                    ),
                    "boolean" => matches!(storage.as_str(), "bool" | "boolean" | "integer"),
                    "string" => matches!(storage.as_str(), "text" | "varchar"),
                    _ => matches!(storage.as_str(), "text" | "varchar" | "uuid"),
                };
                if !valid {
                    return Err(format!("invalid storage {storage} for {logical}"));
                }
            }
            source.types = types;
            source.literals = literals;
            def.mappings.push(source);
        }
        Ok(())
    }
    fn mapping(&mut self) -> Result<Mapping, String> {
        self.expect("(")?;
        let table = self.quoted()?;
        if table.is_empty() || table.split('.').any(str::is_empty) || table.matches('.').count() > 1
        {
            return Err("invalid table name".into());
        }
        let mut source = Mapping {
            table,
            ..Mapping::default()
        };
        while self.take(",") {
            let col = self.column()?;
            self.expect(":")?;
            let storage = self.quoted()?;
            source.columns.push((col, storage));
        }
        self.expect(")")?;
        loop {
            if self.take("@primary_key") {
                if !source.primary_key.is_empty() {
                    return Err("duplicate primary key".into());
                }
                self.expect("(")?;
                let key = self.quoted()?;
                self.expect(")")?;
                if !source.columns.iter().any(|(c, _)| *c == key) {
                    return Err("unknown primary key".into());
                }
                source.primary_key.push(key);
            } else if self.take("@where") {
                if source.where_expr.is_some() {
                    return Err("duplicate @where".into());
                }
                self.expect("(")?;
                source.where_expr = Some(self.where_expr(0)?);
                self.expect(")")?;
            } else {
                break;
            }
        }
        Ok(source)
    }
    fn where_expr(&mut self, depth: usize) -> Result<Where, String> {
        if depth > 64 {
            return Err("filter nesting limit".into());
        }
        let mut expr = self.where_item(depth)?;
        while self.take("or") {
            expr = Where::Or(Box::new(expr), Box::new(self.where_item(depth)?));
        }
        Ok(expr)
    }
    fn where_item(&mut self, depth: usize) -> Result<Where, String> {
        let mut expr = self.where_leaf(depth)?;
        while self.take("and") {
            expr = Where::And(Box::new(expr), Box::new(self.where_leaf(depth)?));
        }
        Ok(expr)
    }
    fn where_leaf(&mut self, depth: usize) -> Result<Where, String> {
        if self.take("(") {
            let expr = self.where_expr(depth + 1)?;
            self.expect(")")?;
            return Ok(expr);
        }
        let column = self.column()?;
        let op = self.token()?;
        if !matches!(op.as_str(), "==" | "!=") {
            return Err("invalid @where comparison".into());
        }
        let term = if self.take("null") {
            Term::Literal("null".into(), String::new())
        } else {
            self.term(false)?.0
        };
        Ok(Where::Compare(column, op, term))
    }
    fn term(&mut self, argument: bool) -> Result<(Term, String), String> {
        let s = self.token()?;
        let literal = |ty: String, value: String| Ok((Term::Literal(ty.clone(), value), ty));
        if let Some(value) = s.strip_prefix('"') {
            return literal("string".into(), value.into());
        }
        if let Some(key) = s.strip_prefix('$') {
            if !name(key) {
                return Err("invalid global".into());
            }
            return Ok((Term::Global(key.into()), String::new()));
        }
        if matches!(s.as_str(), "true" | "false") {
            return literal("boolean".into(), s);
        }
        if s.starts_with(|c: char| c.is_ascii_digit() || c == '-') {
            return literal(
                "int".into(),
                s.parse::<i64>().map_err(|_| "invalid integer")?.to_string(),
            );
        }
        if !name(&s) {
            return Err(format!("invalid term {s}"));
        }
        if s.starts_with(char::is_uppercase) && self.take(":") {
            if !valid_type(&s) {
                return Err("reserved identity type".into());
            }
            let id = self.token()?;
            let value = id.strip_prefix('"').unwrap_or(&id);
            if value.is_empty()
                || (!id.starts_with('"') && !value.chars().all(|x| x.is_alphanumeric() || x == '_'))
            {
                return Err("invalid identity".into());
            }
            return literal(s, value.into());
        }
        if s == "_" && !argument {
            return Err("unexpected wildcard".into());
        }
        let term = if s == "_" {
            Term::Wildcard
        } else {
            Term::Var(s)
        };
        if self.take(":") {
            let ty = self.identifier()?;
            if !argument || !valid_type(&ty) {
                return Err("invalid qualifier".into());
            }
            return Ok((term, ty));
        }
        if self.take(".") {
            if term == Term::Wildcard {
                return Err("wildcard attribute".into());
            }
            let property = self.identifier()?;
            self.attribute += 1;
            let value = Term::Var(format!("#attribute{}", self.attribute));
            self.lookups.push(Atom {
                relation: ("has_attribute".into(), 3),
                terms: vec![
                    term,
                    Term::Literal("string".into(), property),
                    value.clone(),
                ],
                types: vec![String::new(), "string".into(), String::new()],
            });
            return Ok((value, String::new()));
        }
        Ok((term, String::new()))
    }
    fn atom(&mut self) -> Result<Atom, String> {
        let predicate = self.identifier()?;
        self.expect("(")?;
        let mut terms = Vec::new();
        let mut types = Vec::new();
        while self.peek() != ")" {
            let (term, ty) = self.term(true)?;
            terms.push(term);
            types.push(ty);
            if !self.take(",") {
                break;
            }
        }
        self.expect(")")?;
        Ok(Atom {
            relation: relation(predicate, terms.len())?,
            terms,
            types,
        })
    }
    fn rule(&mut self) -> Result<(), String> {
        if self.next_is(":") {
            self.identifier()?;
            self.expect(":")?;
        }
        let head = self.atom()?;
        if !self.lookups.is_empty() {
            return Err("attribute in rule head".into());
        }
        let arms = if self.take("if") {
            self.disjunction(0)?
        } else {
            if head
                .terms
                .iter()
                .any(|t| matches!(t, Term::Var(_) | Term::Wildcard))
            {
                return Err("fact requires grounded terms".into());
            }
            vec![Vec::new()]
        };
        self.expect(";")?;
        self.add_rules(head, arms);
        Ok(())
    }
    fn add_rules(&mut self, head: Atom, arms: Arms) {
        let def = self
            .program
            .definitions
            .entry(head.relation.clone())
            .or_default();
        if def.types.is_empty() {
            def.types = vec![String::new(); head.terms.len()]
        }
        for arm in arms {
            let mut clause = Clause {
                head: head.clone(),
                ..Clause::default()
            };
            for part in arm {
                match part {
                    Part::Join(a) => clause.joins.push(a),
                    Part::Test(t) => clause.tests.push(t),
                    Part::Filter(t, values) => clause.literal_filters.push((t, values)),
                }
            }
            def.clauses.push(clause);
        }
    }
    fn disjunction(&mut self, depth: usize) -> Result<Arms, String> {
        if depth > 64 {
            return Err("rule nesting limit".into());
        }
        let mut arms = Vec::new();
        let mut saw_and = false;
        let mut saw_or = false;
        loop {
            let mut factors = Vec::new();
            loop {
                factors.push(if self.take("(") {
                    let nested = self.disjunction(depth + 1)?;
                    self.expect(")")?;
                    nested
                } else {
                    vec![self.part()?]
                });
                if !self.take("and") {
                    break;
                }
                saw_and = true;
            }
            arms.extend(self.conjoin(factors)?);
            if !self.take("or") {
                break;
            }
            saw_or = true;
        }
        if self.strict && saw_and && saw_or {
            return Err("parenthesize mixed conjunctions and disjunctions".into());
        }
        Ok(arms)
    }
    /// A positive sibling can supply a literal filter's variable on either
    /// side of the disjunction. Fold before counting the DNF product.
    fn conjoin(&mut self, mut factors: Vec<Arms>) -> Result<Arms, String> {
        let supplied: BTreeSet<_> = factors
            .iter()
            .flat_map(|factor| {
                let mut common: Option<BTreeSet<String>> = None;
                for arm in factor {
                    let names = arm
                        .iter()
                        .filter_map(|part| match part {
                            Part::Join(atom) => Some(atom),
                            _ => None,
                        })
                        .flat_map(|atom| &atom.terms)
                        .filter_map(Term::variable)
                        .map(str::to_owned)
                        .collect::<BTreeSet<_>>();
                    if let Some(existing) = &mut common {
                        existing.retain(|name| names.contains(name))
                    } else {
                        common = Some(names)
                    }
                }
                common.unwrap_or_default()
            })
            .collect();
        let mut result = vec![Vec::new()];
        let last = factors.len().saturating_sub(1);
        for (index, factor) in factors.iter_mut().enumerate() {
            if (self.program.database.is_none() || index == last)
                && let Some(filter) = literal_group(factor, &supplied)
            {
                *factor = vec![vec![filter]]
            }
            if result.len() * factor.len() > 8 {
                *factor = self.extract(std::mem::take(factor))?
            }
            result = result
                .into_iter()
                .flat_map(|prefix| {
                    factor.iter().map(move |suffix| {
                        let mut arm = prefix.clone();
                        arm.extend_from_slice(suffix);
                        arm
                    })
                })
                .collect();
        }
        Ok(result)
    }
    fn extract(&mut self, arms: Arms) -> Result<Arms, String> {
        let mut shared: Option<BTreeSet<String>> = None;
        for arm in &arms {
            let names: BTreeSet<_> = arm
                .iter()
                .filter_map(|part| match part {
                    Part::Join(atom) => Some(atom),
                    _ => None,
                })
                .flat_map(|a| &a.terms)
                .filter_map(Term::variable)
                .map(str::to_owned)
                .collect();
            if let Some(common) = &mut shared {
                common.retain(|name| names.contains(name))
            } else {
                shared = Some(names)
            }
        }
        let names = shared.unwrap_or_default();
        if !(1..=3).contains(&names.len()) {
            return Err("disjunction exceeds helper arity".into());
        }
        self.helper += 1;
        let head = Atom {
            relation: (format!("#choice{}", self.helper), names.len()),
            types: vec![String::new(); names.len()],
            terms: names.into_iter().map(Term::Var).collect(),
        };
        self.add_rules(head.clone(), arms);
        Ok(vec![vec![Part::Join(head)]])
    }
    fn part(&mut self) -> Result<Vec<Part>, String> {
        let negated = self.take("not");
        let part = if self.next_is("(") {
            let atom = self.atom()?;
            if atom.relation.0 == "eq" && atom.terms.len() == 2 {
                let mut terms = atom.terms.into_iter();
                Part::Test(Test::Compare(
                    terms.next().unwrap(),
                    if negated { "!=" } else { "=" }.into(),
                    terms.next().unwrap(),
                ))
            } else if negated {
                Part::Test(Test::Not(atom))
            } else {
                Part::Join(atom)
            }
        } else {
            let (left, _) = self.term(false)?;
            let op = self.token()?;
            let op = match (negated, op.as_str()) {
                (true, "=") => "!=",
                (true, "!=") => "=",
                (true, "<") => ">=",
                (true, ">") => "<=",
                (true, "<=") => ">",
                (true, ">=") => "<",
                (false, "=" | "!=" | "<" | ">" | "<=" | ">=") => op.as_str(),
                _ => return Err("invalid comparison".into()),
            };
            Part::Test(Test::Compare(left, op.into(), self.term(false)?.0))
        };
        if negated && !self.lookups.is_empty() {
            return Err("attribute under negation".into());
        }
        let mut parts: Vec<_> = self.lookups.drain(..).map(Part::Join).collect();
        parts.push(part);
        Ok(parts)
    }
    fn resolve(&mut self) -> Result<(), String> {
        let resolve = |term: &mut Term| -> Result<(), String> {
            if let Term::Global(key) = term {
                if let Some(value) = self.constants.get(key) {
                    *term = value.clone()
                } else if !self.program.globals.contains_key(key) {
                    return Err(format!("undeclared global {key}"));
                }
            }
            Ok(())
        };
        for def in self.program.definitions.values_mut() {
            for mapping in &mut def.mappings {
                if let Some(mut expr) = mapping.where_expr.take() {
                    let mut filters = Vec::new();
                    if resolve_where(&mut expr, &resolve, &mut filters)? {
                        mapping.filters = filters
                    } else {
                        mapping.where_expr = Some(expr)
                    }
                }
            }
            for clause in &mut def.clauses {
                for atom in std::iter::once(&mut clause.head)
                    .chain(&mut clause.joins)
                    .chain(clause.tests.iter_mut().filter_map(|t| match t {
                        Test::Not(a) => Some(a),
                        _ => None,
                    }))
                {
                    for (term, ty) in atom.terms.iter_mut().zip(&mut atom.types) {
                        resolve(term)?;
                        match term {
                            Term::Global(key) => ty.clone_from(&self.program.globals[key]),
                            Term::Literal(name, _) => ty.clone_from(name),
                            _ => {}
                        }
                    }
                }
                for test in &mut clause.tests {
                    if let Test::Compare(left, _, right) = test {
                        resolve(left)?;
                        resolve(right)?
                    }
                }
            }
        }
        Ok(())
    }
}

fn relation(name: String, arity: usize) -> Result<Relation, String> {
    if arity > 3 {
        return Err(format!("invalid predicate arity {name}/{arity}"));
    }
    Ok((name, arity))
}

fn resolve_where(
    expr: &mut Where,
    resolve: &impl Fn(&mut Term) -> Result<(), String>,
    filters: &mut Vec<(String, String, Term)>,
) -> Result<bool, String> {
    match expr {
        Where::Compare(name, op, term) => {
            resolve(term)?;
            if !matches!(term.literal_type(), "null" | "boolean" | "string" | "int") {
                return Err("invalid @where operand".into());
            }
            filters.push((name.clone(), op.clone(), term.clone()));
            Ok(true)
        }
        Where::And(l, r) | Where::Or(l, r) => {
            let left = resolve_where(l, resolve, filters)?;
            let right = resolve_where(r, resolve, filters)?;
            Ok(left && right && matches!(expr, Where::And(..)))
        }
    }
}

/// Fold lateral equalities only when their variable is already supplied by a
/// positive join. A variable introduced by equality remains an assignment.
fn literal_group(arms: &Arms, supplied: &BTreeSet<String>) -> Option<Part> {
    if arms.len() < 2 {
        return None;
    }
    let mut values = Vec::<Term>::new();
    let mut variable = None;
    for arm in arms {
        let [Part::Test(Test::Compare(l, op, r))] = arm.as_slice() else {
            return None;
        };
        if op != "=" {
            return None;
        }
        let (var, lit) = match (l, r) {
            (Term::Var(_), Term::Literal(..)) => (l, r),
            (Term::Literal(..), Term::Var(_)) => (r, l),
            _ => return None,
        };
        if variable.is_some_and(|v| v != var)
            || values
                .first()
                .is_some_and(|v| v.literal_type() != lit.literal_type())
        {
            return None;
        }
        variable = Some(var);
        if !values.contains(lit) {
            values.push(lit.clone())
        }
    }
    let var = variable?;
    supplied
        .contains(var.variable()?)
        .then(|| Part::Filter(var.clone(), values))
}

/// Lower the host AST directly, sharing the parser's clause and helper construction.
#[cfg(test)]
mod tests {
    #[test]
    fn literal_choices_before_join_fold_into_one_filter() {
        let program =
            super::compile(r#"declare role(string); p(x) if (x = "a" or x = "b") and role(x);"#)
                .unwrap();
        let clauses = &program.definitions[&("p".into(), 1)].clauses;
        assert_eq!(clauses.len(), 1);
        assert_eq!(clauses[0].literal_filters[0].1.len(), 2);
    }
    #[test]
    fn bounded_disjunction_carries_shared_variable() {
        let program = super::compile(
            r#"
            declare a(User); declare b(User);
            p(x) if (a(x) or b(x)) and (a(x) or b(x))
                and (a(x) or b(x)) and (a(x) or b(x));
        "#,
        )
        .unwrap();
        assert!(program.definitions.values().all(|d| d.clauses.len() <= 8));
        assert!(
            program
                .definitions
                .keys()
                .any(|(name, arity)| name.starts_with('#') && *arity == 1)
        );
    }
}
