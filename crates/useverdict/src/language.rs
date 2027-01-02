mod invariant;

use crate::clause::{self, Atom, Clause, Definition, Mapping, Relation, Term, Test, Where};
pub use invariant::DataInvariant;
use invariant::Invariant;
use std::collections::{BTreeMap, BTreeSet};

/// Validate a program that requires a mapped database.
pub fn compile_mapped(src: &str) -> Result<clause::Program, String> {
    parse_program(
        src,
        ParseOptions {
            host_mode: "mapped",
            ..Default::default()
        },
    )
    .map(lower)
}

/// Compile a program, including nullary relations used by the internal IR.
pub fn compile(src: &str) -> Result<clause::Program, String> {
    parse_syntax(src)?.compile()
}

/// Public SDK callers always require predicates of arity one through three.
pub(crate) fn compile_sdk(src: &str, dialect: &str) -> Result<clause::Program, String> {
    let mut parser = parse_syntax(src)?;
    // Headerless SQLite queries historically evaluate identity ordering as false.
    parser.local_identity_order = dialect == "sqlite" && parser.program.database.is_none();
    parser.check_arity()?;
    parser.compile()
}

/// SQL planning needs inferred column types and linearized closures.
fn lower(mut program: Program) -> clause::Program {
    program.program.lower();
    program.program
}

/// Host constraints applied after parsing the program syntax.
#[derive(Default)]
pub struct ParseOptions<'a> {
    pub host_mode: &'a str,
    pub profile: &'a str,
    pub dialect: &'a str,
    pub ignore_database_directives: bool,
    pub synthesize_undeclared_facts: bool,
}

pub type Tag = (String, String);

/// Source-level metadata survives clause expansion without affecting SQL.
pub struct Program {
    pub program: clause::Program,
    pub signatures: Signatures,
    pub data_invariants: Vec<DataInvariant>,
    pub tags: Vec<Vec<Tag>>,
    pub declarations: Vec<Declaration>,
    pub entity_types: BTreeSet<String>,
}

#[deprecated(note = "use Program")]
pub type Policy = Program;

pub struct Declaration {
    pub relation: Relation,
    pub context: bool,
    pub mapping: Mapping,
}

/// Parse the source once, then validate it for the selected host.
pub fn parse_program(src: &str, options: ParseOptions<'_>) -> Result<Program, String> {
    let parser = parse_syntax(src)?;
    parser.check_arity()?;
    parser.validate(options)
}

#[deprecated(note = "use parse_program")]
pub fn parse_policy(src: &str, options: ParseOptions<'_>) -> Result<Program, String> {
    parse_program(src, options)
}

fn parse_syntax(src: &str) -> Result<Parser, String> {
    let mut parser = Parser {
        tokens: lex(src)?,
        ..Default::default()
    };
    parser.parse()?;
    Ok(parser)
}

fn unicode_unit(input: &mut std::str::Chars<'_>) -> Result<u16, String> {
    let mut unit = 0;
    for _ in 0..4 {
        let digit = input
            .next()
            .and_then(|c| c.to_digit(16))
            .ok_or("invalid Unicode escape")?;
        unit = unit * 16 + digit as u16;
    }
    Ok(unit)
}

/// Decode a quoted token, including adjacent UTF-16 surrogate escapes.
fn string(input: &mut std::str::Chars<'_>) -> Result<String, String> {
    let mut value = String::new();
    loop {
        let next = input.next().ok_or("unterminated string")?;
        match next {
            '"' => return Ok(value),
            '\\' => value.push(match input.next().ok_or("unterminated escape")? {
                'n' => '\n',
                't' => '\t',
                'r' => '\r',
                c @ ('"' | '\\') => c,
                'u' => {
                    let first = unicode_unit(input)?;
                    let mut second = None;
                    if (0xd800..=0xdbff).contains(&first) {
                        if !input.as_str().starts_with("\\u") {
                            return Err("missing low surrogate".into());
                        }
                        input.next();
                        input.next();
                        second = Some(unicode_unit(input)?);
                    }
                    char::decode_utf16(std::iter::once(first).chain(second))
                        .next()
                        .unwrap()
                        .map_err(|_| "invalid surrogate")?
                }
                _ => return Err("invalid escape".into()),
            }),
            c if c < ' ' => return Err("control character in string".into()),
            c => value.push(c),
        }
    }
}

fn tag(input: &mut std::str::Chars<'_>) -> Result<String, String> {
    let raw = input.as_str();
    let tail =
        raw.trim_start_matches(|c: char| c.is_ascii_alphanumeric() || matches!(c, '_' | '-'));
    let name = &raw[..raw.len() - tail.len()];
    if !name.starts_with(|c: char| c.is_ascii_alphabetic() || c == '_') {
        return Err("invalid tag key".into());
    }
    let mut token = format!("#{name}");
    *input = tail.chars();
    if let Some(rest) = tail.strip_prefix(':') {
        *input = rest.chars();
        let value = if rest.starts_with('"') {
            input.next();
            string(input)?
        } else {
            let tail = rest.trim_start_matches(|c: char| {
                c.is_ascii_alphanumeric() || matches!(c, '_' | '-' | '.')
            });
            *input = tail.chars();
            rest[..rest.len() - tail.len()].to_owned()
        };
        if value.is_empty() {
            return Err("empty tag value".into());
        }
        token.push(':');
        token.push_str(&value);
    }
    Ok(token)
}

fn lex(source: &str) -> Result<Vec<String>, String> {
    let mut tokens = Vec::new();
    let mut input = source.chars();
    while let Some(ch) = input.next() {
        if matches!(ch, ' ' | '\t' | '\r' | '\n') {
            continue;
        }
        if ch == '/' && input.as_str().starts_with('/') {
            for c in input.by_ref() {
                if c == '\n' {
                    break;
                }
            }
            continue;
        }
        let mut tok = String::from(ch);
        if ch == '"' {
            tok.push_str(&string(&mut input)?);
        } else if ch == '#' {
            tok = tag(&mut input)?;
        } else if ch.is_ascii_alphabetic() || matches!(ch, '_' | '$' | '@') {
            if ch == '@' {
                while input.as_str().starts_with([' ', '\r', '\n', '\t']) {
                    input.next();
                }
            }
            let rest = input.as_str();
            let tail = rest.trim_start_matches(|c: char| c.is_ascii_alphanumeric() || c == '_');
            tok.push_str(&rest[..rest.len() - tail.len()]);
            input = tail.chars();
        } else if ch.is_ascii_digit() || ch == '-' {
            let rest = input.as_str();
            let tail = rest.trim_start_matches(|c: char| c.is_ascii_digit());
            tok.push_str(&rest[..rest.len() - tail.len()]);
            input = tail.chars();
        } else if matches!(ch, '<' | '>' | '=' | '!') {
            if input.as_str().starts_with('=') {
                input.next();
                tok.push('=');
            }
        } else if !"(),.:;?{}".contains(ch) {
            return Err("unexpected character".into());
        }
        tokens.push(tok);
    }
    Ok(tokens)
}

#[derive(Default)]
struct Parser {
    scopes: Vec<Vec<Tag>>,
    tags: Vec<Vec<Tag>>,
    declarations: Vec<Declaration>,
    entity_types: BTreeSet<String>,
    labels: BTreeSet<String>,
    assumption_count: usize,
    invariants: Vec<Invariant>,
    facts: BTreeSet<(Relation, Vec<Term>)>,
    local_identity_order: bool,
    global_fact: bool,
    negated_comparison: bool,
    tokens: Vec<String>,
    pos: usize,
    program: clause::Program,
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
    matches!(name, "int" | "boolean" | "string" | "timestamptz")
        || (name.starts_with(char::is_uppercase)
            && !matches!(
                name,
                "Integer" | "Int" | "Bool" | "Boolean" | "String" | "Number"
            ))
}

fn name(token: &str) -> bool {
    token.starts_with(|ch: char| ch.is_ascii_alphabetic() || ch == '_')
        && token
            .chars()
            .all(|ch| ch.is_ascii_alphanumeric() || ch == '_')
}

fn identifier(token: &str) -> bool {
    name(token)
        && token.starts_with(char::is_lowercase)
        && !matches!(token, "if" | "and" | "or" | "not" | "true" | "false")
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
        if !identifier(&s) {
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
            let col = self.token()?;
            if !name(&col) {
                return Err("invalid column".into());
            }
            col
        };
        if s.is_empty() {
            return Err("empty column".into());
        }
        Ok(s)
    }
    fn parse(&mut self) -> Result<(), String> {
        while !self.peek().is_empty() {
            if self.statement_label()?.is_some() && self.peek().starts_with(['@', '}']) {
                return Err("expected statement after label".into());
            }
            match self.peek() {
                "@data_invariant" => {
                    self.token()?;
                    self.assumption_count += 1;
                    self.data_invariant()?;
                }
                "@tag" => {
                    self.token()?;
                    self.expect("(")?;
                    let mut tags = vec![self.tag()?];
                    while self.take(",") {
                        tags.push(self.tag()?);
                    }
                    self.expect(")")?;
                    self.expect("{")?;
                    self.scopes.push(tags);
                }
                "}" => {
                    self.token()?;
                    self.scopes.pop().ok_or("unexpected }")?;
                    self.take(";");
                }
                "@profile" | "@database" => {
                    if !self.scopes.is_empty() {
                        return Err("root annotation in tag block".into());
                    }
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
                "declare" if !self.next_is("(") && !self.next_is(":") => self.declare()?,
                "@table" | "@context" => self.declare()?,
                "commit" | "delete" | "let" | "query" | "assert"
                    if !self.next_is("(") && !self.next_is(":") =>
                {
                    return Err("script statement in policy".into());
                }
                "verify" | "test"
                    if self
                        .tokens
                        .get(self.pos + 1)
                        .is_some_and(|t| t.starts_with('"')) =>
                {
                    self.token()?;
                    if !self.scopes.is_empty() {
                        return Err("verification requires root scope".into());
                    }
                    self.quoted()?;
                    self.expect("{")?;
                    self.block()?;
                }
                "assume" if self.bare_assumption() => {
                    if !self.scopes.is_empty() {
                        return Err("assume requires root scope".into());
                    }
                    self.token()?;
                    self.assumption_count += 1;
                    self.skip_formula(0)?;
                    if self.take("if") {
                        self.skip_formula(0)?;
                    }
                    self.take(";");
                }
                _ => self.rule()?,
            }
        }
        if !self.scopes.is_empty() {
            return Err("unclosed tag block".into());
        }
        Ok(())
    }

    /// All statements share the root label namespace, including tagged rules.
    fn statement_label(&mut self) -> Result<Option<String>, String> {
        if !self.next_is(":") {
            return Ok(None);
        }
        let label = self.identifier()?;
        self.expect(":")?;
        if !self.labels.insert(label.clone()) {
            return Err("duplicate label".into());
        }
        Ok(Some(label))
    }

    /// A parenthesized assumption contains formula syntax inside the group.
    fn bare_assumption(&self) -> bool {
        if !self.next_is("(") {
            return true;
        }
        for token in &self.tokens[self.pos + 2..] {
            match token.as_str() {
                ")" | "," | ";" => return false,
                "(" | "not" | "and" | "or" | "=" | "!=" | "<" | ">" | "<=" | ">=" => return true,
                _ => {}
            }
        }
        false
    }

    fn tag(&mut self) -> Result<Tag, String> {
        let token = self.token()?;
        let raw = token.strip_prefix('#').ok_or("expected tag")?;
        let (key, value) = raw.split_once(':').unwrap_or((raw, ""));
        Ok((key.into(), value.into()))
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
        if !identifier(key)
            || self.constants.contains_key(key)
            || self.program.globals.contains_key(key)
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
            let ty = self.token()?;
            if !valid_type(&ty) || ty == "primitive" {
                return Err("invalid global type".into());
            }
            self.program.globals.insert(key.into(), ty);
        }
        self.expect(";")
    }
    fn declare(&mut self) -> Result<(), String> {
        let context = self.take("@context");
        let mapping = if self.take("@table") {
            Some(self.mapping()?)
        } else {
            None
        };
        if context || mapping.is_some() {
            self.statement_label()?;
        }
        self.expect("declare")?;
        let predicate = self.identifier()?;
        self.expect("(")?;
        let mut types = Vec::new();
        let mut literals = Vec::new();
        while self.peek() != ")" {
            if self.next_is(":") && identifier(self.peek()) {
                self.token()?;
                self.expect(":")?;
            }
            if valid_type(self.peek()) && !self.next_is(":") {
                types.push(self.token()?);
                literals.push(None);
            } else {
                let (term, ty) = self.term(true)?;
                if !matches!(term, Term::Literal(..) | Term::Wildcard) || ty.is_empty() {
                    return Err("expected declaration type or literal".into());
                }
                types.push(ty);
                literals.push(matches!(term, Term::Literal(..)).then_some(term));
            }
            if !self.take(",") {
                break;
            }
        }
        self.expect(")")?;
        self.take(";");
        if types.is_empty() {
            return Err("Expected at least one declared term".into());
        }
        let relation = relation(predicate, types.len())?;
        let mut source = mapping.unwrap_or_default();
        source.types = types;
        source.literals = literals;
        self.declarations.push(Declaration {
            relation,
            context,
            mapping: source,
        });
        Ok(())
    }
    fn mapping(&mut self) -> Result<Mapping, String> {
        self.expect("(")?;
        let table = self.quoted()?;
        if table.is_empty() {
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
                if key.is_empty() {
                    return Err("empty primary key".into());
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
        if !matches!(op.as_str(), "==" | "!=" | "<" | ">" | "<=" | ">=") {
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
            if !identifier(key) {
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
        if !name(&s) || matches!(s.as_str(), "integer" | "number" | "bool") {
            return Err(format!("invalid term {s}"));
        }
        if s.starts_with(char::is_uppercase) && self.take(":") {
            if !valid_type(&s) {
                return Err("reserved identity type".into());
            }
            let id = self.token()?;
            let value = id.strip_prefix('"').unwrap_or(&id);
            if !id.starts_with('"')
                && !(value.chars().all(|x| x.is_ascii_alphanumeric() || x == '_')
                    || value
                        .strip_prefix('-')
                        .is_some_and(|n| !n.is_empty() && n.bytes().all(|b| b.is_ascii_digit())))
            {
                return Err("invalid identity".into());
            }
            return literal(s, value.into());
        }
        if s != "_" && !identifier(&s) {
            return Err("invalid variable".into());
        }
        if s == "_" && !argument {
            return Err("unexpected wildcard".into());
        }
        let term = if s == "_" {
            Term::Wildcard
        } else {
            Term::Var(s)
        };
        let qualifier = if self.take(":") {
            let ty = self.token()?;
            if !valid_type(&ty) {
                return Err("invalid qualifier".into());
            }
            ty
        } else {
            String::new()
        };
        if self.take(".") {
            if term == Term::Wildcard {
                return Err("wildcard attribute".into());
            }
            let property = self.identifier()?;
            self.attribute += 1;
            let value = Term::Var(format!("@attribute{}", self.attribute));
            self.lookups.push(Atom {
                relation: ("has_attribute".into(), 3),
                terms: vec![
                    term,
                    Term::Literal("string".into(), property),
                    value.clone(),
                ],
                types: vec![qualifier, "string".into(), String::new()],
            });
            return Ok((value, String::new()));
        }
        Ok((term, qualifier))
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
        let head = self.atom()?;
        if self.peek() == "?" {
            return Err("script query in policy".into());
        }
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
            self.global_fact |= head.terms.iter().any(|t| matches!(t, Term::Global(_)));
            if !self
                .facts
                .insert((head.relation.clone(), head.terms.clone()))
            {
                return Err("duplicate fact".into());
            }
            vec![Vec::new()]
        };
        let mut tags: BTreeSet<_> = self.scopes.iter().flatten().cloned().collect();
        while self.peek().starts_with('#') {
            tags.insert(self.tag()?);
        }
        self.tags.push(tags.into_iter().collect());
        self.take(";");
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

        loop {
            let mut factors = Vec::new();
            loop {
                while self.peek() == "not" && self.next_is("not") {
                    self.pos += 2;
                }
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
            }
            arms.extend(self.conjoin(factors)?);
            if !self.take("or") {
                break;
            }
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
            relation: (format!("@choice{}", self.helper), names.len()),
            types: vec![String::new(); names.len()],
            terms: names.into_iter().map(Term::Var).collect(),
        };
        self.add_rules(head.clone(), arms);
        Ok(vec![vec![Part::Join(head)]])
    }
    /// Parse comparisons before SQL lowering discards operand qualifiers.
    fn formula_atom(&mut self) -> Result<(Atom, Option<String>), String> {
        if self.next_is("(") {
            let atom = self.atom()?;
            let op = match atom.relation.0.as_str() {
                "eq" => "=",
                "neq" => "!=",
                "lt" => "<",
                "lte" => "<=",
                "gt" => ">",
                "gte" => ">=",
                _ => return Ok((atom, None)),
            };
            if atom.terms.len() != 2 {
                return Err("comparison arity".into());
            }
            return Ok((atom, Some(op.into())));
        }
        let (left, left_type) = self.term(false)?;
        let op = self.token()?;
        if !matches!(op.as_str(), "=" | "!=" | "<" | ">" | "<=" | ">=") {
            return Err("invalid comparison".into());
        }
        let (right, right_type) = self.term(false)?;
        Ok((
            Atom {
                relation: (String::new(), 2),
                terms: vec![left, right],
                types: vec![left_type, right_type],
            },
            Some(op),
        ))
    }

    fn part(&mut self) -> Result<Vec<Part>, String> {
        let negated = self.take("not");
        let (atom, op) = self.formula_atom()?;
        let part = if let Some(op) = op {
            if atom.terms.contains(&Term::Wildcard) {
                return Err("wildcard comparison".into());
            }
            self.negated_comparison |= negated;
            Part::Test(Test::Compare(
                atom.terms[0].clone(),
                op,
                atom.terms[1].clone(),
            ))
        } else if negated {
            Part::Test(Test::Not(atom))
        } else {
            Part::Join(atom)
        };
        if negated && !self.lookups.is_empty() {
            return Err("attribute under negation".into());
        }
        let mut parts: Vec<_> = self.lookups.drain(..).map(Part::Join).collect();
        parts.push(part);
        Ok(parts)
    }

    /// A database header selects mapped validation even for general queries.
    fn compile(self) -> Result<clause::Program, String> {
        let mut options = ParseOptions::default();
        if self.program.database.is_some() {
            self.check_arity()?;
            options.host_mode = "mapped";
        }
        self.validate(options).map(lower)
    }

    fn check_arity(&self) -> Result<(), String> {
        if self.program.definitions.keys().any(|r| r.1 == 0)
            || self
                .program
                .definitions
                .values()
                .flat_map(|d| &d.clauses)
                .flat_map(Clause::inputs)
                .any(|(a, _)| a.relation.1 == 0)
        {
            return Err("nullary predicate".into());
        }
        Ok(())
    }

    /// Validate physical mappings only for hosts that consume them.
    fn validate(mut self, options: ParseOptions<'_>) -> Result<Program, String> {
        let mode = options.host_mode;
        let logical = matches!(mode, "managed" | "test");
        if !matches!(mode, "" | "mapped" | "managed" | "test") {
            return Err("unknown host mode".into());
        }
        if mode == "mapped" {
            let db = self
                .program
                .database
                .as_deref()
                .ok_or("expected @database at root scope")?;
            if !options.dialect.is_empty() && options.dialect != db {
                return Err("dialect mismatch".into());
            }
        }
        if mode == "managed"
            && !options.ignore_database_directives
            && (self.program.database.is_some()
                || self
                    .declarations
                    .iter()
                    .any(|d| !d.mapping.table.is_empty()))
        {
            return Err("physical mappings in managed policy".into());
        }
        if !options.profile.is_empty() {
            if !matches!(options.profile, "authorization" | "general")
                || self
                    .program
                    .profile
                    .as_deref()
                    .is_some_and(|p| p != options.profile)
            {
                return Err("profile mismatch".into());
            }
            self.program.profile = Some(options.profile.into());
        }
        if self.global_fact || self.negated_comparison {
            return Err("invalid policy clause".into());
        }
        for d in &self.declarations {
            let source = &d.mapping;
            if mode == "mapped" && source.table.is_empty() && !d.context {
                return Err("mapped declaration requires @table or @context".into());
            }
            if !logical && !source.table.is_empty() {
                validate_mapping(source, self.program.database.as_deref())?;
            }
            let def = self
                .program
                .definitions
                .entry(d.relation.clone())
                .or_default();
            if !def.declared {
                def.types.clone_from(&source.types);
            } else {
                for (old, new) in def.types.iter_mut().zip(&source.types) {
                    if old != new {
                        old.clear();
                    }
                }
            }
            def.declared = true;
            def.context |= d.context;
            if d.context && !def.context_types.contains(&source.types) {
                def.context_types.push(source.types.clone());
            }
            if !logical && !source.table.is_empty() {
                def.mappings.push(source.clone());
            }
        }
        if options.synthesize_undeclared_facts {
            let missing: BTreeSet<_> = self
                .program
                .definitions
                .values()
                .flat_map(|d| &d.clauses)
                .flat_map(Clause::inputs)
                .map(|(a, _)| &a.relation)
                .filter(|r| !self.program.definitions.contains_key(*r))
                .cloned()
                .collect();
            for relation in missing {
                let types = vec![String::new(); relation.1];
                self.program.definitions.insert(
                    relation.clone(),
                    Definition {
                        declared: true,
                        types: types.clone(),
                        ..Default::default()
                    },
                );
                self.declarations.push(Declaration {
                    relation,
                    context: false,
                    mapping: Mapping {
                        types,
                        ..Default::default()
                    },
                });
            }
        }
        self.resolve()?;
        self.validate_rules()?;
        self.validate_bindings()?;
        let mut signatures = Signatures::new();
        for declaration in &self.declarations {
            signatures
                .entry(declaration.relation.clone())
                .or_default()
                .insert(declaration.mapping.types.clone());
        }
        let data_invariants = invariant::validate(&mut self, &signatures)?;
        for relation in self.program.definitions.keys() {
            signatures.entry(relation.clone()).or_default();
        }
        specialize(&self.program, &mut signatures, self.local_identity_order)?;
        Ok(Program {
            program: self.program,
            signatures,
            data_invariants,
            tags: self.tags,
            declarations: self.declarations,
            entity_types: self.entity_types,
        })
    }

    /// Check source qualifiers before type inference adds inferred constraints.
    fn validate_rules(&mut self) -> Result<(), String> {
        let auth = self.program.profile.as_deref() != Some("general");
        let entities = &mut self.entity_types;
        let mut collect = |ty: &String| {
            if ty.starts_with(char::is_uppercase) {
                entities.insert(ty.clone());
            }
        };
        self.program.globals.values().for_each(&mut collect);
        for d in &self.declarations {
            d.mapping.types.iter().for_each(&mut collect);
        }
        for (relation, def) in &self.program.definitions {
            if auth && relation.0 == "authorize" {
                return Err("reserved authorize".into());
            }
            for clause in &def.clauses {
                let mut qualifiers = BTreeMap::new();
                for atom in std::iter::once(&clause.head).chain(clause.inputs().map(|(a, _)| a)) {
                    atom.types.iter().for_each(&mut collect);
                    for (term, ty) in atom.terms.iter().zip(&atom.types) {
                        if let Term::Var(name) = term {
                            if !ty.is_empty()
                                && qualifiers.insert(name, ty).is_some_and(|old| old != ty)
                            {
                                return Err("conflicting qualifiers".into());
                            }
                        }
                    }
                }
                for (atom, negative) in clause.inputs() {
                    if auth && matches!(atom.relation.0.as_str(), "allow" | "deny" | "authorize") {
                        return Err("terminal predicate in body".into());
                    }
                    if auth
                        && negative
                        && self
                            .program
                            .definitions
                            .get(&atom.relation)
                            .is_some_and(|d| {
                                d.clauses
                                    .iter()
                                    .any(|c| !c.joins.is_empty() || !c.tests.is_empty())
                            })
                    {
                        return Err("negation requires facts".into());
                    }
                }
                for test in &clause.tests {
                    if let Test::Compare(left, op, right) = test {
                        for term in [left, right] {
                            if let Term::Literal(ty, _) = term {
                                collect(ty);
                                if !matches!(op.as_str(), "=" | "!=")
                                    && ty.starts_with(char::is_uppercase)
                                {
                                    return Err("identity ordering".into());
                                }
                            }
                        }
                    }
                }
            }
        }
        Ok(())
    }

    /// Validate source bindings before SQL lowering specializes terminal outputs.
    fn validate_bindings(&mut self) -> Result<(), String> {
        let auth = self.program.profile.as_deref() != Some("general");
        let relations: BTreeSet<_> = self.program.definitions.keys().cloned().collect();
        for (relation, def) in &mut self.program.definitions {
            let terminal =
                auth && relation.1 == 3 && matches!(relation.0.as_str(), "allow" | "deny");
            for clause in &mut def.clauses {
                let mut bound: BTreeSet<_> = clause
                    .joins
                    .iter()
                    .flat_map(|a| &a.terms)
                    .filter_map(Term::variable)
                    .map(str::to_owned)
                    .collect();
                loop {
                    let before = bound.len();
                    for test in &clause.tests {
                        if let Test::Compare(a, op, b) = test {
                            if op != "=" {
                                continue;
                            }
                            for (left, right) in [(a, b), (b, a)] {
                                if let Term::Var(name) = left {
                                    if right.variable().is_none_or(|v| bound.contains(v))
                                        && bound.insert(name.clone())
                                    {
                                        clause.equalities.push((name.clone(), right.clone()));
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
                for (index, (term, ty)) in
                    clause.head.terms.iter().zip(&clause.head.types).enumerate()
                {
                    if missing(term) && !(terminal && !ty.is_empty()) {
                        return Err("unbound head".into());
                    }
                    if missing(term) || *term == Term::Wildcard {
                        clause.unbound.push(index);
                    }
                }
                for (atom, _) in clause.inputs() {
                    if !relations.contains(&atom.relation) || atom.terms.iter().any(missing) {
                        return Err("unknown predicate or unbound variable".into());
                    }
                }
                for test in &clause.tests {
                    if let Test::Compare(a, _, b) = test {
                        if missing(a) || missing(b) {
                            return Err("unbound comparison".into());
                        }
                    }
                }
            }
        }
        self.program.stratify()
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

pub type Signatures = BTreeMap<Relation, BTreeSet<Vec<String>>>;

/// Propagate each compatible input signature independently through recursive rules.
fn specialize(
    program: &clause::Program,
    variants: &mut Signatures,
    local_identity_order: bool,
) -> Result<(), String> {
    loop {
        let mut changed = false;
        for (relation, def) in &program.definitions {
            for clause in &def.clauses {
                for types in rule_signatures(clause, variants, local_identity_order)? {
                    changed |= variants.entry(relation.clone()).or_default().insert(types);
                }
            }
        }
        if !changed {
            return Ok(());
        }
    }
}

/// Return the distinct head types reachable through compatible joins.
pub fn signatures(clause: &Clause, variants: &Signatures) -> Result<Vec<Vec<String>>, String> {
    rule_signatures(clause, variants, false)
}

/// Match one declaration while preserving variable assignments across atoms.
fn match_types<'a>(
    atom: &'a Atom,
    types: &'a [String],
    vars: &mut BTreeMap<&'a str, &'a str>,
) -> bool {
    atom.terms
        .iter()
        .zip(&atom.types)
        .zip(types)
        .all(|((term, qualifier), ty)| {
            let name = term.variable();
            let known = if qualifier.is_empty() {
                name.and_then(|v| vars.get(v).copied()).unwrap_or("")
            } else {
                qualifier
            };
            if !known.is_empty() && !ty.is_empty() && known != ty {
                return false;
            }
            if let Some(v) = name.filter(|_| !ty.is_empty()) {
                vars.insert(v, ty);
            }
            true
        })
}

fn rule_signatures(
    clause: &Clause,
    variants: &Signatures,
    local_identity_order: bool,
) -> Result<Vec<Vec<String>>, String> {
    let head = &clause.head;
    let initial: BTreeMap<_, _> = head
        .terms
        .iter()
        .zip(&head.types)
        .filter_map(|(term, ty)| {
            term.variable()
                .filter(|_| !ty.is_empty())
                .map(|name| (name, ty.as_str()))
        })
        .collect();
    let mut branches = vec![initial];
    for join in &clause.joins {
        let mut next = Vec::new();
        for branch in &branches {
            for types in variants.get(&join.relation).into_iter().flatten() {
                let mut vars = branch.clone();
                let compatible = match_types(join, types, &mut vars);
                if compatible {
                    next.push(vars);
                }
                if next.len() > 4096 {
                    return Err("too many typed alternatives".into());
                }
            }
        }
        branches = next;
    }
    let mut results = Vec::new();
    for mut vars in branches {
        for (name, term) in &clause.equalities {
            let ty = term
                .variable()
                .and_then(|v| vars.get(v).copied())
                .unwrap_or_else(|| term.literal_type());
            if !ty.is_empty() {
                vars.entry(name).or_insert(ty);
            }
        }
        for test in &clause.tests {
            if let Test::Compare(a, op, b) = test {
                if !local_identity_order
                    && !matches!(op.as_str(), "=" | "!=")
                    && [a, b].iter().any(|t| {
                        t.variable()
                            .and_then(|v| vars.get(v).copied())
                            .unwrap_or_else(|| t.literal_type())
                            .starts_with(char::is_uppercase)
                    })
                {
                    return Err("identity ordering".into());
                }
            }
        }
        results.push(
            head.terms
                .iter()
                .zip(&head.types)
                .map(|(term, ty)| {
                    if ty.is_empty() {
                        term.variable()
                            .and_then(|v| vars.get(v).copied())
                            .unwrap_or("")
                            .to_owned()
                    } else {
                        ty.clone()
                    }
                })
                .collect(),
        );
    }
    Ok(results)
}

fn validate_mapping(source: &Mapping, database: Option<&str>) -> Result<(), String> {
    if source.columns.len() != source.types.len() {
        return Err("table arity mismatch".into());
    }
    if source
        .primary_key
        .iter()
        .any(|k| !source.columns.iter().any(|(col, _)| col == k))
    {
        return Err("unknown primary key".into());
    }
    for ((_, storage), logical) in source.columns.iter().zip(&source.types) {
        if database == Some("sqlite") && !matches!(storage.as_str(), "text" | "integer" | "boolean")
        {
            return Err(format!("unsupported SQLite column type {storage}"));
        }
        let valid = match logical.as_str() {
            "int" => matches!(
                storage.as_str(),
                "integer" | "bigint" | "timestamptz:s" | "timestamptz:ms"
            ),
            "boolean" | "timestamptz" => logical == storage,
            _ => matches!(storage.as_str(), "text" | "varchar" | "uuid"),
        };
        if !valid {
            return Err(format!("invalid storage {storage} for {logical}"));
        }
    }
    Ok(())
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
            if term.literal_type() == "null" && !matches!(op.as_str(), "==" | "!=") {
                return Err("invalid null comparison".into());
            }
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

#[cfg(test)]
mod tests {
    #[test]
    fn mapped_rules_preserve_declared_types() {
        let program = super::compile_mapped(
            r#"@database("sqlite")
            @table("roles", actor: "text", role: "text") declare role(User, string);
            role(u: User, "editor") if role(u, "admin");"#,
        )
        .unwrap();
        assert_eq!(
            program.definitions[&("role".into(), 2)].types,
            ["User", "string"]
        );
    }

    #[test]
    fn named_declaration_arguments_preserve_logical_types() {
        let source = r#"@database("postgres")
            @table("document_owners", document_id: "text", owner_id: "text")
            declare owner(document: Document, user: User);
            @context declare authenticated(user: User);"#;
        let program = super::compile_mapped(source).unwrap();
        assert_eq!(
            program.definitions[&("owner".into(), 2)].types,
            ["Document", "User"]
        );
        assert_eq!(
            program.definitions[&("authenticated".into(), 1)].types,
            ["User"]
        );
        assert!(super::compile_mapped(&source.replace("user: User", "user: Integer")).is_err());
    }

    #[test]
    fn sqlite_physical_types_are_checked_only_for_physical_mappings() {
        use super::{ParseOptions, compile_mapped, parse_program};

        for (storage, logical) in [
            ("bigint", "int"),
            ("varchar", "string"),
            ("uuid", "User"),
            ("timestamptz", "timestamptz"),
            ("timestamptz:s", "int"),
            ("timestamptz:ms", "int"),
        ] {
            let source = format!(
                r#"@database("sqlite") @table("items", id: "{storage}") declare p({logical});"#
            );
            assert!(compile_mapped(&source).is_err(), "{storage}");
            assert!(
                parse_program(&source, ParseOptions::default()).is_err(),
                "{storage}"
            );
            for host_mode in ["managed", "test"] {
                let options = ParseOptions {
                    host_mode,
                    ignore_database_directives: true,
                    ..Default::default()
                };
                assert!(
                    parse_program(&source, options).is_ok(),
                    "{host_mode}: {storage}"
                );
            }
            assert!(compile_mapped(&source.replace("sqlite", "postgres")).is_ok());
        }
        compile_mapped(
            r#"@database("sqlite")
            @table("items", name: "text", id: "integer", active: "boolean")
            declare p(string, int, boolean);"#,
        )
        .unwrap();
    }

    #[test]
    fn nested_tags_are_scoped_and_deduplicated() {
        let mut parser = super::Parser {
            tokens: super::lex("@tag(#a, #b:v) { @tag(#a) { p(1) #b:v #c; } } q(2);").unwrap(),
            ..Default::default()
        };
        parser.parse().unwrap();
        assert_eq!(
            parser.tags,
            vec![
                vec![
                    ("a".into(), "".into()),
                    ("b".into(), "v".into()),
                    ("c".into(), "".into())
                ],
                vec![]
            ]
        );
    }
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
                .any(|(name, arity)| name.starts_with('@') && *arity == 1)
        );
    }
}
