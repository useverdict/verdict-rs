//! Expand PostgreSQL host templates without executing SQL.
use std::collections::BTreeMap;
use useverdict::{
    AuthorizationClient, Column, Fact, GroundTerm, Inputs, Value,
    plan::{Argument, Mode, Origin},
    source::{arguments, tokenize, validate_inline},
};

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Error {
    Policy(String),
    ContextRelation,
    InvalidSql { offset: usize, message: String },
    Lint { offset: usize, code: String },
}
impl std::fmt::Display for Error {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Policy(s) => f.write_str(s),
            Self::ContextRelation => f.write_str("context-relation"),
            Self::InvalidSql { offset, message } => write!(f, "{message} at byte {offset}"),
            Self::Lint { offset, code } => write!(f, "Unsafe host SQL [{code}] at byte {offset}"),
        }
    }
}
impl std::error::Error for Error {}
impl From<Error> for String {
    fn from(e: Error) -> Self {
        e.to_string()
    }
}
impl From<String> for Error {
    fn from(message: String) -> Self {
        Self::InvalidSql { offset: 0, message }
    }
}
pub fn inline_sql(program: &str, sql: &str) -> Result<String, Error> {
    let client = AuthorizationClient::postgres(program).map_err(Error::Policy)?;
    expand(&client, sql, &BTreeMap::new())
}
/// Expand calls using the program's logical types and the host's own bind slots.
pub fn expand(
    client: &AuthorizationClient,
    sql: &str,
    lint: &BTreeMap<String, String>,
) -> Result<String, Error> {
    if client
        .general()
        .program()
        .definitions
        .values()
        .any(|d| d.context)
    {
        return Err(Error::ContextRelation);
    }
    expand_without_context(client, sql, lint)
}
/// Compile a host query for a request explicitly known to have no context facts.
/// Mapped rows of context-capable relations still participate.
pub fn expand_without_context(
    client: &AuthorizationClient,
    sql: &str,
    lint: &BTreeMap<String, String>,
) -> Result<String, Error> {
    expand_with_context(client, sql, lint, &[], &mut Vec::new())
}

/// Expand a host query with request-local facts. The caller supplies the
/// existing host parameters. Append context arrays in emitted bind order.
#[doc(hidden)]
pub fn expand_with_context(
    client: &AuthorizationClient,
    sql: &str,
    lint: &BTreeMap<String, String>,
    context: &[Fact],
    params: &mut Vec<Value>,
) -> Result<String, Error> {
    let program = client.general().program();
    if program.profile.as_deref() == Some("general")
        || !program.definitions.contains_key(&("allow".into(), 3))
    {
        return Err(Error::Policy(
            "sqlgen requires the authorization profile".into(),
        ));
    }
    validate_inline(program, sql)?;
    let tokens = tokenize(sql)?;
    let mut result = String::new();
    let mut last = 0;
    let mut i = 0;
    while i + 3 < tokens.len() {
        if !tokens[i].eq_ignore_ascii_case("verdict")
            || tokens[i + 1] != "."
            || tokens[i + 3] != "("
            || i > 0 && tokens[i - 1] == "."
        {
            i += 1;
            continue;
        }
        let (args, end) = arguments(&tokens[i + 4..])?;
        let end = i + end + 5;
        let start = offset(sql, tokens[i]);
        let stop = offset(sql, tokens[end - 1]) + 1;
        let guard = tokens[i + 2].eq_ignore_ascii_case("is_authorized");
        let scope = scope(&tokens, i);
        let statement = &tokens[tokens[..i]
            .iter()
            .rposition(|t| *t == ";")
            .map_or(0, |i| i + 1)..];
        check_shadowing(program, statement).map_err(|message| Error::InvalidSql {
            offset: start,
            message,
        })?;
        let replacement =
            call(client, &args, guard, scope, sql, context, params).map_err(|message| {
                Error::InvalidSql {
                    offset: start,
                    message,
                }
            })?;
        check_lints(
            scope,
            &tokens[i..end],
            &replacement,
            &sql[last..start],
            lint,
            start,
        )?;
        result.push_str(&sql[last..start]);
        result.push_str(&replacement);
        last = stop;
        i = end;
    }
    result.push_str(&sql[last..]);
    Ok(result)
}
/// A CTE in the host can capture an unqualified program relation.
fn check_shadowing(program: &useverdict::clause::Program, tokens: &[&str]) -> Result<(), String> {
    for (i, t) in tokens.iter().enumerate() {
        if !t.eq_ignore_ascii_case("as") || i == 0 {
            continue;
        }
        let mut name = i - 1;
        if tokens[name] == ")" {
            let Some(open) = tokens[..name].iter().rposition(|t| *t == "(") else {
                continue;
            };
            if open == 0 {
                continue;
            }
            name = open - 1;
        }
        if !tokens
            .get(i + 1)
            .is_some_and(|t| matches!(*t, "(" | "materialized" | "not" | "MATERIALIZED" | "NOT"))
        {
            continue;
        }
        let name = ident(tokens[name]);
        if program
            .definitions
            .values()
            .flat_map(|d| &d.mappings)
            .any(|m| m.table == name)
        {
            return Err(format!("Host CTE shadows mapped table {name}"));
        }
    }
    Ok(())
}
/// Elision requires a direct base row at the current query level.
fn direct_binding(host: &[&str], table: &str, alias: &str) -> bool {
    let mut depth = 0;
    for (i, t) in host.iter().enumerate() {
        match *t {
            "(" => depth += 1,
            ")" => depth -= 1,
            _ => (),
        }
        if depth != 0
            || !["from", "update", "join"]
                .iter()
                .any(|k| t.eq_ignore_ascii_case(k))
        {
            continue;
        }
        let mut tail = &host[i + 1..];
        let mut parts = table.split('.');
        let Some(first) = parts.next() else { continue };
        if tail.first().is_none_or(|t| ident(t) != first) {
            continue;
        }
        tail = &tail[1..];
        if let Some(second) = parts.next() {
            if tail.first() != Some(&".") || tail.get(1).is_none_or(|t| ident(t) != second) {
                continue;
            }
            tail = &tail[2..];
        } else if tail.first() == Some(&".") {
            continue;
        }
        if tail.first().is_some_and(|t| t.eq_ignore_ascii_case("as")) {
            tail = &tail[1..];
        }
        if tail.first().is_some_and(|t| ident(t) == alias) && tail.get(1) != Some(&"(") {
            return true;
        }
    }
    false
}
fn offset(sql: &str, token: &str) -> usize {
    token.as_ptr() as usize - sql.as_ptr() as usize
}
fn scope<'a>(tokens: &'a [&'a str], at: usize) -> &'a [&'a str] {
    let mut depth = 0;
    let mut start = 0;
    for i in (0..at).rev() {
        match tokens[i] {
            ")" => depth += 1,
            "(" if depth > 0 => depth -= 1,
            ";" if depth == 0 => {
                start = i + 1;
                break;
            }
            s if depth == 0
                && ["select", "update", "delete", "insert"]
                    .iter()
                    .any(|k| s.eq_ignore_ascii_case(k)) =>
            {
                start = i;
                break;
            }
            _ => (),
        }
    }
    let mut end = at;
    let mut depth = 0;
    while end < tokens.len() {
        match tokens[end] {
            "(" => depth += 1,
            ")" if depth == 0 => break,
            ")" => depth -= 1,
            ";" if depth == 0 => break,
            _ => (),
        }
        end += 1;
    }
    &tokens[start..end]
}
fn ident(s: &str) -> String {
    if s.starts_with('"') {
        s[1..s.len() - 1].replace("\"\"", "\"")
    } else {
        s.to_ascii_lowercase()
    }
}
fn expression(tokens: &[&str]) -> String {
    tokens
        .iter()
        .map(|t| {
            if t.starts_with('"') || t.starts_with('$') || *t == "." || *t == "::" {
                t.to_string()
            } else {
                ident(t)
            }
        })
        .collect()
}
fn call(
    client: &AuthorizationClient,
    args: &[&[&str]],
    guard: bool,
    host: &[&str],
    source: &str,
    context: &[Fact],
    params: &mut Vec<Value>,
) -> Result<String, String> {
    let program = client.general().program();
    let action = args[1][0][1..args[1][0].len() - 1].replace("''", "'");
    let mut inputs = Inputs {
        context: context.to_vec(),
        ..Inputs::default()
    };
    let mut binds = BTreeMap::from([(1, args[1][0].to_string())]);
    let mut globals = BTreeMap::new();
    let mut bypass = None;
    let mut correlated = false;
    for arg in &args[3..] {
        let name = arg[0].trim_start_matches('$');
        let mut value = &arg[2..];
        match name {
            "bypass_when" => {
                let start = offset(source, value[0]);
                let last = value[value.len() - 1];
                bypass = Some(&source[start..offset(source, last) + last.len()]);
                continue;
            }
            "correlated" => {
                correlated = value == ["true"];
                continue;
            }
            _ => (),
        }
        let ty = &program.globals[name];
        if value.get(1) == Some(&"(") {
            value = &value[2..value.len() - 1];
        }
        globals.insert(name.to_string(), expression(value));
        inputs.globals.insert(name.into(), dummy(ty));
    }
    let mut arguments = vec![];
    let mut outer = BTreeMap::new();
    for (index, arg) in [(0, args[0]), (2, args[2])] {
        if index == 2 {
            arguments.push(Argument::Bound(GroundTerm::Constant(Value::String(
                action.clone(),
            ))));
        }
        let ty = arg[0];
        if arg.len() == 1 {
            arguments.push(Argument::Free(ty.into()));
            continue;
        }
        let value = &arg[2..arg.len() - 1];
        if let [alias, ".", name] = value {
            if guard && (correlated || index == 2) {
                outer.insert(index, (ident(alias), ident(name)));
                arguments.push(Argument::Outer(ty.into()));
                continue;
            }
        }
        binds.insert(index, expression(value));
        arguments.push(Argument::Bound(dummy(ty)));
    }
    // An uncorrelated host column is a membership test over authorized IDs.
    // Keep explicit correlations on the point-decision path.
    let membership = guard && !correlated && outer.contains_key(&2);
    if membership {
        arguments[2] = Argument::Free(args[2][0].into());
    }
    let mut request = inputs.request(
        "authorize",
        arguments,
        if guard && !membership {
            Mode::Check
        } else {
            Mode::Bindings
        },
    );
    request.outer = outer;
    request.correlated = correlated;
    let mut plan = useverdict::plan::build(
        program,
        &request,
        useverdict::plan::DialectProfile::POSTGRES,
    )?;
    if guard && !membership {
        if let Some((alias, name)) = request.outer.get(&2) {
            for mapping in program.definitions.values().flat_map(|d| &d.mappings) {
                if mapping.primary_key.len() == 1
                    && mapping.primary_key[0] == *name
                    && direct_binding(host, &mapping.table, alias)
                {
                    client.general().elide_root(
                        &mut plan,
                        &mapping.table,
                        Column {
                            alias,
                            name,
                            ty: args[2][0],
                        },
                    )?;
                    break;
                }
            }
        }
    }
    let raw = useverdict::postgres::emit(&plan);
    let mut contextual = BTreeMap::new();
    for (index, origin) in plan.origins.iter().enumerate() {
        if matches!(
            origin,
            Origin::Context(..) | Origin::ContextColumn(..) | Origin::ContextArray(..)
        ) {
            params.push(origin.resolve(&request).ok_or("Missing inline context")?);
            contextual.insert(index, format!("${}", params.len()));
        }
    }
    let mut sql = String::new();
    let mut last = 0;
    for token in tokenize(&raw)? {
        let Some(n) = token
            .strip_prefix('$')
            .and_then(|s| s.parse::<usize>().ok())
        else {
            continue;
        };
        let value = match &plan.origins[n - 1] {
            Origin::Argument(i) => binds.get(i),
            Origin::Global(name) => globals.get(name),
            _ => contextual.get(&(n - 1)),
        }
        .ok_or("Missing inline argument")?;
        let pos = offset(&raw, token);
        sql.push_str(&raw[last..pos]);
        sql.push_str(&format!("({value})"));
        last = pos + token.len();
    }
    sql.push_str(&raw[last..]);
    if !guard {
        return Ok(sql);
    }
    if membership {
        let column = expression(&args[2][2..args[2].len() - 1]);
        let cast = if client.general().uses_uuid(args[2][0]) && !plan.params.is_empty() {
            "::uuid"
        } else if matches!(args[2][0], "int" | "boolean") {
            ""
        } else {
            r#" COLLATE "C""#
        };
        sql = format!("{column}{cast} IN ({sql})");
    }
    if let Some(bypass) = bypass {
        Ok(format!("(({bypass}) OR ({sql}))"))
    } else {
        Ok(format!("({sql})"))
    }
}
fn dummy(ty: &str) -> GroundTerm {
    match ty {
        "int" => GroundTerm::Constant(Value::Int64(0)),
        "boolean" => GroundTerm::Constant(Value::Boolean(false)),
        "string" => GroundTerm::Constant(Value::String(String::new())),
        _ => GroundTerm::Identity {
            type_name: ty.into(),
            id: String::new(),
        },
    }
}
/// Inspect the host clause and the expanded scans, keeping nested statements
/// and quoted text outside the authorization expression's scope.
fn check_lints(
    host: &[&str],
    call: &[&str],
    sql: &str,
    prefix: &str,
    lint: &BTreeMap<String, String>,
    offset: usize,
) -> Result<(), Error> {
    let at = host
        .iter()
        .position(|t| t.as_ptr() == call[0].as_ptr())
        .ok_or_else(|| Error::InvalidSql {
            offset,
            message: "Missing call scope".into(),
        })?;
    let before = &host[..at];
    let uses = |s: &str| host.iter().any(|t| t.eq_ignore_ascii_case(s));
    let mut clauses = vec![""];
    let mut outer = false;
    let mut conflict = false;
    let mut ors = vec![false];
    let mut unsafe_or = false;
    let mut guard_depth = 0;
    for (i, t) in host.iter().enumerate() {
        if i == at {
            guard_depth = clauses.len() - 1;
            unsafe_or = ors.iter().any(|v| *v);
            break;
        }
        match *t {
            "(" => {
                clauses.push(*clauses.last().unwrap());
                ors.push(false);
            }
            ")" if clauses.len() > 1 => {
                clauses.pop();
                ors.pop();
            }
            _ => {}
        }
        match t.to_ascii_lowercase().as_str() {
            "where" | "on" | "select" | "having" | "returning" => {
                *clauses.last_mut().unwrap() = t;
                *ors.last_mut().unwrap() = false;
            }
            "or" => *ors.last_mut().unwrap() = true,
            "left" | "right" | "full" if clauses.len() == 1 => outer = true,
            "conflict" if clauses.len() == 1 => conflict = true,
            _ => (),
        }
    }
    let clause = clauses.last().unwrap();
    let filter = clause.eq_ignore_ascii_case("where") || clause.eq_ignore_ascii_case("on");
    let mut codes = vec![];
    if filter {
        let mut depth = guard_depth;
        for t in &host[at + call.len()..] {
            match *t {
                "(" => depth += 1,
                ")" if depth == 0 => break,
                ")" => depth -= 1,
                _ => (),
            }
            if depth <= guard_depth
                && [
                    "order",
                    "group",
                    "where",
                    "on",
                    "join",
                    "returning",
                    "union",
                    "limit",
                ]
                .iter()
                .any(|k| t.eq_ignore_ascii_case(k))
            {
                break;
            }
            if depth <= guard_depth && t.eq_ignore_ascii_case("or") {
                unsafe_or = true;
                break;
            }
        }
        if unsafe_or {
            codes.push("unparenthesized-or-guard");
        }
        if before.last().is_some_and(|s| s.eq_ignore_ascii_case("not")) {
            codes.push("negated-authorization-filter")
        }
        if outer && clause.eq_ignore_ascii_case("on") {
            codes.push("outer-join-on-primary-entity")
        }
        if conflict {
            codes.push("partial-upsert-guard")
        }
    } else if !uses("where") {
        codes.push("unguarded-projection-only")
    }
    let (args, _) = arguments(&call[4..])?;
    let qualifier = |i: usize| {
        if args[i].get(3) == Some(&".") {
            Some(ident(args[i][2]))
        } else {
            None
        }
    };
    if qualifier(0).is_some() && qualifier(0) == qualifier(2) {
        codes.push("self-authorizing-actor-column")
    }
    if outer && !call.contains(&"correlated") {
        codes.push("outer-join-missing-correlated")
    }
    if uses("in") && sql.contains("WITH RECURSIVE") {
        codes.push("recursive-in-subquery")
    }
    if uses("update") || uses("delete") || uses("for") {
        let scans = tokenize(sql)?;
        if host.windows(2).any(|w| {
            ["from", "update", "join"]
                .iter()
                .any(|k| w[0].eq_ignore_ascii_case(k))
                && scans
                    .windows(2)
                    .any(|s| s[0] == "FROM" && ident(s[1]) == ident(w[1]))
        }) {
            codes.push("self-table-in-locking-query")
        }
    }
    for code in codes {
        let default = match code {
            "recursive-in-subquery" => "off",
            "self-table-in-locking-query"
            | "outer-join-missing-correlated"
            | "negated-authorization-filter"
            | "unguarded-projection-only" => "warn",
            _ => "error",
        };
        let severity = lint.get(code).map(String::as_str).unwrap_or(default);
        if prefix
            .lines()
            .any(|line| line.trim() == format!("-- verdict-sql: allow({code})"))
        {
            continue;
        }
        match severity {
            "error" => {
                return Err(Error::Lint {
                    offset,
                    code: code.into(),
                });
            }
            "warn" => eprintln!("warning: host SQL [{code}]"),
            "off" => (),
            _ => {
                return Err(Error::InvalidSql {
                    offset,
                    message: "Invalid lint severity".into(),
                });
            }
        }
    }
    Ok(())
}
