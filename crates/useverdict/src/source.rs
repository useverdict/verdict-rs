//! Validation of Verdict calls embedded in host SQL.
use crate::clause::Program;
use std::collections::BTreeSet;

/// Validate call structure, declared types, and named arguments without
/// executing the host query or interpreting its surrounding SQL.
pub fn validate_inline(program: &Program, sql: &str) -> Result<(), String> {
    let tokens = tokenize(sql)?;
    let mut cursor = 0;
    while cursor + 3 < tokens.len() {
        if !tokens[cursor].eq_ignore_ascii_case("verdict")
            || tokens[cursor + 1] != "."
            || tokens[cursor + 3] != "("
            || (cursor > 0 && tokens[cursor - 1] == ".")
        {
            cursor += 1;
            continue;
        }
        let operation = tokens[cursor + 2];
        let (args, end) = arguments(&tokens[cursor + 4..])?;
        validate_call(program, operation, &args)?;
        cursor += end + 5;
    }
    Ok(())
}

fn validate_call(program: &Program, operation: &str, args: &[&[&str]]) -> Result<(), String> {
    let ids = if operation.eq_ignore_ascii_case("authorized_ids") {
        true
    } else if operation.eq_ignore_ascii_case("is_authorized") {
        false
    } else {
        return Err(format!("unknown Verdict SQL function {operation}"));
    };
    let [actor, action, resource, named @ ..] = args else {
        return Err("expected actor, action and resource".into());
    };
    if !matches!(action, [literal] if literal.starts_with('\'')) {
        return Err("expected a quoted action".into());
    }
    let a = entity(program, actor)?;
    let r = entity(program, resource)?;
    if (ids && a == r) || (!ids && (!a || !r)) {
        return Err("invalid number of unbound arguments".into());
    }
    let mut names = BTreeSet::new();
    for arg in named {
        let [name, "=>", value @ ..] = *arg else {
            return Err("expected named SQL argument".into());
        };
        if value.is_empty() || !names.insert(name.trim_start_matches('$')) {
            return Err("empty or repeated SQL argument".into());
        }
        match *name {
            "bypass_when" if !ids => {}
            "correlated" if !ids && matches!(value, ["true" | "false"]) => {}
            _ => {
                let ty = program
                    .globals
                    .get(name.trim_start_matches('$'))
                    .ok_or_else(|| format!("unknown SQL argument {name}"))?;
                if value.get(1) == Some(&"(") {
                    if value[0] != ty.as_str() || !entity(program, value)? {
                        return Err("mismatched global type".into());
                    }
                } else {
                    expression(value, ty)?
                }
            }
        }
    }
    Ok(())
}

fn entity(program: &Program, tokens: &[&str]) -> Result<bool, String> {
    let ty = tokens.first().ok_or("expected entity")?;
    let known = ty.starts_with(char::is_uppercase)
        && program.definitions.values().any(|def| {
            def.types.iter().any(|t| t == ty)
                || def.mappings.iter().any(|m| m.types.iter().any(|t| t == ty))
                || def
                    .clauses
                    .iter()
                    .any(|c| c.head.types.iter().any(|t| t == ty))
        });
    if !known {
        return Err(format!("unknown entity {ty}"));
    }
    if tokens.len() == 1 {
        return Ok(false);
    }
    let [_, "(", value @ .., ")"] = tokens else {
        return Err("invalid entity expression".into());
    };
    expression(value, ty)?;
    Ok(true)
}

fn expression(tokens: &[&str], ty: &str) -> Result<(), String> {
    let value = if let [value @ .., "::", cast] = tokens {
        let compatible = match ty {
            "int" => matches!(*cast, "integer" | "bigint" | "int"),
            "boolean" => matches!(*cast, "boolean" | "bool"),
            "string" => matches!(*cast, "text" | "varchar"),
            _ => matches!(*cast, "text" | "varchar" | "uuid"),
        };
        if !compatible {
            return Err("invalid SQL cast".into());
        }
        value
    } else {
        tokens
    };
    if let [parameter] = value {
        if let Some(n) = parameter.strip_prefix('$') {
            if n.parse::<usize>().is_ok_and(|v| v > 0) {
                return Ok(());
            }
            return Err("invalid SQL parameter".into());
        }
    }
    if matches!(value.len(), 1 | 3 | 5)
        && value.iter().enumerate().all(|(i, t)| {
            if i % 2 == 1 {
                *t == "."
            } else {
                t.starts_with('"') || t.starts_with(|c: char| c.is_alphabetic() || c == '_')
            }
        })
    {
        return Ok(());
    }
    Err("expected a SQL placeholder or column".into())
}

/// The scanner keeps strings and comments opaque so their parentheses
/// and commas cannot alter the enclosing call.
fn tokenize(mut sql: &str) -> Result<Vec<&str>, String> {
    let mut tokens = Vec::new();
    while !sql.is_empty() {
        sql = sql.trim_start();
        if sql.is_empty() {
            break;
        }
        if sql.starts_with("--") {
            sql = sql.split_once('\n').map_or("", |(_, rest)| rest);
            continue;
        }
        if let Some(tail) = sql.strip_prefix("/*") {
            sql = tail.split_once("*/").ok_or("unterminated SQL comment")?.1;
            continue;
        }
        let first = sql.chars().next().ok_or("missing SQL token")?;
        let size = if matches!(first, '\'' | '"') {
            let mut rest = &sql[1..];
            loop {
                let (_, tail) = rest.split_once(first).ok_or("unterminated SQL literal")?;
                if let Some(next) = tail.strip_prefix(first) {
                    rest = next
                } else {
                    break sql.len() - tail.len();
                }
            }
        } else if sql.starts_with("::") || sql.starts_with("=>") {
            2
        } else if first.is_alphanumeric() || matches!(first, '_' | '$') {
            sql.find(|c: char| !c.is_alphanumeric() && c != '_' && c != '$')
                .unwrap_or(sql.len())
        } else {
            first.len_utf8()
        };
        tokens.push(&sql[..size]);
        sql = &sql[size..];
    }
    Ok(tokens)
}

fn arguments<'a, 'b>(tokens: &'a [&'b str]) -> Result<(Vec<&'a [&'b str]>, usize), String> {
    let mut args = Vec::new();
    let mut start = 0;
    let mut stack = Vec::new();
    for (i, t) in tokens.iter().enumerate() {
        match *t {
            "(" => stack.push(")"),
            "[" => stack.push("]"),
            ")" if stack.is_empty() => {
                args.push(&tokens[start..i]);
                return Ok((args, i));
            }
            ")" | "]" => {
                if stack.pop() != Some(*t) {
                    return Err("unmatched SQL delimiter".into());
                }
            }
            "," if stack.is_empty() => {
                args.push(&tokens[start..i]);
                start = i + 1;
            }
            _ => {}
        }
    }
    Err("missing closing parenthesis".into())
}
