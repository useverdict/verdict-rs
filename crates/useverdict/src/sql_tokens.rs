/// The scanner keeps strings and comments opaque so their parentheses
/// and commas cannot alter the enclosing call.
pub fn tokenize(mut sql: &str) -> Result<Vec<&str>, String> {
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
            let mut depth = 1;
            sql = tail;
            while depth > 0 {
                let i = sql.find(['/', '*']).ok_or("unterminated SQL comment")?;
                sql = &sql[i..];
                if sql.starts_with("/*") {
                    depth += 1;
                    sql = &sql[2..];
                } else if sql.starts_with("*/") {
                    depth -= 1;
                    sql = &sql[2..];
                } else {
                    sql = &sql[1..];
                }
            }
            continue;
        }
        let first = sql.chars().next().ok_or("missing SQL token")?;
        let dollar = sql
            .strip_prefix('$')
            .and_then(|tail| tail.find('$'))
            .filter(|i| {
                let tag = &sql[1..1 + *i];
                !tag.starts_with(|c: char| c.is_ascii_digit())
                    && tag.chars().all(|c| c.is_alphanumeric() || c == '_')
            });
        let escaped = sql.starts_with("E'") || sql.starts_with("e'");
        let size = if let Some(i) = dollar {
            let delimiter = &sql[..i + 2];
            let tail = &sql[i + 2..];
            i + 2 + tail.find(delimiter).ok_or("unterminated dollar quote")? + delimiter.len()
        } else if escaped {
            let mut rest = &sql[2..];
            loop {
                let i = rest.find(['\'', '\\']).ok_or("unterminated SQL literal")?;
                rest = &rest[i..];
                if rest.starts_with('\\') {
                    rest = &rest[1..];
                    rest = rest
                        .get(rest.chars().next().ok_or("unterminated escape")?.len_utf8()..)
                        .ok_or("unterminated escape")?;
                } else if rest.starts_with("''") {
                    rest = &rest[2..];
                } else {
                    break sql.len() - rest.len() + 1;
                }
            }
        } else if matches!(first, '\'' | '"') {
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
