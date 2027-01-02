mod batch;
mod frontend;
mod runtime;
mod wire;
use serde::Deserialize;
use serde_json::{Value, json, value::RawValue};
use std::io::{self, BufRead, Write};

#[derive(Deserialize)]
struct RequestId {
    id: String,
}

#[derive(Deserialize)]
struct WorkerRequest {
    id: String,
    bundle: Bundle,
}

#[derive(Deserialize)]
struct Bundle {
    requests: Vec<BundleRequest>,
}

#[derive(Deserialize)]
struct BundleRequest {
    id: String,
    operations: Vec<Operation>,
}

#[derive(Deserialize)]
struct Operation {
    id: String,
    kind: String,
}

#[derive(Deserialize)]
#[serde(rename_all = "camelCase")]
struct NegativeRequest<'a> {
    id: String,
    #[serde(borrow)]
    policy_vd: &'a RawValue,
    #[serde(borrow)]
    inline_sql: Option<&'a RawValue>,
}

fn main() -> io::Result<()> {
    let args: Vec<_> = std::env::args().skip(1).collect();
    let mode = match args
        .iter()
        .map(String::as_str)
        .collect::<Vec<_>>()
        .as_slice()
    {
        ["--stdio"] => "dynamic",
        ["--stdio", "--inline-sql"] => "inline",
        ["--negative-stdio"] => "negative",
        ["--aot-batch"] => "batch",
        ["--frontend-stdio"] => "frontend",
        _ => return Err(usage()),
    };
    let mut output = io::stdout().lock();
    if mode == "batch" {
        return batch::run(&mut output);
    }
    for line in io::stdin().lock().split(b'\n') {
        let response = evaluate(&line?, mode);
        send(&mut output, &response)?;
    }
    Ok(())
}

fn usage() -> io::Error {
    io::Error::new(
        io::ErrorKind::InvalidInput,
        "Expected --stdio, --aot-batch, --frontend-stdio or --negative-stdio",
    )
}

fn send(output: &mut impl Write, response: &impl serde::Serialize) -> io::Result<()> {
    serde_json::to_writer(&mut *output, response)?;
    output.write_all(b"\n")?;
    output.flush()
}

fn evaluate(line: &[u8], mode: &str) -> Value {
    let result = match mode {
        "frontend" => frontend::evaluate(line),
        "negative" => validate(line),
        _ => run(line, mode),
    };
    result.unwrap_or_else(|| {
        let id=serde_json::from_slice::<RequestId>(line).map(|request| request.id).unwrap_or_default();
        json!({"id":id,"ok":false,"error":{"code":"INVALID_REQUEST","message":"Invalid worker request"}})
    })
}

fn validate(line: &[u8]) -> Option<Value> {
    let request = serde_json::from_slice::<NegativeRequest>(line).ok()?;
    let is_string = |value: &RawValue| value.get().starts_with('"');
    if request.id.is_empty()
        || !is_string(request.policy_vd)
        || !request.inline_sql.is_none_or(is_string)
    {
        return None;
    }
    // A lone surrogate survives RawValue parsing but cannot become a Rust string.
    let accepted = serde_json::from_str::<String>(request.policy_vd.get())
        .ok()
        .and_then(|src| useverdict::language::compile_mapped(&src).ok())
        .is_some_and(|program| {
            request.inline_sql.is_none_or(|sql| {
                serde_json::from_str::<String>(sql.get())
                    .is_ok_and(|sql| useverdict::source::validate_inline(&program, &sql).is_ok())
            })
        });
    Some(json!({"id":request.id,"ok":true,"rejected":!accepted}))
}

fn parse(line: &[u8]) -> Option<(String, Value)> {
    let request = serde_json::from_slice::<WorkerRequest>(line).ok()?;
    if request.id.is_empty()
        || request.bundle.requests.iter().any(|entry| {
            entry.id.is_empty()
                || entry
                    .operations
                    .iter()
                    .any(|op| op.id.is_empty() || op.kind.is_empty())
        })
    {
        return None;
    }
    let value = serde_json::from_slice::<Value>(line).ok()?;
    Some((request.id, value))
}
fn supported(bundle: &Value) -> bool {
    bundle["level"] == "deductive"
        || bundle["capabilities"].as_array().is_some_and(|caps| {
            caps.iter()
                .any(|v| v == "core-mapped-sqlite" || v == "core-mapped-pg")
        })
}
fn unsupported(id: String) -> Value {
    json!({"id":id,"ok":false,"error":{"code":"UNSUPPORTED_CAPABILITY","message":"UNIMPLEMENTED_SLICE4"}})
}
fn run(line: &[u8], mode: &str) -> Option<Value> {
    let (id, value) = parse(line)?;
    let bundle = &value["bundle"];
    if !supported(bundle) {
        return Some(unsupported(id));
    }
    if mode == "inline"
        && useverdict::language::compile(bundle["renderedPolicyVd"].as_str()?)
            .ok()
            .is_some_and(|p| {
                p.profile.as_deref() == Some("general")
                    || !p.definitions.contains_key(&("allow".into(), 3))
            })
    {
        return Some(
            json!({"id":id,"ok":false,"error":{"code":"UNSUPPORTED_CAPABILITY","message":"sqlgen requires the authorization profile"}}),
        );
    }
    Some(match runtime::evaluate(bundle, mode) {
        Ok(requests) => json!({"id":id,"ok":true,"requests":requests}),
        Err(message) => {
            json!({"id":id,"ok":false,"error":{"code":"EVALUATION_ERROR","message":message}})
        }
    })
}
