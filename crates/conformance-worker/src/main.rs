mod runtime;
use serde::{Deserialize, Serialize};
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

#[derive(Serialize)]
struct Batch<'a> {
    mode: &'static str,
    responses: &'a [serde_json::Value],
}

fn main() -> io::Result<()> {
    let args: Vec<_> = std::env::args().skip(1).collect();
    let (negative, batch) = match args
        .iter()
        .map(String::as_str)
        .collect::<Vec<_>>()
        .as_slice()
    {
        ["--stdio"] | ["--stdio", "--inline-sql"] => (false, false),
        ["--negative-stdio"] => (true, false),
        ["--aot-batch"] => (false, true),
        _ => return Err(usage()),
    };
    let mut output = io::stdout().lock();
    let mut responses = Vec::new();
    for line in io::stdin().lock().split(b'\n') {
        let response = evaluate(&line?, negative, batch || args.len() > 1);
        if batch {
            responses.push(response);
        } else {
            send(&mut output, &response)?;
        }
    }
    if batch {
        let modes = ["specialized", "shared"].map(|mode| Batch {
            mode,
            responses: &responses,
        });
        send(&mut output, &modes)?;
    }
    Ok(())
}

fn usage() -> io::Error {
    io::Error::new(
        io::ErrorKind::InvalidInput,
        "Expected --stdio, --aot-batch or --negative-stdio",
    )
}

fn send(output: &mut impl Write, response: &impl Serialize) -> io::Result<()> {
    serde_json::to_writer(&mut *output, response)?;
    output.write_all(b"\n")?;
    output.flush()
}

fn evaluate(line: &[u8], negative: bool, deferred: bool) -> Value {
    let result = if negative {
        validate(line)
    } else {
        run(line, deferred)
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

fn run(line: &[u8], deferred: bool) -> Option<Value> {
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
    let bundle = &value["bundle"];
    let sqlite = bundle["capabilities"]
        .as_array()
        .is_some_and(|caps| caps.iter().any(|cap| cap == "core-mapped-sqlite"));
    let id = request.id;
    if deferred || !(bundle["level"] == "deductive" || sqlite) {
        return Some(
            json!({"id":id,"ok":false,"error":{"code":"UNSUPPORTED_CAPABILITY","message":"UNIMPLEMENTED_SLICE4"}}),
        );
    }
    Some(match runtime::evaluate(bundle) {
        Ok(requests) => json!({"id":id,"ok":true,"requests":requests}),
        Err(message) => {
            json!({"id":id,"ok":false,"error":{"code":"EVALUATION_ERROR","message":message}})
        }
    })
}
