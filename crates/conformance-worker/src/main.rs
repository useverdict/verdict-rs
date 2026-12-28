use serde::{Deserialize, Serialize};
use serde_json::value::RawValue;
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
struct Failure {
    id: String,
    ok: bool,
    error: WorkerError,
}

#[derive(Serialize)]
struct WorkerError {
    code: &'static str,
    message: &'static str,
}

#[derive(Serialize)]
struct Batch<'a> {
    mode: &'static str,
    responses: &'a [Failure],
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
        let response = evaluate(&line?, negative);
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

fn evaluate(line: &[u8], negative: bool) -> Failure {
    let id = if negative {
        serde_json::from_slice::<NegativeRequest>(line)
            .ok()
            .and_then(|request| {
                // Negative inputs can contain escaped lone surrogates that Rust strings cannot represent.
                let is_string = |value: &RawValue| value.get().starts_with('"');
                (is_string(request.policy_vd) && request.inline_sql.is_none_or(is_string))
                    .then_some(request.id)
            })
    } else {
        serde_json::from_slice::<WorkerRequest>(line)
            .ok()
            .and_then(|request| {
                request
                    .bundle
                    .requests
                    .iter()
                    .all(|entry| {
                        !entry.id.is_empty()
                            && entry
                                .operations
                                .iter()
                                .all(|op| !op.id.is_empty() && !op.kind.is_empty())
                    })
                    .then_some(request.id)
            })
    };
    match id {
        Some(id) if !id.is_empty() => Failure {
            id,
            ok: false,
            error: WorkerError {
                code: "UNSUPPORTED_CAPABILITY",
                message: "UNIMPLEMENTED_SLICE4",
            },
        },
        _ => Failure {
            id: serde_json::from_slice::<RequestId>(line)
                .map(|request| request.id)
                .unwrap_or_default(),
            ok: false,
            error: WorkerError {
                code: "INVALID_REQUEST",
                message: "Invalid worker request",
            },
        },
    }
}
