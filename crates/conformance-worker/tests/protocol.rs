use serde_json::{Value, json};
use std::io::{BufRead, BufReader, Write};
use std::process::{Command, Stdio};

fn worker(mode: &str) -> std::process::Child {
    Command::new(env!("CARGO_BIN_EXE_conformance-worker"))
        .arg(mode)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()
        .unwrap()
}

fn request(id: &str) -> Value {
    json!({"id":id,"bundle":{"requests":[{"id":"r","operations":[{"id":"op","kind":"authorize"}]}]}})
}

fn unsupported(id: &str) -> Value {
    json!({"id":id,"ok":false,"error":{"code":"UNSUPPORTED_CAPABILITY","message":"UNIMPLEMENTED_SLICE4"}})
}

#[test]
fn persistent_stream_recovers_and_flushes_before_eof() {
    let mut child = worker("--stdio");
    let mut input = child.stdin.take().unwrap();
    let mut lines = BufReader::new(child.stdout.take().unwrap()).lines();
    for frame in [
        "{",
        "null",
        r#"{"id":"bad","bundle":null}"#,
        r#"{"id":"bad","bundle":{"requests":[{}]}}"#,
    ] {
        writeln!(input, "{frame}").unwrap();
        let response: Value = serde_json::from_str(&lines.next().unwrap().unwrap()).unwrap();
        assert_eq!(response["error"]["code"], "INVALID_REQUEST");
        assert_eq!(
            response["id"],
            if frame.contains("bad") { "bad" } else { "" }
        );
    }
    for id in ["one", "two"] {
        writeln!(input, "{}\r", request(id)).unwrap();
        let response: Value = serde_json::from_str(&lines.next().unwrap().unwrap()).unwrap();
        assert_eq!(response, unsupported(id));
    }
    drop(input);
    assert!(child.wait().unwrap().success());
    assert!(lines.next().is_none());
}

#[test]
fn negative_preserves_ids_and_reports_rejection() {
    let mut child = worker("--negative-stdio");
    let mut input = child.stdin.take().unwrap();
    writeln!(input, r#"{{"id":"bad","policyVd":false}}"#).unwrap();
    writeln!(
        input,
        r#"{{"id":"surrogate","policyVd":"\ud800","inlineSql":false}}"#
    )
    .unwrap();
    writeln!(input, r#"{{"id":"a","policyVd":"\ud800"}}"#).unwrap();
    let mixed = r#"@database("postgres");
        @table("p",id:"text") declare p(User);
        allow(u,"read",User:"a") if p(u) or p(u) and p(u);"#;
    writeln!(
        input,
        "{}",
        serde_json::json!({"id":"mixed","policyVd":mixed})
    )
    .unwrap();
    write!(
        input,
        r#"{{"id":"b","policyVd":"x","inlineSql":"select 1"}}"#
    )
    .unwrap();
    drop(input);
    let output = child.wait_with_output().unwrap();
    assert!(output.status.success());
    let responses: Vec<Value> = BufReader::new(&output.stdout[..])
        .lines()
        .map(|line| serde_json::from_str(&line.unwrap()).unwrap())
        .collect();
    assert_eq!(responses[0]["error"]["code"], "INVALID_REQUEST");
    assert_eq!(responses[1]["id"], "surrogate");
    assert_eq!(responses[1]["error"]["code"], "INVALID_REQUEST");
    assert_eq!(responses[2]["id"], "a");
    assert_eq!(responses[3]["id"], "mixed");
    assert_eq!(responses[3]["rejected"], false);
    assert_eq!(responses[4]["id"], "b");
    assert_eq!(responses[2]["rejected"], true);
    assert_eq!(responses[4]["rejected"], true);
}

#[test]
fn batch_keeps_order_and_invalid_slots_in_both_modes() {
    let mut child = worker("--aot-batch");
    writeln!(
        child.stdin.as_mut().unwrap(),
        "{}\n{{\"id\":\"bad\"}}\n{}",
        request("b"),
        request("a")
    )
    .unwrap();
    let output = child.wait_with_output().unwrap();
    assert!(output.status.success());
    let modes: Value = serde_json::from_slice(&output.stdout).unwrap();
    assert_eq!(modes.as_array().unwrap().len(), 2);
    for (index, mode) in ["specialized", "shared"].iter().enumerate() {
        assert_eq!(modes[index]["mode"], *mode);
        let responses = modes[index]["responses"].as_array().unwrap();
        assert_eq!(responses.len(), 3);
        assert_eq!(responses[0], unsupported("b"));
        assert_eq!(responses[1]["id"], "bad");
        assert_eq!(responses[1]["error"]["code"], "INVALID_REQUEST");
        assert_eq!(responses[2], unsupported("a"));
    }
}

#[test]
fn valid_batch_requires_compilation() {
    let temp = tempfile::tempdir().unwrap();
    let mut child = Command::new(env!("CARGO_BIN_EXE_conformance-worker"))
        .arg("--aot-batch")
        .env("CARGO", "missing-batch-compiler")
        .env("TMPDIR", temp.path())
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()
        .unwrap();
    let frame = json!({"id":"batch","bundle":{"level":"physical-sql","capabilities":["core-mapped-pg"],"renderedPolicyVd":"allow(User:u, \"read\", Doc:d);","requests":[]}});
    writeln!(child.stdin.as_mut().unwrap(), "{frame}").unwrap();
    assert!(!child.wait_with_output().unwrap().status.success());
    assert!(temp.path().read_dir().unwrap().next().is_none());
}
