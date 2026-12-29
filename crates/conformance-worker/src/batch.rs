use crate::{wire::*, *};
use std::{fmt::Write as _, fs, process::Command};
use useverdict_build::ModeSelection;
mod generate;

/// Compile one binary for both modes. Keep Cargo's own target directory inside
/// the temporary crate even when the parent build overrides CARGO_TARGET_DIR.
pub fn run(output: &mut impl Write) -> io::Result<()> {
    let mut frames = Vec::new();
    let mut slots = Vec::new();
    for line in io::stdin().lock().split(b'\n') {
        let line = line?;
        match parse(&line) {
            Some((id, frame))
                if frame["bundle"]["capabilities"]
                    .as_array()
                    .is_some_and(|caps| caps.iter().any(|cap| cap == "core-mapped-sqlite")) =>
            {
                slots.push(Some(json!({"id":id,"ok":false,"error":{"code":"UNSUPPORTED_CAPABILITY","message":"SQLite AOT is deferred"}})));
            }
            Some((id, mut frame)) if supported(&frame["bundle"]) => {
                if frame["bundle"]["level"] == "deductive" {
                    if let Err(message) = deductive(&mut frame["bundle"]) {
                        slots.push(Some(json!({"id":id,"ok":false,"error":{"code":"EVALUATION_ERROR","message":message}})));
                        continue;
                    }
                }
                slots.push(None);
                frames.push(frame);
            }
            _ => slots.push(Some(evaluate(&line, false, "dynamic"))),
        }
    }
    let modes = if frames.is_empty() {
        [Vec::new(), Vec::new()]
    } else {
        compile(&frames)?
    };
    let result = ["specialized", "shared"].map(|mode| {
        let mut compiled = modes[usize::from(mode == "shared")].iter();
        let responses = slots
            .iter()
            .map(|slot| slot.as_ref().unwrap_or_else(|| compiled.next().unwrap()))
            .collect::<Vec<_>>();
        json!({"mode":mode,"responses":responses})
    });
    send(output, &result)
}

fn compile(frames: &[Value]) -> io::Result<[Vec<Value>; 2]> {
    let temp = tempfile::tempdir()?;
    let root = temp.path();
    let sdk = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../useverdict")
        .canonicalize()?;
    fs::write(
        root.join("Cargo.toml"),
        format!(
            r#"[workspace]
[package]
name="verdict-batch"
version="0.0.0"
edition="2024"
[dependencies]
useverdict={{path={sdk:?},default-features=false,features=["aot","macros","sqlx-postgres"]}}
serde_json="1"
serde={{version="1",features=["derive"]}}
tokio={{version="1",features=["rt"]}}
sqlx={{version="0.8.6",default-features=false,features=["postgres","runtime-tokio","json"]}}
[profile.dev]
opt-level=0
debug=false
incremental=false
[[bin]]
name="verdict-batch"
path="main.rs"
"#
        ),
    )?;
    fs::write(
        root.join("Cargo.lock"),
        include_bytes!("../../../Cargo.lock"),
    )?;
    fs::write(root.join("wire.rs"), include_str!("wire.rs"))?;
    fs::write(root.join("pg.rs"), include_str!("pg.rs"))?;
    fs::write(root.join("telemetry.rs"), include_str!("lib.rs"))?;
    fs::write(root.join("input.json"), serde_json::to_vec(frames)?)?;
    let mut source = String::from(include_str!("compiled.rs"));
    let mut calls = String::from(
        "fn main(){let frames:Vec<Json>=serde_json::from_reader(std::fs::File::open(\"input.json\").unwrap()).unwrap();let responses=[",
    );
    for (mode_index, mode) in [ModeSelection::Specialized, ModeSelection::Shared]
        .into_iter()
        .enumerate()
    {
        calls.push_str("vec![");
        for (i, frame) in frames.iter().enumerate() {
            let module = format!("bundle_{mode_index}_{i}");
            match generate::module(&frame["bundle"], mode) {
                Ok(code) => {
                    writeln!(source, "mod {module} {{ use super::*; {code} }}").unwrap();
                    write!(calls, "response(&frames[{i}],{module}::run),").unwrap();
                }
                Err(error) => write!(calls, "failure(&frames[{i}],{error:?}),").unwrap(),
            }
        }
        calls.push_str("],");
    }
    calls.push_str("];println!(\"{}\",serde_json::to_string(&responses).unwrap());}");
    source.push_str(&calls);
    fs::write(root.join("main.rs"), source)?;
    let cargo = std::env::var_os("CARGO").unwrap_or_else(|| "cargo".into());
    let build = Command::new(cargo)
        .current_dir(root)
        .env("CARGO_TARGET_DIR", root.join("target"))
        .args(["build", "--offline", "--quiet"])
        .output()?;
    if !build.status.success() {
        return Err(io::Error::other(
            String::from_utf8_lossy(&build.stderr).into_owned(),
        ));
    }
    let child = Command::new(root.join("target/debug/verdict-batch"))
        .current_dir(root)
        .output()?;
    if !child.status.success() {
        return Err(io::Error::other(
            String::from_utf8_lossy(&child.stderr).into_owned(),
        ));
    }
    let result: [Vec<Value>; 2] = serde_json::from_slice(&child.stdout)?;
    if result.iter().any(|mode| mode.len() != frames.len()) {
        return Err(io::Error::other("Unexpected number of compiled responses"));
    }
    temp.close()?;
    Ok(result)
}

/// Map deductive fact declarations to temporary PostgreSQL tables before
/// generating the same client and dispatch used for physical SQL bundles.
fn deductive(bundle: &mut Value) -> Result<(), String> {
    let mut policy = text(&bundle["renderedPolicyVd"])?.to_owned();
    let program = useverdict::language::compile(&policy)?;
    let mut tables = Vec::new();
    let mut rows = std::collections::BTreeMap::<_, Vec<Value>>::new();
    for value in array(&bundle["groundFacts"])? {
        let fact = fact(value)?;
        let key = (fact.name, fact.terms.len());
        let def = program
            .definitions
            .get(&key)
            .ok_or("Unknown fact predicate")?;
        if !def.declared
            || def
                .types
                .iter()
                .zip(&fact.terms)
                .any(|(ty, v)| ty != v.type_name())
        {
            return Err("Invalid ground fact signature".into());
        }
        let mut row = serde_json::Map::new();
        for (i, cell) in array(&value["terms"])?.iter().enumerate() {
            row.insert(format!("c{i}"), cell.clone());
        }
        rows.entry(key).or_default().push(Value::Object(row));
    }
    let context = bundle["declarations"]["predicates"]
        .as_array()
        .into_iter()
        .flatten()
        .filter(|p| p["acceptContext"] == true)
        .filter_map(|p| p["name"].as_str())
        .collect::<std::collections::BTreeSet<_>>();
    for ((name, arity), def) in &program.definitions {
        if !def.declared || def.context {
            continue;
        }
        let table = format!("facts_{}", tables.len());
        let mut columns = vec![];
        let mut mapping = vec![];
        for (i, ty) in def.types.iter().enumerate() {
            let storage = match ty.as_str() {
                "int" => "bigint",
                "boolean" => "boolean",
                _ => "text",
            };
            columns.push(json!({"name":format!("c{i}"),"sqlType":storage,"nullable":false}));
            mapping.push(format!("c{i}: {storage:?}"));
        }
        let signature = def.types.join(", ");
        writeln!(
            policy,
            "\n@table({table:?}, {}) declare {name}({signature});",
            mapping.join(", ")
        )
        .unwrap();
        if context.contains(name.as_str()) {
            writeln!(policy, "@context declare {name}({signature});").unwrap();
        }
        tables.push(json!({"tableName":table,"columns":columns,"rows":rows.remove(&(name.clone(),*arity)).unwrap_or_default()}));
    }
    bundle["renderedPolicyVd"] = Value::String(policy);
    bundle["physicalTables"] = Value::Array(tables);
    Ok(())
}
