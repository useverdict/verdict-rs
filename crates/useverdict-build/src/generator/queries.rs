use super::*;
#[derive(serde::Deserialize)]
#[serde(deny_unknown_fields)]
/// A named predicate invocation with typed inputs and projected variables.
pub struct QueryConfig {
    pub name: String,
    pub query: String,
    #[serde(default)]
    pub inputs: Vec<String>,
    #[serde(default)]
    pub mode: String,
}
fn method_name(name: &str) -> Result<String, Error> {
    ident(name)?;
    let mut out = String::new();
    for c in name.chars() {
        if c.is_ascii_uppercase() && !out.is_empty() {
            out.push('_')
        }
        out.push(c.to_ascii_lowercase());
    }
    Ok(out)
}
impl Generator {
    pub(super) fn batch_query(&mut self, i: usize, q: &Query) -> Result<(), Error> {
        let predicate = q.predicate();
        let mut args = vec![];
        let mut params = vec![];
        let mut expressions = vec![];
        let mut names = BTreeMap::new();
        let mut equalities = vec![];
        let mut outputs = vec![];
        for (i, term) in predicate.terms.iter().enumerate() {
            match term {
                useverdict::Term::Ground(v) => {
                    let ty = ident(v.type_name())?;
                    self.entities.insert(ty.into());
                    let name = format!("arg{}", params.len());
                    params.push(format!("{name}:&{}", rust_type(ty)));
                    expressions.push(value(ty, &name));
                    // Batch queries have a fixed literal class. Preserve the
                    // string demand for rule selection, but bind the value at runtime.
                    args.push(Argument::Bound(if ty == "string" {
                        v.clone()
                    } else {
                        dummy(ty)
                    }));
                }
                useverdict::Term::Variable { name, qualifier } => {
                    let ty = qualifier.as_deref().unwrap_or_default();
                    if !ty.is_empty() {
                        self.entities.insert(ident(ty)?.into());
                    }
                    args.push(Argument::Free(ty.into()));
                    expressions.push(String::new());
                    if let Some(first) = names.get(name) {
                        equalities.push((*first, i));
                    } else {
                        names.insert(name.clone(), i);
                        outputs.push(name);
                    }
                }
            }
        }
        let check = outputs.is_empty();
        let mut request = self.inputs.request(
            &predicate.name,
            args,
            if check { Mode::Check } else { Mode::Bindings },
        );
        request.equalities = equalities;
        let statement = self.statement(&request, &expressions)?;
        let projection = q
            .projection()
            .iter()
            .map(|name| {
                outputs
                    .iter()
                    .position(|n| *n == name)
                    .ok_or_else(|| Error::Generation(format!("Unknown projection {name}")))
            })
            .collect::<Result<Vec<_>, _>>()?;
        let params = params.join(",");
        let (result, body) = if check {
            ("bool", format!("useverdict::aot::check({statement})"))
        } else {
            (
                "Vec<Vec<useverdict::GroundTerm>>",
                format!("useverdict::aot::bindings({statement},&{projection:?})"),
            )
        };
        writeln!(
            self.real,
            "pub fn query_{i}(&self,{params})->useverdict::aot::Request<{result}>{{{body}}}"
        )
        .unwrap();
        Ok(())
    }
    pub(super) fn query(&mut self, q: &QueryConfig) -> Result<(), Error> {
        let name = method_name(&q.name)?;
        if !self.names.insert(name.clone())
            || matches!(name.as_str(), "bind" | "sql" | "verify_tables")
        {
            return Err(Error::Generation(format!("Duplicate method {name}")));
        }
        let (predicate, body) = q
            .query
            .trim()
            .strip_suffix(')')
            .and_then(|s| s.split_once('('))
            .ok_or_else(|| Error::Config(format!("Invalid query {}", q.query)))?;
        let terms = body.split(',').map(str::trim).collect::<Vec<_>>();
        let signature = self
            .client
            .program()
            .definitions
            .get(&(predicate.trim().into(), terms.len()))
            .ok_or_else(|| Error::Config(format!("Unknown predicate {predicate}")))?
            .types
            .clone();
        let mut args = vec![];
        let mut expressions = vec![];
        let mut types = BTreeMap::new();
        let mut seen = BTreeMap::new();
        let mut equalities = vec![];
        let mut outputs = vec![];
        for (i, term) in terms.iter().enumerate() {
            if let Some(global) = term.strip_prefix('$') {
                let ty = self
                    .client
                    .program()
                    .globals
                    .get(global)
                    .ok_or_else(|| Error::Config(format!("Unknown global {global}")))?;
                if !signature[i].is_empty() && signature[i] != *ty {
                    return Err(Error::Config(format!(
                        "Expected {} for {term}",
                        signature[i]
                    )));
                }
                args.push(Argument::Bound(dummy(ty)));
                expressions.push(value(ty, &format!("(&bindings.globals.{global})")));
                continue;
            }
            let (variable, ty) = term
                .split_once(':')
                .map(|(v, t)| (v.trim(), t.trim()))
                .unwrap_or((term, &signature[i]));
            ident(variable)?;
            if variable == "bindings" {
                return Err(Error::Config("Reserved query variable bindings".into()));
            }
            ident(ty)?;
            if !signature[i].is_empty() && signature[i] != "primitive" && signature[i] != ty {
                return Err(Error::Config(format!(
                    "Expected {} for {variable}",
                    signature[i]
                )));
            }
            if !matches!(ty, "string" | "int" | "boolean") && !ty.starts_with(char::is_uppercase) {
                return Err(Error::Config(format!(
                    "Expected a concrete type for {variable}"
                )));
            }
            if let Some(old) = types.insert(variable, ty) {
                if old != ty {
                    return Err(Error::Config(format!("Inconsistent type for {variable}")));
                }
            }
            self.entities.insert(ty.into());
            if q.inputs.iter().any(|n| n == variable) {
                args.push(Argument::Bound(dummy(ty)));
                expressions.push(value(ty, variable));
            } else {
                args.push(Argument::Free(ty.into()));
                expressions.push(String::new());
                if let Some(first) = seen.get(variable) {
                    equalities.push((*first, i))
                } else {
                    seen.insert(variable, i);
                    outputs.push((variable, ty))
                }
            }
        }
        let mut inputs = BTreeSet::new();
        let params = q
            .inputs
            .iter()
            .map(|v| {
                let ty = types
                    .get(v.as_str())
                    .filter(|_| inputs.insert(v))
                    .ok_or_else(|| Error::Config(format!("Invalid query input {v}")))?;
                Ok(format!("{v}:&{}", rust_type(ty)))
            })
            .collect::<Result<Vec<_>, Error>>()?
            .join(",");
        let check = match q.mode.as_str() {
            "check" => true,
            "query" | "" => false,
            _ => return Err(Error::Config(format!("Invalid query mode {}", q.mode))),
        };
        if !check && outputs.is_empty() {
            return Err(Error::Config(format!("Query {name} needs an output")));
        }
        let mut request = self.inputs.request(
            predicate.trim(),
            args,
            if check { Mode::Check } else { Mode::Bindings },
        );
        request.equalities = equalities;
        let statement = self.statement(&request, &expressions)?;
        let (result, body) = if check {
            (
                "bool".to_owned(),
                format!("useverdict::aot::check({statement})"),
            )
        } else {
            let mut fields = String::new();
            let mut decode = vec![];
            for (i, (variable, ty)) in outputs.iter().enumerate() {
                write!(fields, "pub {variable}:{},", rust_type(ty)).unwrap();
                let value = format!(
                    "values.get({i}).ok_or_else(||Error::Decode(\"Missing binding\".into()))?.value()"
                );
                let expr = match *ty {
                    "int" => format!("useverdict::aot::integer({value})?"),
                    "boolean" => format!("useverdict::aot::boolean({value})?"),
                    "string" => format!("useverdict::aot::text({value})?"),
                    _ => format!("{ty}(useverdict::aot::text({value})?)"),
                };
                decode.push(expr);
            }
            let (ty, row) = if outputs.len() == 1 {
                (rust_type(outputs[0].1).into(), decode.remove(0))
            } else {
                let row = format!("{}Row", q.name);
                if self.entities.contains(&row) {
                    return Err(Error::Generation(format!("Duplicate type {row}")));
                }
                writeln!(
                    self.declarations,
                    "#[derive(Clone,Debug,Eq,PartialEq)] pub struct {row}{{{fields}}}"
                )
                .unwrap();
                let fields = outputs
                    .iter()
                    .zip(decode)
                    .map(|((name, _), expr)| format!("{name}:{expr}"))
                    .collect::<Vec<_>>()
                    .join(",");
                (row.clone(), format!("{row}{{{fields}}}"))
            };
            (
                format!("Vec<{ty}>"),
                format!(
                    "useverdict::postgres::Pending::new({statement},|stmt,rows|rows.iter().map(|raw|{{let values=stmt.decode(raw).map_err(Error::Decode)?;Ok({row})}}).collect())"
                ),
            )
        };
        writeln!(
            self.real,
            "pub fn {name}(&self,{params})->useverdict::aot::Request<{result}>{{{body}}}"
        )
        .unwrap();
        let args = q.inputs.join(",");
        let signature = q
            .inputs
            .iter()
            .map(|v| format!("&{}", rust_type(types[v.as_str()])))
            .collect::<Vec<_>>()
            .join(",");
        writeln!(self.fake_fields,"on_{name}:Option<std::sync::Arc<dyn Fn({signature})->Result<{result},Error>+Send+Sync>>,").unwrap();
        writeln!(self.fake,r#"
        pub fn on_{name}(&mut self,handler:impl Fn({signature})->Result<{result},Error>+Send+Sync+'static){{self.on_{name}=Some(std::sync::Arc::new(handler));}}
        pub async fn {name}(&self,{params})->Result<{result},Error>{{
            self.on_{name}.as_ref().ok_or_else(||Error::InvalidInput("Set on_{name} to provide a fake result".into()))?({args})
        }}
        "#).unwrap();
        Ok(())
    }
}
