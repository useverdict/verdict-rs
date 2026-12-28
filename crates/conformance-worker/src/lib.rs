use serde::Serialize;
use serde_json::Value;

#[derive(Serialize)]
pub struct OperationOutput {
    pub id: String,
    pub result: Value,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub telemetry: Option<Telemetry>,
}

#[derive(Serialize)]
#[serde(rename_all = "camelCase")]
pub struct Telemetry {
    pub sql: Vec<String>,
    pub param_count: usize,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub explain: Option<Value>,
}

#[cfg(test)]
mod tests {
    use super::*;
    use serde_json::json;

    #[test]
    fn operation_telemetry_preserves_explain_and_omits_absent_fields() {
        let mut output = OperationOutput {
            id: "op".into(),
            result: json!({"kind":"unsupported","reason":"example"}),
            telemetry: Some(Telemetry {
                sql: vec!["select $1".into()],
                param_count: 1,
                explain: Some(json!({"plan": ["scan"]})),
            }),
        };
        let value = serde_json::to_value(&output).unwrap();
        assert_eq!(
            value["telemetry"],
            json!({"sql":["select $1"],"paramCount":1,"explain":{"plan":["scan"]}})
        );
        output.telemetry.as_mut().unwrap().explain = None;
        assert_eq!(
            serde_json::to_value(&output).unwrap()["telemetry"],
            json!({"sql":["select $1"],"paramCount":1})
        );
        output.telemetry = None;
        assert_eq!(
            serde_json::to_value(output).unwrap(),
            json!({"id":"op","result":{"kind":"unsupported","reason":"example"}})
        );
    }
}
