use aeon_compiler::{
    ast::Term,
    inductives::ConstructorRegistry,
    runtime::{Evaluator, RuntimeValue},
};
use serde::Deserialize;
use serde_json::{Value, json};

#[derive(Deserialize)]
pub struct Request {
    term: Term,
    #[serde(default)]
    registry: ConstructorRegistry,
    #[serde(default)]
    trace: bool,
}
fn wire(v: &RuntimeValue) -> Value {
    if let Some(s) = v.scalar() {
        return json!(s);
    }
    if let RuntimeValue::Array(items) = v {
        let items = items.borrow().iter().map(|x| wire(x)).collect::<Vec<_>>();
        return json!({"tag":"array","value":items});
    }
    let (tag, items) = match v {
        RuntimeValue::Tuple(items) => ("tuple", items),
        RuntimeValue::Set(items) => ("set", items),
        RuntimeValue::Callable(_) => return json!({"tag":"callable"}),
        RuntimeValue::NativeModule(provider) => {
            return json!({"tag":"native_module","provider":provider.name()});
        }
        _ => unreachable!(),
    };
    let mut items: Vec<_> = items.iter().map(|x| wire(x)).collect();
    if tag == "set" {
        items.sort_by_key(Value::to_string);
    }
    json!({"tag":tag,"value":items})
}
pub fn connected(term: &Term, reg: &ConstructorRegistry) -> Value {
    evaluate(term, reg, false)
}
fn evaluate(term: &Term, reg: &ConstructorRegistry, trace: bool) -> Value {
    let mut evaluator = Evaluator::new(reg);
    if trace {
        evaluator.enable_trace();
    }
    let result = match evaluator.evaluate(term) {
        Ok(value) => json!({"value":wire(&value)}),
        Err(error) => json!({"error":error.category()}),
    };
    let trace = evaluator.trace.as_ref().map(|entries| {
        entries
            .iter()
            .map(|entry| {
                json!([
                    entry.name,
                    [wire(&entry.argument)],
                    entry
                        .result
                        .as_ref()
                        .map(|x| wire(x))
                        .unwrap_or_else(|| json!({"tag":"unit"})),
                    entry.parent.map_or(-1, |i| i as i64)
                ])
            })
            .collect::<Vec<_>>()
    });
    json!({"stage":"runtime","result":result,"output":evaluator.output,"trace":trace})
}
pub fn run(req: Request) -> Value {
    evaluate(&req.term, &req.registry, req.trace)
}
