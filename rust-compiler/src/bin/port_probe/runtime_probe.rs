use aeon_compiler::{
    ast::{Term, Type, TypeNode, default_location},
    bindings::BinderData,
    core_typing::TypingContext,
    inductives::ConstructorRegistry,
    name::Name,
    runtime::{Evaluator, RuntimeError, RuntimeValue},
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
    #[serde(default)]
    contracts: Option<Vec<Name>>,
}
pub(super) fn wire(v: &RuntimeValue) -> Value {
    if let Some(s) = v.scalar() {
        return json!(s);
    }
    if let Some(items) = v.array_cells() {
        let items = items.borrow().iter().map(|x| wire(x)).collect::<Vec<_>>();
        let tag = if matches!(v, RuntimeValue::ManagedArray(_)) {
            "managed_array"
        } else {
            "array"
        };
        return json!({"tag":tag,"value":items});
    }
    if let RuntimeValue::NDArray(a) = v {
        return match a.snapshot_values() {
            Some((shape, values)) => {
                let mut out = json!({"tag":"ndarray","shape":shape,"value":values.iter().map(|x| wire(x)).collect::<Vec<_>>()});
                if a.is_managed() {
                    out["managed"] = json!(true);
                }
                out
            }
            None => json!({"tag":"ndarray_consumed"}),
        };
    }
    if let RuntimeValue::ReadOnlyBuffer(b) = v {
        return match b.values() {
            Ok(values) => {
                json!({"tag":"readonly_buffer","value":values.iter().map(|x| wire(x)).collect::<Vec<_>>()})
            }
            Err(_) => json!({"tag":"readonly_unavailable"}),
        };
    }
    if let RuntimeValue::BorrowedBuffer(b) = v {
        return match b.values() {
            Ok(values) => {
                json!({"tag":"borrowed_buffer","value":values.iter().map(|x| wire(x)).collect::<Vec<_>>()})
            }
            Err(_) => json!({"tag":"borrowed_expired"}),
        };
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
    evaluate(term, reg, false, None)
}
fn evaluate(
    term: &Term,
    reg: &ConstructorRegistry,
    trace: bool,
    contracts: Option<&[Name]>,
) -> Value {
    let mut evaluator = Evaluator::new(reg);
    if trace {
        evaluator.enable_trace();
    }
    if let Some(names) = contracts {
        let mut ctx = TypingContext::new(vec![]);
        for name in names {
            ctx = ctx.with_binding(
                name.clone(),
                BinderData::Uninterpreted(Type::new(TypeNode::Top, default_location())),
            );
        }
        evaluator.enable_contracts(&ctx);
    }
    let result = match evaluator.evaluate(term) {
        Ok(value) => json!({"value":wire(&value)}),
        Err(RuntimeError::ContractViolation(error)) => json!({
            "error":"ContractViolationError",
            "contract":{"blame":error.blame.to_string(),"binding":error.binding.pretty(),
                        "predicate":error.predicate,"location":error.location}
        }),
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
    evaluate(
        &req.term,
        &req.registry,
        req.trace,
        req.contracts.as_deref(),
    )
}
