use aeon_compiler::{
    desugar_proofs::{self as d, ProofPrepError, TacticMetadata},
    inductives::ConstructorRegistry,
    name::FreshCounter,
    surface_ast::STerm,
    surface_bind::{Renamings, bind_expanded_program},
    surface_transform::parse_program,
};
use serde::Deserialize;
use serde_json::{Value, json};
#[derive(Deserialize)]
pub struct Request {
    source: Option<String>,
    term: Option<STerm>,
    bind: bool,
    phases: Vec<String>,
    registry: ConstructorRegistry,
    metadata: TacticMetadata,
    #[serde(default)]
    bodies: Vec<(usize, STerm)>,
}
fn error(e: ProofPrepError) -> Value {
    match e {
        ProofPrepError::TypeError(msg) => json!({"error":"TypeError","message":msg}),
        ProofPrepError::ValueError(msg) => json!({"error":"ValueError","message":msg}),
        ProofPrepError::AssertionError => json!({"error":"AssertionError"}),
        ProofPrepError::ExpansionLimit => json!({"error":"ExpansionLimit"}),
    }
}
pub fn run(req: Request) -> Value {
    let mut fresh = FreshCounter::default();
    let mut metadata = req.metadata;
    let mut outputs = vec![];
    if let Some(t) = req.term {
        let mut scripts = vec![];
        return match d::lower_by_blocks(&t, &mut fresh, &mut scripts) {
            Ok(t) => json!({"term":t,"scripts":scripts,"fresh":fresh.count().to_string()}),
            Err(e) => json!({"result":error(e),"fresh":fresh.count().to_string()}),
        };
    }
    let Some(source) = req.source else {
        return json!({"error":"InvalidProbe"});
    };
    let Ok(mut p) = parse_program(&source, "test.ae", &mut fresh) else {
        return json!({"error":"ParseError"});
    };
    if req.bind {
        match bind_expanded_program(&p, &Renamings::default(), &mut fresh) {
            Ok(v) => p = v,
            Err(_) => return json!({"error":"AssertionError"}),
        }
    }
    for (i, body) in req.bodies {
        let Some(d) = p.definitions.get_mut(i) else {
            return json!({"error":"InvalidProbe"});
        };
        d.body = body;
    }
    for phase in req.phases {
        let result = match phase.as_str() {
            "gpu" => {
                p = d::inject_gpu_import(&p);
                Ok(p.definitions.clone())
            }
            "reflect" => d::reflect_underscore(&p.definitions, &req.registry),
            "inline" => d::inline_refinement_library_predicates(&p.definitions),
            "by" => d::lower_by_definitions(&p.definitions, &mut metadata, &mut fresh),
            _ => return json!({"error":"InvalidPhase"}),
        };
        match result {
            Ok(defs) => p.definitions = defs,
            Err(e) => {
                return json!({"result":error(e),"metadata":metadata,"outputs":outputs,"fresh":fresh.count().to_string()});
            }
        };
        outputs.push(json!({"ast":p,"metadata":metadata,"fresh":fresh.count().to_string()}));
    }
    json!({"outputs":outputs})
}
