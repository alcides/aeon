use aeon_compiler::{
    bindings::Scope,
    desugar_helpers as d,
    name::{FreshCounter, Name},
    surface_bind::{Renamings, bind_expanded_program},
    surface_transform::parse_program,
};
use serde::Deserialize;
use serde_json::{Value, json};
use std::collections::HashMap;
#[derive(Deserialize)]
pub struct Request {
    source: String,
    bind: bool,
    main_hole: bool,
    recursors: Vec<(String, Name)>,
}
pub fn run(req: Request) -> Value {
    let mut fresh = FreshCounter::default();
    let Ok(mut p) = parse_program(&req.source, "test.ae", &mut fresh) else {
        return json!({"error":"ParseError"});
    };
    if req.bind {
        match bind_expanded_program(&p, &Renamings::default(), &mut fresh) {
            Ok(v) => p = v,
            Err(_) => return json!({"error":"AssertionError"}),
        }
    }
    let main = d::determine_main_function(&p, req.main_hole);
    let signatures: Vec<_> = p.definitions.iter().map(d::type_of_definition).collect();
    let inferred: Vec<_> = p
        .definitions
        .iter()
        .map(d::definition_with_inferred_decreasing)
        .collect();
    let mut ctx = Scope::new(vec![]);
    let spine = d::update_program_and_context(main.clone(), &p.definitions, &mut ctx);
    let recursors: HashMap<_, _> = req.recursors.into_iter().collect();
    let lower = d::MatchLowering::new(&p.inductive_decls, &recursors);
    let lowered = lower.term(&spine);
    json!({"main":main,"signatures":signatures,"inferred":inferred,"spine":spine,"lowered":lowered,"context":super::context_bind_probe::encode(&ctx),
           "types":d::dedupe_type_decls(&p.type_decls),"fresh":fresh.count().to_string()})
}
