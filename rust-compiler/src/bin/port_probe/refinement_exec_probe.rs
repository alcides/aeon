use aeon_compiler::{
    ast::Term,
    inductives::ConstructorRegistry,
    name::FreshCounter,
    refinement_exec::{FoldError, Folder},
    surface_ast::STerm,
};
use serde::Deserialize;
use serde_json::{Value, json};
#[derive(Deserialize)]
pub struct Request {
    term: STerm,
    #[serde(default)]
    deps: Vec<Term>,
    #[serde(default)]
    registry: ConstructorRegistry,
}
pub fn run(req: Request) -> Value {
    let mut fresh = FreshCounter::default();
    match Folder::new(&req.term, &req.deps, &req.registry, &mut fresh).run() {
        Ok(r) => {
            json!({"stage":"refinement_execution","status":"folded","term":r.term,"output":r.output,"deferred":r.deferred})
        }
        Err(FoldError::OpenHole) => {
            json!({"stage":"refinement_execution","status":"HoleEvaluationError"})
        }
        Err(FoldError::ResourceLimit) => {
            json!({"stage":"refinement_execution","status":"ResourceLimit"})
        }
    }
}
