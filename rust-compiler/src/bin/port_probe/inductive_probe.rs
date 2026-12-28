use aeon_compiler::{
    induction,
    inductives::{self, ConstructorRegistry, InductiveError},
    name::FreshCounter,
    surface_bind::{Renamings, bind_expanded_program},
    surface_parser::syntax_diagnostic,
    surface_transform::{SurfaceError, parse_program},
    typeclasses::{self, Registry},
};
use serde::Deserialize;
use serde_json::{Value, json};
#[derive(Deserialize)]
pub struct Step {
    source: String,
    #[serde(default)]
    imported: Vec<String>,
    phases: Vec<String>,
    #[serde(default)]
    clear_registry: bool,
}
fn parse_error(e: SurfaceError, source: &str, filename: &str) -> Value {
    match e {
        SurfaceError::Semantic(e) => json!({"semantic":e}),
        SurfaceError::Syntax(error) => {
            let diagnostic = syntax_diagnostic(&error, source, filename);
            let rendered = diagnostic.as_ref().map(|d| d.render());
            json!({"syntax":{"error":error,"diagnostic":diagnostic,"rendered":rendered}})
        }
    }
}
pub(super) fn inductive_error(e: InductiveError) -> Value {
    match e {
        InductiveError::TypeError(msg) => json!({"error":"TypeError","message":msg}),
        InductiveError::ValueError(msg) => json!({"error":"ValueError","message":msg}),
        InductiveError::KeyError(msg) => json!({"error":"KeyError","message":msg}),
        InductiveError::AssertionError => json!({"error":"AssertionError"}),
    }
}
fn step(
    s: Step,
    registry: &mut ConstructorRegistry,
    classes: &mut Registry,
    fresh: &mut FreshCounter,
) -> Value {
    if s.clear_registry {
        registry.clear();
    }
    let mut p = match parse_program(&s.source, "test.ae", fresh) {
        Ok(p) => p,
        Err(e) => return parse_error(e, &s.source, "test.ae"),
    };
    let mut imports = vec![];
    for (i, source) in s.imported.iter().enumerate() {
        let filename = format!("import{i}.ae");
        match parse_program(source, &filename, fresh) {
            Ok(p) => imports.extend(p.inductive_decls),
            Err(e) => return parse_error(e, source, &filename),
        }
    }
    for phase in s.phases {
        p = match phase.as_str() {
            "induction" => match induction::expand_induction(&p, &imports) {
                Ok(p) => p,
                Err(e) => {
                    return json!({"semantic":{"category":"ProofElaborationError","cause":null,"message":e.message,"loc":e.loc}});
                }
            },
            "bind" => match bind_expanded_program(&p, &Renamings::default(), fresh) {
                Ok(p) => p,
                Err(_) => return json!({"error":"AssertionError"}),
            },
            "classes" => match typeclasses::expand_typeclasses(&p, classes, fresh) {
                Ok(p) => p,
                Err(e) => {
                    return json!({"semantic":{"category":"TypeClassError","cause":null,"message":e.message,"loc":e.loc}});
                }
            },
            "infer" => match inductives::infer_inductive_rforall_decls(&p) {
                Ok(p) => p,
                Err(e) => return inductive_error(e),
            },
            "expand" => match inductives::expand_inductive_decls(&p, registry, fresh) {
                Ok(p) => p,
                Err(e) => return inductive_error(e),
            },
            _ => return json!({"error":"InvalidProbePhase"}),
        };
    }
    json!({"ast":p})
}
pub fn run(steps: Vec<Step>) -> Value {
    let mut registry = ConstructorRegistry::default();
    let mut classes = Registry::default();
    let mut fresh = FreshCounter::default();
    let mut out = vec![];
    for s in steps {
        let result = step(s, &mut registry, &mut classes, &mut fresh);
        out.push(json!({"result":result,"registry":registry,"typeclasses":classes,"fresh":fresh.count().to_string()}));
    }
    json!(out)
}
