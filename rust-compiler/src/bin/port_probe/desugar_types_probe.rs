use aeon_compiler::{
    bindings::Scope,
    desugar_types as d,
    import_interfaces::ElaborationScope,
    inductives::{self, ConstructorRegistry, InductiveError},
    name::{FreshCounter, Name},
    name_resolution::UnqualifiedScope,
    surface_ast::STerm,
    surface_bind::{Renamings, bind_expanded_program},
    surface_transform::{parse_expression, parse_program, parse_type},
    typeclasses::{self, Registry},
};
use serde::Deserialize;
use serde_json::{Value, json};
use std::collections::HashSet;
#[derive(Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum Request {
    Definitions {
        sources: Vec<(String, String)>,
        bind: bool,
        classes: bool,
        #[serde(default)]
        expand_inductives: bool,
        phases: Vec<String>,
        known: HashSet<String>,
        imports: HashSet<Name>,
        canonical: Vec<Name>,
    },
    Context {
        source: Option<String>,
        term: Option<STerm>,
        context: Vec<super::context_bind_probe::Entry>,
        constructors: Vec<(String, Name)>,
        types: Vec<Name>,
        instances: Vec<(Name, String)>,
        phases: Vec<String>,
    },
}
pub(super) fn encode_context(c: &ElaborationScope) -> Value {
    json!({"entries":super::context_bind_probe::encode(&c.entries),"constructor_to_type":c.constructor_to_type,"constructor_defs":c.constructor_defs,"instances":c.instances})
}
pub fn run(req: Request) -> Value {
    let mut fresh = FreshCounter::default();
    match req {
        Request::Definitions {
            sources,
            bind,
            classes,
            expand_inductives,
            phases,
            known,
            imports,
            canonical,
        } => {
            let mut registry = Registry::default();
            let mut constructors = ConstructorRegistry::default();
            let mut defs = vec![];
            let mut types = vec![];
            for (file, source) in sources {
                let Ok(mut p) = parse_program(&source, &file, &mut fresh) else {
                    return json!({"error":"ParseError"});
                };
                if bind {
                    match bind_expanded_program(&p, &Renamings::default(), &mut fresh) {
                        Ok(v) => p = v,
                        Err(_) => return json!({"error":"AssertionError"}),
                    }
                }
                if classes {
                    match typeclasses::expand_typeclasses(&p, &mut registry, &mut fresh) {
                        Ok(v) => p = v,
                        Err(e) => {
                            return json!({"error":"TypeClassError","message":e.message,"loc":e.loc});
                        }
                    }
                }
                if expand_inductives {
                    match inductives::infer_inductive_rforall_decls(&p).and_then(|p| {
                        inductives::expand_inductive_decls(&p, &mut constructors, &mut fresh)
                    }) {
                        Ok(v) => p = v,
                        Err(InductiveError::TypeError(msg)) => {
                            return json!({"error":"TypeError","message":msg,"fresh":fresh.count().to_string(),"outputs":[]});
                        }
                        Err(_) => return json!({"error":"AssertionError"}),
                    }
                }
                defs.extend(p.definitions);
                types.extend(p.type_decls);
            }
            let mut outputs = vec![];
            for phase in phases {
                defs = match phase.as_str() {
                    "bare" => d::expand_bare_parametric_type_ctors(&defs, &types, &mut fresh),
                    "forall" => d::introduce_forall(&defs, &types, &known, &registry),
                    "rforall" => match d::introduce_rforall(&defs, &imports) {
                        Ok(v) => v,
                        Err(d::RefinementInferenceError::TypeError(msg)) => {
                            return json!({"error":"TypeError","message":msg,"fresh":fresh.count().to_string(),"outputs":outputs});
                        }
                    },
                    "canonical" => d::canonicalize_definitions(&defs, &canonical),
                    _ => return json!({"error":"InvalidPhase"}),
                };
                outputs.push(json!({"definitions":defs,"fresh":fresh.count().to_string()}));
            }
            json!({"outputs":outputs})
        }
        Request::Context {
            source,
            term,
            context,
            constructors,
            types,
            instances,
            phases,
        } => {
            let mut term = if let Some(source) = source {
                match parse_expression(&source, "test.ae", &mut fresh) {
                    Ok(v) => v,
                    Err(_) => return json!({"error":"ParseError"}),
                }
            } else if let Some(t) = term {
                t
            } else {
                return json!({"error":"InvalidProbe"});
            };
            let Ok(entries) = super::context_bind_probe::entries(context, |s| {
                parse_type(s, "test.ae", &mut fresh).map_err(|e| e.to_string())
            }) else {
                return json!({"error":"ParseError"});
            };
            let mut givens = vec![];
            for (n, s) in instances {
                let Ok(t) = parse_type(&s, "test.ae", &mut fresh) else {
                    return json!({"error":"ParseError"});
                };
                givens.push((n, t));
            }
            let mut ctx = ElaborationScope {
                entries: Scope::new(entries),
                constructor_to_type: UnqualifiedScope::from_entries(constructors.clone()),
                constructor_defs: UnqualifiedScope::from_entries(constructors),
                instances: givens,
            };
            let mut outputs = vec![];
            for phase in phases {
                (term, ctx) = match phase.as_str() {
                    "canonical" => d::canonicalize_imported(&term, &ctx, &types),
                    "concrete" => match d::replace_concrete_types(&term, &ctx, &types) {
                        Ok(v) => v,
                        Err(e) => {
                            return json!({"substitution_error":e,"fresh":fresh.count().to_string(),"outputs":outputs});
                        }
                    },
                    _ => return json!({"error":"InvalidPhase"}),
                };
                outputs.push(json!({"term":term,"ctx":encode_context(&ctx),"fresh":fresh.count().to_string()}));
            }
            json!({"outputs":outputs})
        }
    }
}
