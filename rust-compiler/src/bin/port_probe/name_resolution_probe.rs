use aeon_compiler::{
    name::{FreshCounter, Name},
    name_resolution::{
        self as r, Bound, QualifiedScope, ResolutionError, Resolver, UnqualifiedScope,
    },
    surface_ast::{STerm, SType},
    surface_bind::{Renamings, bind_expanded_program},
    surface_transform::parse_program,
};
use serde::Deserialize;
use serde_json::{Value, json};
#[derive(Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum Op {
    Term {
        value: STerm,
        bound: Vec<String>,
    },
    Type {
        value: SType,
        bound: Vec<String>,
    },
    Definitions {
        source: String,
        bind: bool,
    },
    Module {
        source: String,
        module: String,
        bind: bool,
        refresh: bool,
    },
    Open {
        additions: Vec<(String, Name)>,
    },
}
#[derive(Deserialize)]
pub struct Request {
    qualified: Vec<((String, String), Name)>,
    unqualified: Vec<(String, Name)>,
    constructors: Option<Vec<(String, Name)>>,
    operation: Op,
}
fn error(e: ResolutionError) -> Value {
    json!({"error":"NameResolutionError","message":e.message,"loc":e.loc})
}
fn result<T: serde::Serialize>(res: Result<T, ResolutionError>) -> Value {
    res.map(|v| json!({"value":v})).unwrap_or_else(error)
}
pub fn run(req: Request) -> Value {
    let mut q = QualifiedScope::from_entries(req.qualified);
    let mut u = UnqualifiedScope::from_entries(req.unqualified);
    let mut ctors = req.constructors.map(UnqualifiedScope::from_entries);
    let resolver = Resolver {
        qualified: &q,
        unqualified: &u,
        constructors: ctors.as_ref(),
    };
    match req.operation {
        Op::Term { value, bound } => {
            result(resolver.term(&value, &bound.into_iter().collect::<Bound>()))
        }
        Op::Type { value, bound } => {
            result(resolver.ty(&value, &bound.into_iter().collect::<Bound>()))
        }
        Op::Open { additions } => {
            for (bare, n) in additions {
                r::add_unqualified(&mut u, &bare, n);
            }
            json!({"unqualified":u})
        }
        Op::Definitions { source, bind } => {
            let mut fresh = FreshCounter::default();
            let Ok(mut p) = parse_program(&source, "test.ae", &mut fresh) else {
                return json!({"error":"ParseError"});
            };
            if bind {
                match bind_expanded_program(&p, &Renamings::default(), &mut fresh) {
                    Ok(v) => p = v,
                    Err(_) => return json!({"error":"BindingError"}),
                }
            }
            let mut rr = result(
                p.definitions
                    .iter()
                    .map(|d| resolver.definition(d))
                    .collect::<Result<Vec<_>, _>>(),
            );
            rr["fresh"] = json!(fresh.count().to_string());
            rr
        }
        Op::Module {
            source,
            module,
            bind,
            refresh,
        } => {
            let mut fresh = FreshCounter::default();
            let Ok(mut p) = parse_program(&source, "test.ae", &mut fresh) else {
                return json!({"error":"ParseError"});
            };
            if bind {
                match bind_expanded_program(&p, &Renamings::default(), &mut fresh) {
                    Ok(v) => p = v,
                    Err(_) => return json!({"error":"BindingError"}),
                }
            }
            let mut out = match r::build_module_scopes(
                &p.definitions,
                &module,
                &mut q,
                &u,
                &p.inductive_decls,
            ) {
                Ok(defs) => {
                    if refresh {
                        r::refresh_inductive_constructor_scopes(
                            &p.inductive_decls,
                            &defs,
                            &module,
                            &mut q,
                            ctors.get_or_insert_with(UnqualifiedScope::default),
                        );
                    }
                    json!({"value":defs})
                }
                Err(e) => error(e),
            };
            out["qualified"] = json!(q);
            out["unqualified"] = json!(u);
            out["constructors"] = json!(ctors);
            out["fresh"] = json!(fresh.count().to_string());
            out
        }
    }
}
