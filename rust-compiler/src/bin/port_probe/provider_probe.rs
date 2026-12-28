use aeon_compiler::{
    inductives::{ConstructorRegistry, expand_inductive_decls, infer_inductive_rforall_decls},
    name::FreshCounter,
    provider_hoist as p,
    surface_bind::{Renamings, bind_expanded_program},
    surface_transform::parse_program,
    typeclasses::{Registry, expand_typeclasses},
};
use serde::Deserialize;
use serde_json::{Value, json};
use std::collections::{BTreeSet, HashSet};
#[derive(Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum Request {
    Globals {
        source: String,
    },
    Hoist {
        source: String,
        bind: bool,
        providers: HashSet<String>,
        expand_classes: bool,
        expand_inductives: bool,
    },
}
pub fn run(req: Request) -> Value {
    match req {
        Request::Globals { source } => {
            json!({"globals":p::native_global_names(&source).map(|s|s.into_iter().collect::<BTreeSet<_>>())})
        }
        Request::Hoist {
            source,
            bind,
            providers,
            expand_classes,
            expand_inductives,
        } => {
            let mut f = FreshCounter::default();
            let Ok(mut prog) = parse_program(&source, "test.ae", &mut f) else {
                return json!({"error":"ParseError"});
            };
            if bind {
                match bind_expanded_program(&prog, &Renamings::default(), &mut f) {
                    Ok(v) => prog = v,
                    Err(_) => return json!({"error":"AssertionError"}),
                }
            }
            let original: HashSet<_> = prog.definitions.iter().map(|d| d.name.clone()).collect();
            let mut generated = HashSet::new();
            if expand_classes {
                match expand_typeclasses(&prog, &mut Registry::default(), &mut f) {
                    Ok(v) => prog = v,
                    Err(e) => {
                        return json!({"error":"TypeClassError","message":e.message,"loc":e.loc});
                    }
                }
                generated.extend(
                    prog.definitions
                        .iter()
                        .filter(|d| !original.contains(&d.name))
                        .map(|d| d.name.clone()),
                );
            }
            if expand_inductives {
                match infer_inductive_rforall_decls(&prog).and_then(|v| {
                    expand_inductive_decls(&v, &mut ConstructorRegistry::default(), &mut f)
                }) {
                    Ok(v) => prog = v,
                    Err(_) => return json!({"error":"InductiveError"}),
                }
            }
            let mut names: HashSet<_> = prog
                .definitions
                .iter()
                .filter(|d| providers.contains(d.name.pretty()))
                .map(|d| d.name.clone())
                .collect();
            names.extend(generated);
            let partitioned = p::hoist_native_imports(&prog.definitions);
            let direct = p::hoist_typeclass_providers(&prog.definitions, &names);
            let ordered = p::hoist_typeclass_providers(&partitioned, &names);
            json!({"partitioned":partitioned,"direct":direct,"ordered":ordered,"fresh":f.count().to_string()})
        }
    }
}
