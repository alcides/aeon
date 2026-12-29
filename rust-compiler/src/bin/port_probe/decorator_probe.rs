use aeon_compiler::{
    decorators::{self as d, DecoratorError, Expander, Metadata},
    inductives::ConstructorRegistry,
    name::FreshCounter,
    surface_ast::{STerm, SType},
    surface_bind::{Renamings, bind_expanded_program},
    surface_pretty::{pretty_term, pretty_type},
    surface_transform::{parse_expression, parse_program, parse_type},
};
use serde::Deserialize;
use serde_json::{Value, json};
use std::{
    collections::BTreeMap,
    path::PathBuf,
    sync::atomic::{AtomicU64, Ordering},
};
#[derive(Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum Request {
    Decorators {
        source: String,
        bind: bool,
        phases: Vec<String>,
        registry: ConstructorRegistry,
        files: BTreeMap<String, String>,
        #[serde(default)]
        bodies: Vec<(usize, STerm)>,
    },
    PrintTerm {
        source: Option<String>,
        term: Option<STerm>,
        top_level: bool,
    },
    PrintType {
        source: Option<String>,
        ty: Option<SType>,
    },
}
static NEXT: AtomicU64 = AtomicU64::new(0);
struct Fixtures(PathBuf);
impl Fixtures {
    fn new(files: BTreeMap<String, String>) -> std::io::Result<Self> {
        let root = std::env::temp_dir().join(format!(
            "aeon-decorator-probe-{}-{}",
            std::process::id(),
            NEXT.fetch_add(1, Ordering::Relaxed)
        ));
        std::fs::create_dir(&root)?;
        let tmp = Self(root);
        for (name, data) in files {
            if !safe_name(&name) {
                return Err(std::io::Error::other("invalid fixture name"));
            }
            std::fs::write(tmp.0.join(name), data)?;
        }
        Ok(tmp)
    }
    fn read(&self, name: &str) -> Result<String, DecoratorError> {
        if !safe_name(name) {
            return Err(DecoratorError::new("InvalidFixturePath", ""));
        }
        let s = std::fs::read_to_string(self.0.join(name)).map_err(|e| {
            if e.kind() == std::io::ErrorKind::NotFound {
                DecoratorError::new(
                    "FileNotFoundError",
                    format!("[Errno 2] No such file or directory: '{name}'"),
                )
            } else {
                DecoratorError::new("IOError", e.to_string())
            }
        })?;
        Ok(s.replace("\r\n", "\n").replace('\r', "\n"))
    }
}
impl Drop for Fixtures {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}
fn safe_name(s: &str) -> bool {
    !s.is_empty()
        && s.bytes()
            .all(|b| b.is_ascii_alphanumeric() || matches!(b, b'_' | b'.' | b'-'))
        && s != "."
        && s != ".."
}
pub fn run(req: Request) -> Value {
    let mut fresh = FreshCounter::default();
    match req {
        Request::PrintTerm {
            source,
            term,
            top_level,
        } => {
            let t = if let Some(source) = source {
                match parse_expression(&source, "test.ae", &mut fresh) {
                    Ok(t) => t,
                    Err(_) => return json!({"error":"ParseError"}),
                }
            } else if let Some(t) = term {
                t
            } else {
                return json!({"error":"InvalidProbe"});
            };
            json!({"text":pretty_term(&t,top_level),"fresh":fresh.count().to_string()})
        }
        Request::PrintType { source, ty } => {
            let t = if let Some(source) = source {
                match parse_type(&source, "test.ae", &mut fresh) {
                    Ok(t) => t,
                    Err(_) => return json!({"error":"ParseError"}),
                }
            } else if let Some(t) = ty {
                t
            } else {
                return json!({"error":"InvalidProbe"});
            };
            json!({"text":pretty_type(&t),"fresh":fresh.count().to_string()})
        }
        Request::Decorators {
            source,
            bind,
            phases,
            registry,
            files,
            bodies,
        } => {
            let Ok(fixture) = Fixtures::new(files) else {
                return json!({"error":"FixtureError"});
            };
            let Ok(mut p) = parse_program(&source, "test.ae", &mut fresh) else {
                return json!({"error":"ParseError"});
            };
            if bind {
                match bind_expanded_program(&p, &Renamings::default(), &mut fresh) {
                    Ok(v) => p = v,
                    Err(_) => return json!({"error":"AssertionError"}),
                }
            }
            for (i, t) in bodies {
                let Some(d) = p.definitions.get_mut(i) else {
                    return json!({"error":"InvalidProbe"});
                };
                d.body = t;
            }
            let mut metadata = Metadata::default();
            let mut outputs = vec![];
            for phase in phases {
                let result = match phase.as_str() {
                    "apply" => {
                        let mut e = Expander {
                            fresh: &mut fresh,
                            constructors: &registry,
                            read_csv: |name: &str| fixture.read(name),
                        };
                        metadata = Metadata::default();
                        e.apply_definitions(&p.definitions, &mut metadata)
                    }
                    "by" => d::lower_by_with_metadata(&p.definitions, &mut metadata, &mut fresh),
                    "queue" => Ok(d::collect_core_queue(&p.definitions, &mut metadata)),
                    "core" => {
                        d::apply_core_decorators(&mut metadata).map(|()| p.definitions.clone())
                    }
                    _ => return json!({"error":"InvalidPhase"}),
                };
                match result {
                    Ok(defs) => p.definitions = defs,
                    Err(e) => {
                        return json!({"result":e,"fresh":fresh.count().to_string(),"outputs":outputs});
                    }
                };
                outputs
                    .push(json!({"ast":p,"metadata":metadata,"fresh":fresh.count().to_string()}));
            }
            json!({"outputs":outputs})
        }
    }
}
