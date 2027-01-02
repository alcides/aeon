use aeon_compiler::{
    module_resolution::{self as m, CompilationOptions, ResolveError, SourceSession},
    name::FreshCounter,
    surface_ast::ImportAe,
    surface_parser::syntax_diagnostic,
    surface_transform::{SurfaceError, parse_program},
};
use serde::Deserialize;
use serde_json::{Value, json};
use std::{collections::HashMap, io, path::PathBuf, sync::Arc};

#[derive(Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum Step {
    Roots,
    Resolve {
        module: String,
    },
    Read {
        path: PathBuf,
    },
    Parse {
        import: ImportAe,
    },
    Overlay {
        path: PathBuf,
        source: Option<String>,
    },
    Clear,
    Collect {
        source: String,
    },
    NewSession,
    FileImports {
        source: String,
    },
    Inline {
        source: String,
    },
}
#[derive(Deserialize)]
pub struct SourceRequest {
    cwd: PathBuf,
    package: PathBuf,
    aeonpath: String,
    package_only: bool,
    steps: Vec<Step>,
}
pub(super) fn source_error(error: SurfaceError, source: &str, filename: &str) -> Value {
    match error {
        SurfaceError::Semantic(e) => json!({"semantic":e}),
        SurfaceError::Syntax(error) => {
            let diagnostic = syntax_diagnostic(&error, source, filename);
            let rendered = diagnostic.as_ref().map(|d| d.render());
            json!({"syntax":{"error":error,"diagnostic":diagnostic,"rendered":rendered}})
        }
    }
}
pub(super) fn err(error: ResolveError) -> Value {
    match error {
        ResolveError::MissingModule {
            ref import,
            ref containers,
        } => {
            json!({"error":"ModuleNotFoundAeonError","message":error.to_string(),"loc":import.loc,"containers":containers})
        }
        ResolveError::UnavailablePackage | ResolveError::EscapesPackage(_) => {
            json!({"error":"ValueError","message":error.to_string()})
        }
        ResolveError::SymlinkLoop(_) => json!({"error":"RuntimeError"}),
        ResolveError::Io { path, error } => {
            let category = match error.kind() {
                io::ErrorKind::NotFound => "FileNotFoundError",
                io::ErrorKind::NotADirectory => "NotADirectoryError",
                io::ErrorKind::IsADirectory => "IsADirectoryError",
                io::ErrorKind::PermissionDenied => "PermissionError",
                io::ErrorKind::InvalidData => "UnicodeDecodeError",
                _ => "OSError",
            };
            json!({"error":category,"path":if category=="UnicodeDecodeError"{None}else{Some(path)}})
        }
        ResolveError::Parse {
            path,
            source,
            error,
        } => source_error(error, &source, &path.to_string_lossy()),
    }
}
pub fn run(req: SourceRequest) -> Value {
    let session = || {
        SourceSession::new(
            req.cwd.clone(),
            m::package_libraries_dir(&req.package),
            m::split_aeonpath(req.aeonpath.as_ref()),
            CompilationOptions {
                package_only_imports: req.package_only,
                ..CompilationOptions::default()
            },
        )
    };
    let mut s = session();
    let mut fresh = FreshCounter::default();
    let mut parsed: Vec<Arc<aeon_compiler::surface_ast::Program>> = vec![];
    let mut out = vec![];
    let mut registry = aeon_compiler::inductives::ConstructorRegistry::default();
    for step in req.steps {
        let result = match step {
            Step::Roots => s
                .search_containers()
                .map(|r| json!({"roots":r}))
                .unwrap_or_else(err),
            Step::Resolve { module } => s
                .resolve_module_source(&module)
                .map(|p| json!({"path":p}))
                .unwrap_or_else(err),
            Step::Read { path } => s
                .read_source(&path)
                .map(|t| json!({"source":t}))
                .unwrap_or_else(err),
            Step::Parse { import } => match s.resolve_import(&import, &mut fresh) {
                Ok(p) => {
                    let identity = parsed
                        .iter()
                        .position(|v| Arc::ptr_eq(v, &p))
                        .unwrap_or(parsed.len());
                    if identity == parsed.len() {
                        parsed.push(p.clone());
                    }
                    json!({"ast":p,"identity":identity})
                }
                Err(e) => err(e),
            },
            Step::Overlay { path, source } => {
                match m::canonical_source_path(&s.cwd, &path, false) {
                    Ok(path) => {
                        if let Some(source) = source {
                            s.source_overrides.insert(path, source);
                        } else {
                            s.source_overrides.remove(&path);
                        }
                        json!({"overlay":true})
                    }
                    Err(e) => err(e),
                }
            }
            Step::Clear => {
                s.clear_import_cache();
                json!({"clear":true})
            }
            Step::NewSession => {
                s = session();
                registry.clear();
                json!({"new_session":true})
            }
            Step::Collect { source } => {
                let filename = s.cwd.join("Main.ae").to_string_lossy().to_string();
                match parse_program(&source, &filename, &mut fresh) {
                    Ok(p) => {
                        let (classes, instances) =
                            m::collect_imported_typeclasses(&p, &mut s, &mut fresh);
                        json!({"classes":classes,"instances":instances})
                    }
                    Err(e) => source_error(e, &source, &filename),
                }
            }
            Step::Inline { source } => {
                use aeon_compiler::inductives::InductiveError;
                use aeon_compiler::source_imports::{self, InlineError};
                let filename = s.cwd.join("Main.ae").to_string_lossy().to_string();
                match parse_program(&source, &filename, &mut fresh) {
                    Ok(p) => {
                        let imports: Vec<_> = m::file_imports(&p).into_iter().cloned().collect();
                        let mut seen = HashMap::new();
                        let result = source_imports::handle_imports(
                            &imports,
                            &p.definitions,
                            &p.type_decls,
                            &mut s,
                            &mut registry,
                            &mut fresh,
                            &mut seen,
                        );
                        let mut value = match result {
                            Ok(p) => {
                                json!({"definitions":p.definitions,"type_decls":p.type_decls,"inductives":p.inductive_decls,"qualified":p.qualified,"unqualified":p.unqualified})
                            }
                            Err(InlineError::Resolve(e)) => err(e),
                            Err(InlineError::Resolution(e)) => {
                                json!({"error":"NameResolutionError","message":e.message,"loc":e.loc})
                            }
                            Err(InlineError::Inductive(e)) => match e {
                                InductiveError::TypeError(msg) => {
                                    json!({"error":"TypeError","message":msg})
                                }
                                InductiveError::ValueError(msg) => {
                                    json!({"error":"ValueError","message":msg})
                                }
                                InductiveError::KeyError(msg) => {
                                    json!({"error":"KeyError","message":msg})
                                }
                                InductiveError::AssertionError => json!({"error":"AssertionError"}),
                            },
                        };
                        value["seen"] = json!(seen);
                        value["registry"] = json!(registry);
                        value
                    }
                    Err(e) => source_error(e, &source, &filename),
                }
            }
            Step::FileImports { source } => {
                let filename = s.cwd.join("Main.ae").to_string_lossy().to_string();
                match parse_program(&source, &filename, &mut fresh) {
                    Ok(p) => json!({"imports":m::file_imports(&p)}),
                    Err(e) => source_error(e, &source, &filename),
                }
            }
        };
        let mut paths: Vec<_> = s
            .parsed_paths()
            .map(|p| p.to_string_lossy().to_string())
            .collect();
        paths.sort();
        let mut source_paths: Vec<_> = s
            .source_paths
            .iter()
            .map(|p| p.to_string_lossy().to_string())
            .collect();
        source_paths.sort();
        out.push(json!({"result":result,"fresh":fresh.count().to_string(),"source_paths":source_paths,"parsed_paths":paths}));
    }
    json!(out)
}
pub fn order(roots: Vec<String>, dependencies: HashMap<String, Vec<String>>) -> Value {
    json!(m::dependency_order(
        roots.iter().map(String::as_str),
        &dependencies
    ))
}
