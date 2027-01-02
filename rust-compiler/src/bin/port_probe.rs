//! Test-only JSON-lines seam; no source-language delegation or fallback.
#[path = "port_probe/ast_probe.rs"]
mod ast_probe;
#[path = "port_probe/compilation_probe.rs"]
mod compilation_probe;
#[path = "port_probe/contata_probe.rs"]
mod contata_probe;
#[path = "port_probe/context_bind_probe.rs"]
mod context_bind_probe;
#[path = "port_probe/context_probe.rs"]
mod context_probe;
#[path = "port_probe/core_typing_probe.rs"]
mod core_typing_probe;
#[path = "port_probe/decorator_probe.rs"]
mod decorator_probe;
#[path = "port_probe/desugar_helpers_probe.rs"]
mod desugar_helpers_probe;
#[path = "port_probe/desugar_probe.rs"]
mod desugar_probe;
#[path = "port_probe/desugar_proofs_probe.rs"]
mod desugar_proofs_probe;
#[path = "port_probe/desugar_types_probe.rs"]
mod desugar_types_probe;
#[path = "port_probe/elaborate_term_probe.rs"]
mod elaborate_term_probe;
#[path = "port_probe/inductive_probe.rs"]
mod inductive_probe;
#[path = "port_probe/inference_probe.rs"]
mod inference_probe;
#[path = "port_probe/interfaces_probe.rs"]
mod interfaces_probe;
#[path = "port_probe/lowering_probe.rs"]
mod lowering_probe;
#[path = "port_probe/module_probe.rs"]
mod module_probe;
#[path = "port_probe/name_graph.rs"]
mod name_graph;
#[path = "port_probe/name_resolution_probe.rs"]
mod name_resolution_probe;
#[path = "port_probe/ownership_probe.rs"]
mod ownership_probe;
#[path = "port_probe/provider_probe.rs"]
mod provider_probe;
#[path = "port_probe/subtyping_probe.rs"]
mod subtyping_probe;
#[path = "port_probe/surface_ops_probe.rs"]
mod surface_ops_probe;
#[path = "port_probe/vc_display_probe.rs"]
mod vc_display_probe;

#[path = "port_probe/smt_prepare_probe.rs"]
mod smt_prepare_probe;

#[path = "port_probe/assessment_probe.rs"]
mod assessment_probe;
#[path = "port_probe/llvm_cpu_probe.rs"]
mod llvm_cpu_probe;
#[path = "port_probe/pbe_probe.rs"]
mod pbe_probe;
#[path = "port_probe/refinement_examples_probe.rs"]
mod refinement_examples_probe;
#[path = "port_probe/refinement_exec_probe.rs"]
mod refinement_exec_probe;
#[path = "port_probe/runtime_probe.rs"]
mod runtime_probe;
#[path = "port_probe/verification_driver_probe.rs"]
mod verification_driver_probe;

use aeon_compiler::{
    kind::Kind,
    location::{Location, Position},
    multiplicity::{Multiplicity, MultiplicityError},
    name::{FreshCounter, Name},
    persistent::{PersistentMap, PersistentSequence},
    scripts::{subscript, superscript},
};
use num_bigint::BigInt;
use serde::Deserialize;
use serde_json::{Value, json};
use std::io::{self, BufRead, Write};

#[derive(Deserialize)]
#[serde(rename_all = "snake_case")]
enum KindInput {
    Base,
    Star,
    Arrow(Box<KindInput>, Box<KindInput>),
}
impl From<KindInput> for Kind {
    fn from(value: KindInput) -> Self {
        match value {
            KindInput::Base => Self::Base,
            KindInput::Star => Self::Star,
            KindInput::Arrow(a, b) => Self::arrow((*a).into(), (*b).into()),
        }
    }
}

#[derive(Deserialize)]
#[serde(tag = "op", rename_all = "snake_case")]
enum Request {
    BustleValues {
        schemas: aeon_compiler::bustle_bank::Schemas,
        checks: Vec<(aeon_compiler::decorators::GroundValue, String)>,
        columns: Vec<Vec<aeon_compiler::decorators::GroundValue>>,
        expected: Vec<aeon_compiler::decorators::GroundValue>,
    },
    PbeCandidate {
        request: Box<pbe_probe::Request>,
    },
    RefinementExamples {
        request: Box<refinement_examples_probe::Request>,
    },
    ContataRefinement {
        request: contata_probe::Request,
    },
    Assessment {
        request: assessment_probe::Request,
    },
    VcDisplay {
        request: vc_display_probe::Request,
    },
    ModuleLink {
        request: compilation_probe::LinkRequest,
    },
    Compilation {
        request: compilation_probe::Request,
    },
    VerificationDriver {
        request: verification_driver_probe::Request,
    },
    RefinementExec {
        request: refinement_exec_probe::Request,
    },
    Runtime {
        request: runtime_probe::Request,
    },
    LlvmCpu {
        request: llvm_cpu_probe::Request,
    },
    LlvmRange {
        predicate: aeon_compiler::ast::Liquid,
        binder: Name,
        bits: u32,
    },
    SmtPrepare {
        request: smt_prepare_probe::Request,
    },
    Ownership {
        request: ownership_probe::Request,
    },
    Subtyping {
        request: subtyping_probe::Request,
    },
    CoreTyping {
        request: core_typing_probe::Request,
    },
    Lowering {
        request: lowering_probe::Request,
    },
    ElaborateTerm {
        request: elaborate_term_probe::Request,
    },
    Inference {
        request: inference_probe::Request,
    },
    Desugar {
        request: desugar_probe::Request,
    },
    ProviderHoist {
        request: provider_probe::Request,
    },
    Decorators {
        request: decorator_probe::Request,
    },
    DesugarProofs {
        request: desugar_proofs_probe::Request,
    },
    DesugarTypes {
        request: desugar_types_probe::Request,
    },
    DesugarHelpers {
        request: desugar_helpers_probe::Request,
    },
    InductivePipeline {
        steps: Vec<inductive_probe::Step>,
    },
    ImportInterfaces {
        request: interfaces_probe::Request,
    },
    ResolveNames {
        request: name_resolution_probe::Request,
    },
    SourceSession {
        request: module_probe::SourceRequest,
    },
    DependencyOrder {
        roots: Vec<String>,
        dependencies: std::collections::HashMap<String, Vec<String>>,
    },
    SurfaceOps {
        request: surface_ops_probe::Op,
    },
    BindContext {
        domain: String,
        entries: Vec<context_bind_probe::Entry>,
        source: String,
    },
    BindingContext {
        steps: Vec<context_probe::Op>,
    },
    ParseSurfaceAst {
        source: String,
        domain: Option<String>,
        bind: Option<bool>,
        incoming: Option<Vec<(String, Name)>>,
        expand_classes: Option<bool>,
    },
    ParseSurface {
        source: String,
    },
    ProofLayout {
        source: String,
    },
    ParseCore {
        domain: String,
        source: String,
        bind: Option<bool>,
        incoming: Option<Vec<(String, Name)>>,
    },
    Ast {
        request: ast_probe::AstRequest,
    },
    Parse {
        token: String,
    },
    Add {
        a: String,
        b: String,
    },
    Mul {
        a: String,
        b: String,
    },
    Scripts {
        text: String,
    },
    Name {
        text: String,
        id: String,
        other_text: String,
        other_id: String,
    },
    Kind {
        actual: KindInput,
        expected: KindInput,
        parameters: Vec<KindInput>,
    },
    Fresh {
        count: usize,
    },
    FileLocation {
        file: String,
        start: [usize; 2],
        end: [usize; 2],
    },
    SynthesizedLocation {
        reason: String,
    },
    Seq {
        initial: Vec<i64>,
        updates: Vec<i64>,
    },
    Map {
        initial: Vec<(String, i64)>,
        updates: Vec<(String, i64)>,
        queries: Vec<String>,
    },
}
fn mult_result(result: Result<Multiplicity, MultiplicityError>) -> Value {
    match result {
        Ok(m) => json!({"value":m.symbol()}),
        Err(MultiplicityError::BorrowIsOrderedAccess) => {
            json!({"error":"ValueError","kind":"borrow"})
        }
        Err(MultiplicityError::UnknownToken(_)) => json!({"error":"ValueError","kind":"token"}),
    }
}
fn binary(
    a: &str,
    b: &str,
    op: impl FnOnce(Multiplicity, Multiplicity) -> Result<Multiplicity, MultiplicityError>,
) -> Value {
    mult_result(
        a.parse()
            .and_then(|left| b.parse().and_then(|right| op(left, right))),
    )
}
fn point(v: [usize; 2]) -> Position {
    Position {
        line: v[0],
        column: v[1],
    }
}
fn location_result(l: Location) -> Value {
    let (a, b) = (l.start(), l.end());
    json!({"start":[a.line,a.column],"end":[b.line,b.column]})
}
fn map_state(m: &PersistentMap<String, i64>, queries: &[String]) -> Value {
    json!({"items":m.keys().filter_map(|k|m.get(k).map(|v|(k,v))).collect::<Vec<_>>(),"len":m.len(),"queries":queries.iter().map(|k|m.get(k)).collect::<Vec<_>>()})
}
fn execute(request: Request) -> Result<Value, String> {
    Ok(match request {
        Request::BustleValues {
            schemas,
            checks,
            columns,
            expected,
        } => json!({
            "valid": checks.iter().map(|(v,k)|aeon_compiler::bustle_bank::valid_value(v,k,&schemas)).collect::<Vec<_>>(),
            "constants": aeon_compiler::bustle_bank::extract_constants(&columns,&expected),
        }),
        Request::PbeCandidate { request } => pbe_probe::run(*request),
        Request::RefinementExamples { request } => refinement_examples_probe::run(*request),
        Request::ContataRefinement { request } => contata_probe::run(request),
        Request::VcDisplay { request } => vc_display_probe::run(request),
        Request::ModuleLink { request } => compilation_probe::run_link(request),
        Request::Compilation { request } => compilation_probe::run(request),
        Request::Assessment { request } => assessment_probe::run(request),
        Request::VerificationDriver { request } => verification_driver_probe::run(request),
        Request::ProviderHoist { request } => provider_probe::run(request),
        Request::Decorators { request } => decorator_probe::run(request),
        Request::DesugarProofs { request } => desugar_proofs_probe::run(request),
        Request::DesugarTypes { request } => desugar_types_probe::run(request),
        Request::Ownership { request } => ownership_probe::run(request)?,
        Request::RefinementExec { request } => refinement_exec_probe::run(request),
        Request::Runtime { request } => runtime_probe::run(request),
        Request::LlvmCpu { request } => llvm_cpu_probe::run(request),
        Request::LlvmRange {
            predicate,
            binder,
            bits,
        } => {
            json!(
                aeon_compiler::llvm_cpu::integer_refinement_bounds(&predicate, &binder, bits)
                    .map(|(lo, hi)| [lo.to_string(), hi.to_string()])
            )
        }
        Request::SmtPrepare { request } => smt_prepare_probe::run(request),
        Request::Subtyping { request } => subtyping_probe::run(request),
        Request::CoreTyping { request } => core_typing_probe::run(request),
        Request::Lowering { request } => lowering_probe::run(request),
        Request::ElaborateTerm { request } => elaborate_term_probe::run(request),
        Request::Inference { request } => {
            inference_probe::run(request).unwrap_or_else(|e| json!({"probe_error":e}))
        }
        Request::Desugar { request } => {
            desugar_probe::run(request).unwrap_or_else(|e| json!({"probe_error":e}))
        }
        Request::DesugarHelpers { request } => desugar_helpers_probe::run(request),
        Request::InductivePipeline { steps } => inductive_probe::run(steps),
        Request::ImportInterfaces { request } => interfaces_probe::run(request)?,
        Request::ResolveNames { request } => name_resolution_probe::run(request),
        Request::SourceSession { request } => module_probe::run(request),
        Request::DependencyOrder {
            roots,
            dependencies,
        } => module_probe::order(roots, dependencies),
        Request::SurfaceOps { request } => request.run(),
        Request::BindContext {
            domain,
            entries,
            source,
        } => context_bind_probe::run(&domain, entries, &source)?,
        Request::BindingContext { steps } => context_probe::run(steps)?,
        Request::ProofLayout { source } => {
            json!({"value":aeon_compiler::proof_layout::expand(&source)})
        }
        Request::ParseSurfaceAst {
            source,
            domain,
            bind,
            incoming,
            expand_classes,
        } => {
            use aeon_compiler::surface_parser::SurfaceStart;
            use aeon_compiler::surface_transform::{
                SurfaceError, parse_expression, parse_program, parse_type,
            };
            let mut fresh = FreshCounter::default();
            let start = match domain.as_deref().unwrap_or("program") {
                "program" => SurfaceStart::Program,
                "expression" => SurfaceStart::Expression,
                "type" => SurfaceStart::Type,
                _ => return Err("unknown surface start".into()),
            };
            use aeon_compiler::surface_bind::{self, Renamings};
            let scope = Renamings::from_entries(incoming.unwrap_or_default());
            let mut bind_result = None;
            let mut class_result = None;
            let result = match start {
                SurfaceStart::Program => parse_program(&source, "test.ae", &mut fresh).map(|p| {
                    if expand_classes.unwrap_or(false) {
                        use aeon_compiler::typeclasses::{self,Registry};
                        use aeon_compiler::surface_bind::ProgramBindError;
                        let mut registry=Registry::default();
                        let before = fresh.count().clone();
                        let result=if bind.unwrap_or(false){
                            surface_bind::bind_program(&p,&scope,&mut registry,&mut fresh)
                        }else{
                            typeclasses::expand_typeclasses(&p,&mut registry,&mut fresh).map_err(ProgramBindError::TypeClass)
                        };
                        class_result=Some(match result {
                            Ok(p) => {
                                let mut value=json!({"ast":p,"registry":registry});
                                if bind.unwrap_or(false) {value["aliases"]=json!(name_graph::encode(&p,&before,fresh.count()));}
                                value
                            },
                            Err(ProgramBindError::TypeClass(e))=>json!({"semantic":{"category":"TypeClassError","cause":null,"message":e.message,"loc":e.loc},"registry":registry}),
                            Err(ProgramBindError::Binding(_))=>json!({"binding_error":"AssertionError","registry":registry}),
                        });
                    } else if bind.unwrap_or(false) {
                        let before = fresh.count().clone();
                        bind_result = Some(surface_bind::bind_expanded_program(&p, &scope, &mut fresh).map(|p| {
                            json!({"ast":p,"aliases":name_graph::encode(&p,&before,fresh.count())})
                        }));
                    }
                    json!(p)
                }),
                SurfaceStart::Expression => {
                    parse_expression(&source, "test.ae", &mut fresh).map(|p| {
                        if bind.unwrap_or(false) {
                            let before = fresh.count().clone();
                        bind_result = Some(surface_bind::bind_term(&p, &scope, &mut fresh).map(|p| {
                            json!({"ast":p,"aliases":name_graph::encode(&p,&before,fresh.count())})
                        }));
                        }
                        json!(p)
                    })
                }
                SurfaceStart::Type => parse_type(&source, "test.ae", &mut fresh).map(|p| {
                    if bind.unwrap_or(false) {
                        let before = fresh.count().clone();
                        bind_result = Some(surface_bind::bind_type(&p, &scope, &mut fresh).map(|p| {
                            json!({"ast":p,"aliases":name_graph::encode(&p,&before,fresh.count())})
                        }));
                    }
                    json!(p)
                }),
            };
            // The test seam exposes allocation count without mutating production state.
            let count = fresh.count().to_string();
            match result {
                Ok(_) if class_result.is_some() => {
                    let mut value = class_result.expect("class result");
                    value["fresh"] = json!(count);
                    value
                }
                Ok(p) => match bind_result {
                    Some(Ok(mut bound)) => {
                        bound["fresh"] = json!(count);
                        bound
                    }
                    Some(Err(_)) => json!({"binding_error":"AssertionError","fresh":count}),
                    None => json!({"ast":p,"fresh":count}),
                },
                Err(SurfaceError::Semantic(e)) => json!({"semantic":e,"fresh":count}),
                Err(SurfaceError::Syntax(error)) => {
                    let diagnostic = aeon_compiler::surface_parser::syntax_diagnostic_for(
                        &error, &source, "test.ae", start,
                    );
                    let rendered = diagnostic.as_ref().map(|d| d.render());
                    json!({"syntax":{"error":error,"diagnostic":diagnostic,"rendered":rendered}})
                }
            }
        }
        Request::ParseSurface { source } => {
            match aeon_compiler::surface_parser::parse_program(&source) {
                Ok(tree) => json!({"value":tree.entries()}),
                Err(error) => {
                    let diagnostic = aeon_compiler::surface_parser::syntax_diagnostic(
                        &error, &source, "test.ae",
                    );
                    let rendered = diagnostic.as_ref().map(|d| d.render());
                    json!({"error":error,"diagnostic":diagnostic,"rendered":rendered})
                }
            }
        }
        Request::ParseCore {
            domain,
            source,
            bind,
            incoming,
        } => {
            use aeon_compiler::{core_bind, core_parser, surface_bind::Renamings};
            let scope = Renamings::from_entries(incoming.unwrap_or_default());
            let mut fresh = FreshCounter::default();
            let bind = bind.unwrap_or(false);
            match domain.as_str() {
                "term" => core_parser::parse_term(&source).map(|ast| {
                    if bind {
                        let result = core_bind::bind_term(&ast, &scope, &mut fresh);
                        match result {
                            Ok(value) => json!({"ast":value,"fresh":fresh.count().to_string()}),
                            Err(_) => json!({"binding_error":"AssertionError","fresh":fresh.count().to_string()}),
                        }
                    } else { json!({"ast":ast}) }
                }).unwrap_or_else(|e| json!({"error":e})),
                "type" => core_parser::parse_type(&source).map(|ast| {
                    if bind {
                        let result = core_bind::bind_type(&ast, &scope, &mut fresh);
                        match result {
                            Ok(value) => json!({"ast":value,"fresh":fresh.count().to_string()}),
                            Err(_) => json!({"binding_error":"AssertionError","fresh":fresh.count().to_string()}),
                        }
                    } else { json!({"ast":ast}) }
                }).unwrap_or_else(|e| json!({"error":e})),
                _ => return Err("Unknown parser domain".into()),
            }
        }
        Request::Ast { request } => request.run(),
        Request::Parse { token } => mult_result(token.parse()),
        Request::Add { a, b } => binary(&a, &b, Multiplicity::combine_usage),
        Request::Mul { a, b } => binary(&a, &b, Multiplicity::scale_usage),
        Request::Scripts { text } => json!({"super":superscript(&text),"sub":subscript(&text)}),
        Request::Name {
            text,
            id,
            other_text,
            other_id,
        } => {
            let a = Name::new(&text, id.parse::<BigInt>().map_err(|e| e.to_string())?);
            let b = Name::new(
                &other_text,
                other_id.parse::<BigInt>().map_err(|e| e.to_string())?,
            );
            json!({"str":a.to_string(),"pretty":a.pretty(),"eq":a==b,"lt":a.compare_id(&b).is_lt()})
        }
        Request::Kind {
            actual,
            expected,
            parameters,
        } => {
            let a = Kind::from(actual);
            let b = Kind::from(expected);
            let constructor = Kind::constructor_kind(parameters.into_iter().map(Kind::from));
            json!({"render":a.to_string(),"source":a.to_source(),"compatible":a.compatible_with(&b),"constructor":constructor.to_source()})
        }
        Request::Fresh { count } => {
            let mut counter = FreshCounter::default();
            json!(
                (0..count)
                    .map(|_| counter.fresh().to_string())
                    .collect::<Vec<_>>()
            )
        }
        Request::FileLocation { file, start, end } => location_result(Location::File {
            file,
            start: point(start),
            end: point(end),
        }),
        Request::SynthesizedLocation { reason } => {
            location_result(Location::Synthesized { reason })
        }
        Request::Seq { initial, updates } => {
            let mut seq: PersistentSequence<_> = initial.into_iter().collect();
            let original = seq.clone();
            for v in updates {
                seq = seq.append(v);
            }
            json!({"before":original.iter().collect::<Vec<_>>(),"after":seq.iter().collect::<Vec<_>>(),"len":seq.len()})
        }
        Request::Map {
            initial,
            updates,
            queries,
        } => {
            let mut map: PersistentMap<_, _> = initial.into_iter().collect();
            let original = map.clone();
            for (k, v) in updates {
                map = map.set(k, v);
            }
            json!({"before":map_state(&original,&queries),"after":map_state(&map,&queries)})
        }
    })
}
fn main() -> io::Result<()> {
    // Real packaged Math + Array imports exercise the recursively represented
    // definition spine. A debug build can exceed the platform main stack.
    // Keep an explicit bounded stack for this probe, not an unbounded retry.
    std::thread::Builder::new()
        .name("aeon-port-probe".into())
        .stack_size(64 * 1024 * 1024)
        .spawn(run_probe)?
        .join()
        .map_err(|_| io::Error::other("probe thread panicked"))?
}
fn run_probe() -> io::Result<()> {
    #[cfg(feature = "parity-probe")]
    let budget_mode = std::env::args().nth(1).map(|arg| match arg.as_str() {
        "--parity-semantic" => true,
        "--parity-wall" => false,
        _ => panic!("unknown parity probe option: {arg}"),
    });
    let stdin = io::stdin();
    let mut output = io::stdout().lock();
    for line in stdin.lock().lines() {
        let line = line?;
        #[cfg(feature = "parity-probe")]
        if let Some(semantic) = budget_mode {
            aeon_compiler::search_abduction::parity_probe::begin(semantic);
            verification_driver_probe::set_semantic_probe(semantic);
        }
        #[cfg(feature = "parity-probe")]
        let started = budget_mode.map(|_| std::time::Instant::now());
        let response = match serde_json::from_str::<Request>(&line) {
            Ok(request) => execute(request).unwrap_or_else(|e| json!({"probe_error":e})),
            Err(e) => json!({"probe_error":e.to_string()}),
        };
        #[cfg(feature = "parity-probe")]
        let response = if budget_mode.is_some() {
            verification_driver_probe::set_semantic_probe(false);
            let elapsed_ms = started
                .expect("explicit probe mode")
                .elapsed()
                .as_secs_f64()
                * 1000.0;
            json!({"result": response, "elapsed_ms": elapsed_ms, "budget_events": aeon_compiler::search_abduction::parity_probe::finish()})
        } else {
            response
        };
        serde_json::to_writer(&mut output, &response)?;
        writeln!(output)?;
    }
    Ok(())
}
