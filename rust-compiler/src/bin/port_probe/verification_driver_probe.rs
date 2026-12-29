use super::core_typing_probe::Entry;
use aeon_compiler::{
    ast::{Liquid, Term, Type},
    core_typing::TypingContext,
    inductives::ConstructorRegistry,
    name::FreshCounter,
    refinement_warnings::{
        classify_refinement, collect_decidability_warnings, collect_false_parameter_warnings,
    },
    smt_solver::Verdict,
    verification_driver::{CheckOptions, CheckedCore, Diagnostic},
};
use serde::Deserialize;
use serde_json::{Value, json};
#[derive(Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum Request {
    ProofHoles {
        term: Term,
    },
    ProofJudgments {
        term: Term,
        expected: Type,
        entries: Vec<Entry>,
    },
    ExplicitTactics {
        expected: Type,
        entries: Vec<Entry>,
        steps: Vec<String>,
    },
    Check {
        term: Term,
        expected: Type,
        entries: Vec<Entry>,
        strict: bool,
        source_path: Option<String>,
    },
    Scan {
        term: Term,
        source_path: Option<String>,
    },
    Classify {
        refinement: Liquid,
    },
}
pub fn diagnostic(d: &Diagnostic) -> Value {
    match d {
        Diagnostic::Core { error, location } => json!({"error":error,"loc":location}),
        Diagnostic::Refinement {
            location, verdict, ..
        } => {
            json!({"error":match verdict{Verdict::Invalid{..}=>"LiquidTypeCheckingFailedRelation",Verdict::Unknown{..}=>"Unknown",Verdict::Unsupported{..}=>"Unsupported",Verdict::Valid=>"UnexpectedValid"},"loc":location})
        }
        Diagnostic::Ownership { diagnostic } => json!({"ownership":diagnostic}),
        Diagnostic::Unverified { location, reason } => {
            json!({"error":"Unverified","loc":location,"reason":reason})
        }
        Diagnostic::Undecidable { warning } => {
            json!({"error":"UndecidableRefinementError","loc":warning.location,"construct":warning.construct,"message":warning.message})
        }
    }
}
pub fn report(report: &CheckedCore) -> Value {
    let diagnostics: Vec<_> = report.diagnostics.iter().map(diagnostic).collect();
    json!({"stage":"checked_core","accepted":report.accepted(),"diagnostics":diagnostics,"false_parameter_warnings":report.false_parameter_warnings,"decidability_warnings":report.decidability_warnings,"output":"","deferred":[]})
}
pub fn run(req: Request) -> Value {
    use aeon_compiler::theorem_completion::{get_holes, identify_holes, run_explicit_tactics};
    match req {
        Request::ProofHoles { term } => match get_holes(&term) {
            Ok(holes) => json!({"holes": holes}),
            Err(e) => json!({"error":format!("{e:?}")}),
        },
        Request::ProofJudgments {
            term,
            expected,
            entries,
        } => {
            use aeon_compiler::bindings::BinderData;
            let ctx = TypingContext::new(entries.into_iter().map(Entry::binder).collect());
            match identify_holes(
                &ctx,
                &term,
                &expected,
                &mut FreshCounter::default(),
                &ConstructorRegistry::default(),
                1000,
            ) {
                Ok(js) => {
                    let mut js: Vec<_> = js.into_iter().collect();
                    js.sort_by(|(a, _), (b, _)| {
                        a.pretty().cmp(b.pretty()).then_with(|| a.id().cmp(b.id()))
                    });
                    json!({"judgments": js.into_iter().map(|(n,j)|json!({"name":n,"expected":j.expected,"concrete":j.context.concrete_vars(),"typevars":j.context.typevars(),"refinements":j.context.scope.entries().iter().filter_map(|b|if let BinderData::Refinement(t)=b.data(){Some((b.name().value(),t))}else{None}).collect::<Vec<_>>(), "reflected":j.context.scope.entries().iter().filter_map(|b|if let BinderData::Reflected{ty,params,body}=b.data(){Some((b.name().value(),ty,params.iter().map(|p|p.value()).collect::<Vec<_>>(),body))}else{None}).collect::<Vec<_>>() })).collect::<Vec<_>>()})
                }
                Err(e) => json!({"error":format!("{e:?}")}),
            }
        }
        Request::ExplicitTactics {
            expected,
            entries,
            steps,
        } => {
            let ctx = TypingContext::new(entries.into_iter().map(Entry::binder).collect());
            match run_explicit_tactics(
                &ctx,
                &expected,
                &steps,
                &mut FreshCounter::default(),
                &ConstructorRegistry::default(),
                1000,
            ) {
                Ok(t) => json!({"candidate":t}),
                Err(e) => json!({"error":format!("{e:?}")}),
            }
        }
        Request::Check {
            term,
            expected,
            entries,
            strict,
            source_path,
        } => {
            let ctx = TypingContext::new(entries.into_iter().map(Entry::binder).collect());
            report(&CheckedCore::check(
                &ctx,
                &term,
                &expected,
                &mut FreshCounter::default(),
                &ConstructorRegistry::default(),
                CheckOptions {
                    timeout_ms: 1000,
                    source_path: source_path.as_deref(),
                    strict_decidable: strict,
                },
            ))
        }
        Request::Scan { term, source_path } => {
            json!({"decidability":collect_decidability_warnings(&term,source_path.as_deref()).map_err(|e|format!("{e:?}")),"false_parameters":collect_false_parameter_warnings(&term,source_path.as_deref()).map_err(|e|format!("{e:?}"))})
        }
        Request::Classify { refinement } => {
            json!(classify_refinement(&refinement).map_err(|e| format!("{e:?}")))
        }
    }
}
