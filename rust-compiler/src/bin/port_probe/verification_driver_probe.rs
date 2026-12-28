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
pub fn report(report: &CheckedCore) -> Value {
    let diagnostics:Vec<_>=report.diagnostics.iter().map(|d|match d{
        Diagnostic::Core{error,location}=>json!({"error":error,"loc":location}),
        Diagnostic::Refinement{location,verdict,..}=>json!({"error":match verdict{Verdict::Invalid{..}=>"LiquidTypeCheckingFailedRelation",Verdict::Unknown{..}=>"Unknown",Verdict::Unsupported{..}=>"Unsupported",Verdict::Valid=>"UnexpectedValid"},"loc":location}),
        Diagnostic::Ownership{diagnostic}=>json!({"ownership":diagnostic}),
        Diagnostic::Unverified{location,reason}=>json!({"error":"Unverified","loc":location,"reason":reason}),
        Diagnostic::Undecidable{warning}=>json!({"error":"UndecidableRefinementError","loc":warning.location,"construct":warning.construct,"message":warning.message}),
    }).collect();
    json!({"stage":"checked_core","accepted":report.accepted(),"diagnostics":diagnostics,"false_parameter_warnings":report.false_parameter_warnings,"decidability_warnings":report.decidability_warnings,"output":"","deferred":[]})
}
pub fn run(req: Request) -> Value {
    match req {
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
