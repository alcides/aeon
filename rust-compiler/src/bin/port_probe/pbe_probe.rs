use aeon_compiler::{
    ast::{Term, Type, TypeNode, default_location},
    compilation::{CompilationSession, CompileOptions},
    decorators::GroundValue,
    module_resolution::{CompilationOptions, SourceSession, package_libraries_dir},
    pbe_candidate::PbeCandidateSession,
    property_sampling::PropertyPlan,
    refinement_examples::{ExampleOptions, OwnerExampleRequest, adapt_owner_examples},
    synthesis_problem::{hole_specs, without_main_placeholder},
};
use serde::Deserialize;
use serde_json::{Value, json};
use std::{
    path::PathBuf,
    time::{Duration, Instant},
};
#[derive(Deserialize)]
struct Raw {
    term: Term,
    inputs: Vec<GroundValue>,
    #[serde(default)]
    arguments: Vec<GroundValue>,
}
#[derive(Deserialize)]
struct Bound {
    term: Term,
    inputs: Vec<GroundValue>,
    calls: Vec<Vec<GroundValue>>,
}
#[derive(Deserialize)]
pub struct Request {
    cwd: PathBuf,
    package: PathBuf,
    path: PathBuf,
    owner: String,
    budget_ms: u32,
    example_budget_ms: u32,
    #[serde(default)]
    seed: u32,
    #[serde(default)]
    candidates: Vec<Term>,
    #[serde(default)]
    raw: Vec<Raw>,
    #[serde(default)]
    bound: Vec<Bound>,
    #[serde(default)]
    bustle: Option<aeon_compiler::bustle_bank::SearchRequest>,
}
pub fn run(r: Request) -> Value {
    let mut s = CompilationSession::new(SourceSession::new(
        r.cwd,
        package_libraries_dir(&r.package),
        vec![],
        CompilationOptions::default(),
    ));
    let outcome = s.compile_file(
        &r.path,
        CompileOptions {
            is_main: true,
            is_main_hole: Some(false),
            ..Default::default()
        },
    );
    if !outcome.accepted() {
        return json!({"compile_errors":format!("{:?}",outcome.errors)});
    }
    let unit = outcome.unit.unwrap();
    let Ok(linked) = s.link_unit(&unit) else {
        return json!({"link_error":true});
    };
    let Ok(core) = without_main_placeholder(&linked.core) else {
        return json!({"missing_core":true});
    };
    let mut fresh = s.display_counter();
    let top = Type::new(TypeNode::Top, default_location());
    let Ok(sites) = hole_specs(
        &linked.context,
        &core,
        &top,
        &mut fresh,
        &unit.registry,
        2000,
    ) else {
        return json!({"missing_sites":true});
    };
    let Some(site) = sites.iter().find(|s| s.function.pretty() == r.owner) else {
        return json!({"missing_owner":true});
    };
    let plan = aeon_compiler::property_sampling::prepare(
        &linked.context,
        &core,
        &linked.metadata,
        &unit.registry,
        &fresh,
        2000,
    );
    let PropertyPlan::Ready { corpora } = &plan else {
        return json!({"property_plan":plan});
    };
    let entry = linked
        .metadata
        .get(&site.function)
        .cloned()
        .unwrap_or_default();
    let examples = match adapt_owner_examples(
        OwnerExampleRequest {
            context: &linked.context,
            program: &core,
            owner: &site.function,
            hole: Some(&site.name),
            entry: &entry,
            corpora,
            requires_examples: true,
            options: ExampleOptions {
                budget_ms: r.example_budget_ms,
                seed: r.seed,
                ..Default::default()
            },
        },
        &mut fresh,
        &unit.registry,
    ) {
        Ok(e) => e,
        Err(e) => return json!({"adapter_error":e}),
    };
    let deadline = Instant::now() + Duration::from_millis(r.budget_ms.into());
    let mut p = match PbeCandidateSession::new(
        &core,
        &linked.context,
        site,
        &linked.metadata,
        &examples,
        &plan,
        &unit.registry,
        deadline,
    ) {
        Ok(p) => p,
        Err(end) => return json!({"setup_error":end,"examples":examples}),
    };
    let raw = r
        .raw
        .iter()
        .map(|q| match p.probe(&q.term, &q.inputs, &q.arguments) {
            Ok(o) => json!(o),
            Err(e) => json!(e),
        })
        .collect::<Vec<_>>();
    let bound = r.bound.iter().map(|q| match p.bind_callable(&q.term,&q.inputs) {
        Ok(callable) => json!({"status":"bound","calls":q.calls.iter().map(|args| match p.call_bound(&callable,args) {
            Ok(o)=>json!(o),Err(e)=>json!(e)
        }).collect::<Vec<_>>()}),
        Err(e)=>json!(e)
    }).collect::<Vec<_>>();
    let candidates = r
        .candidates
        .iter()
        .map(|t| p.assess(t, &mut fresh))
        .collect::<Vec<_>>();
    let bustle = r.bustle.as_ref().map(|request| {
        match aeon_compiler::bustle_bank::search(&mut p, request, &mut fresh) {
            Ok(report) => json!(report),
            Err(end) => json!({"setup_error":end}),
        }
    });
    json!({"bustle":bustle,"status":"ok","examples":examples,"raw":raw,"bound":bound,"candidates":candidates,"bindings":p.evaluated_bindings(),"output":p.output()})
}
