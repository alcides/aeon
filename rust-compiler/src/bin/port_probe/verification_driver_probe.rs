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
pub struct SurroundingSketch {
    term: Term,
    target: aeon_compiler::name::Name,
    entries: Vec<Entry>,
}
#[derive(Deserialize)]
pub struct MemberPropertyRequest {
    selected: Vec<String>,
    fills: Vec<(String, aeon_compiler::ast::Literal)>,
}
#[derive(Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum Request {
    SynthesisScope {
        entries: Vec<Entry>,
        metadata: aeon_compiler::decorators::Metadata,
        mode: String,
    },
    SynthesisTypeclassPrepare {
        entries: Vec<Entry>,
        goal: Type,
        exclude: Vec<aeon_compiler::name::Name>,
        owner: Option<aeon_compiler::name::Name>,
        registry: ConstructorRegistry,
        expired: bool,
    },
    SynthesisTypeUniverse {
        entries: Vec<Entry>,
        goal: Type,
    },
    SynthesisTypeMatch {
        entries: Vec<Entry>,
        pattern: Type,
        actual: Type,
        parameters: aeon_compiler::synthesis_typeclasses::Parameters,
        bindings: aeon_compiler::synthesis_typeclasses::Arguments,
    },
    SynthesisDictionaryResolve {
        entries: Vec<Entry>,
        goal: Type,
        goals: Vec<Type>,
        given: Vec<aeon_compiler::name::Name>,
        exclude: Vec<aeon_compiler::name::Name>,
        registry: ConstructorRegistry,
        expired: bool,
    },

    SynthesisSourceProblem {
        cwd: std::path::PathBuf,
        package: std::path::PathBuf,
        path: std::path::PathBuf,
        lexical_only: bool,
        #[serde(default)]
        joint_models: Option<usize>,
        #[serde(default)]
        candidate: Option<Vec<Term>>,
    },
    SynthesisProblem {
        term: Term,
        expected: Type,
        entries: Vec<Entry>,
        metadata: aeon_compiler::decorators::Metadata,
        lexical_only: bool,
        #[serde(default)]
        joint_models: Option<usize>,
    },
    SearchSourceConstructors {
        cwd: std::path::PathBuf,
        package: std::path::PathBuf,
        path: std::path::PathBuf,
        #[serde(default)]
        eager: bool,
    },
    SearchLazyWalk {
        entries: Vec<Entry>,
        partial: aeon_compiler::search_worklist::Partial,
        policy: aeon_compiler::search_components::SkipPolicy,
        seed: aeon_compiler::ast::DecimalInt,
        max_depth: usize,
        eager: bool,
        #[serde(default)]
        prefer_closed: Option<bool>,
        #[serde(default)]
        initial_type: Option<Type>,
        #[serde(default)]
        first_index: Option<usize>,
        #[serde(default)]
        attempts: Option<usize>,
        #[serde(default)]
        registry: ConstructorRegistry,
    },
    SearchSourceJointRandom {
        cwd: std::path::PathBuf,
        package: std::path::PathBuf,
        path: std::path::PathBuf,
        seed: aeon_compiler::ast::DecimalInt,
        max_depth: usize,
        max_attempts: usize,
        limit: usize,
    },
    SearchCandidateStream {
        entries: Vec<Entry>,
        goal: Type,
        policy: aeon_compiler::search_components::SkipPolicy,
        seed: aeon_compiler::ast::DecimalInt,
        mode: String,
        max_depth: usize,
        limit: usize,
        max_expansions: Option<usize>,
        max_worklist: Option<usize>,
        max_attempts: Option<usize>,
        zero_budget: bool,
        sketch: Option<Term>,
        site: Option<aeon_compiler::name::Name>,
        #[serde(default)]
        registry: ConstructorRegistry,
    },
    SearchRecursiveFold {
        entries: Vec<Entry>,
        hole: aeon_compiler::search_worklist::TypedHole,
        policy: aeon_compiler::search_components::SkipPolicy,
        eager: bool,
        #[serde(default)]
        registry: ConstructorRegistry,
    },
    SearchRecursiveContext {
        entries: Vec<Entry>,
        program: Term,
        policy: aeon_compiler::search_components::SkipPolicy,
        names: Vec<aeon_compiler::name::Name>,
        #[serde(default)]
        direct: bool,
        #[serde(default)]
        registry: ConstructorRegistry,
    },
    SearchRecursiveSource {
        cwd: std::path::PathBuf,
        package: std::path::PathBuf,
        path: std::path::PathBuf,
    },
    SearchGuardTerms {
        entries: Vec<Entry>,
        atoms: Vec<Liquid>,
        guards: Vec<Liquid>,
        max_terms: Option<usize>,
        #[serde(default)]
        registry: ConstructorRegistry,
    },
    SearchGuardVocabulary {
        entries: Vec<Entry>,
        goal: Type,
        #[serde(default)]
        registry: ConstructorRegistry,
    },
    SearchWeakest {
        entries: Vec<Entry>,
        constraints: Vec<aeon_compiler::vcs::Constraint>,
        predicates: Vec<aeon_compiler::search_weakest::Predicate>,
        initial: Vec<aeon_compiler::horn_solver::Assignment>,
        max_checks: Option<usize>,
        timeout_ms: u32,
        #[serde(default)]
        registry: ConstructorRegistry,
    },
    SearchAbduction {
        entries: Vec<Entry>,
        branch: Term,
        goal: Type,
        qualifiers: Option<Vec<Liquid>>,
        timeout_ms: u32,
        max_checks: Option<usize>,
        #[serde(default)]
        registry: ConstructorRegistry,
    },
    SearchAbducedBranches {
        entries: Vec<Entry>,
        hole: aeon_compiler::search_worklist::TypedHole,
        policy: aeon_compiler::search_components::SkipPolicy,
        eager: bool,
        #[serde(default)]
        registry: ConstructorRegistry,
    },
    SearchLiteralCompletions {
        entries: Vec<Entry>,
        partial: aeon_compiler::search_worklist::Partial,
        #[serde(default)]
        registry: ConstructorRegistry,
    },
    SearchSourceOneStep {
        cwd: std::path::PathBuf,
        package: std::path::PathBuf,
        path: std::path::PathBuf,
        action: aeon_compiler::search_walk::OneStepAction,
    },
    SearchSourceWalk {
        cwd: std::path::PathBuf,
        package: std::path::PathBuf,
        path: std::path::PathBuf,
        seed: aeon_compiler::ast::DecimalInt,
        max_depth: usize,
        eager: bool,
        #[serde(default)]
        prefer_closed: Option<bool>,
    },
    SearchLibrary {
        entries: Vec<Entry>,
        goal: Type,
        #[serde(default)]
        logical: bool,
        policy: aeon_compiler::search_components::SkipPolicy,
        queries: Vec<Type>,
        #[serde(default)]
        registry: ConstructorRegistry,
    },
    SearchProductions {
        entries: Vec<Entry>,
        hole: aeon_compiler::search_worklist::TypedHole,
        policy: aeon_compiler::search_components::SkipPolicy,
        #[serde(default)]
        constructors_only: bool,
        #[serde(default)]
        eager: bool,
        #[serde(default)]
        forward: bool,
        #[serde(default)]
        registry: ConstructorRegistry,
    },
    SearchEqualities {
        predicates: Vec<Liquid>,
    },
    SearchExpand {
        entries: Vec<Entry>,
        partial: aeon_compiler::search_worklist::Partial,
        index: usize,
        replacement: Term,
        children: Vec<aeon_compiler::search_worklist::TypedHole>,
        #[serde(default)]
        actual_type: Option<Type>,
        #[serde(default)]
        eager: bool,
    },
    SearchTerminals {
        entries: Vec<Entry>,
        partial: aeon_compiler::search_worklist::Partial,
        index: usize,
    },
    PropertySourcePlan {
        cwd: std::path::PathBuf,
        package: std::path::PathBuf,
        path: std::path::PathBuf,
        timeout_ms: u32,
        #[serde(default)]
        backends: Option<Vec<aeon_compiler::property_sampling::InputBackend>>,
        #[serde(default)]
        member: Option<MemberPropertyRequest>,
    },
    PropertySamples {
        ty: Type,
        seed: aeon_compiler::ast::DecimalInt,
        count: usize,
        #[serde(default)]
        entries: Vec<Entry>,
    },
    CnfNormalize {
        term: Term,
        allowed: Vec<aeon_compiler::name::Name>,
        max_nodes: usize,
    },
    CnfProgram {
        term: Term,
        metadata: aeon_compiler::decorators::Metadata,
    },
    JointWitness {
        problem: aeon_compiler::synthesis_problem::SolverProblem,
        candidate: Vec<Term>,
        timeout_ms: u32,
    },
    LiteralModels {
        entries: Vec<Entry>,
        holes: Vec<aeon_compiler::literal_models::LiteralHole>,
        max_models: usize,
        #[serde(default)]
        registry: ConstructorRegistry,
    },
    LiteralFeasible {
        entries: Vec<Entry>,
        bindings: Vec<(aeon_compiler::name::Name, Type)>,
        predicates: Vec<Liquid>,
        #[serde(default)]
        registry: ConstructorRegistry,
    },
    LiteralSatisfies {
        term: Term,
        expected: Type,
    },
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
    TacticJudgments {
        term: Term,
        expected: Type,
        entries: Vec<Entry>,
        refined: bool,
    },
    TacticStep {
        term: Term,
        expected: Type,
        entries: Vec<Entry>,
        target: aeon_compiler::name::Name,
        step: String,
        guard: Option<SurroundingSketch>,
    },
    TacticFeasible {
        term: Term,
        expected: Type,
        entries: Vec<Entry>,
    },
    TacticRewrite {
        term: Term,
        target: aeon_compiler::name::Name,
        replacement: Option<Term>,
        expected: Option<Type>,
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
fn joint_error(e: aeon_compiler::synthesis_problem::ProblemError) -> Value {
    use aeon_compiler::synthesis_problem::ProblemError;
    match e {
        ProblemError::ResourceLimit => json!({"error":"ResourceLimit"}),
        ProblemError::Unsupported(reason) => {
            json!({"error":"SynthesisNotSuccessful","reason":reason})
        }
    }
}
// Selected only by the explicit test probe CLI. It changes no installed
// driver options and does not change the finite attempts/depth/seed.
#[cfg(feature = "parity-probe")]
thread_local! {
    static SEMANTIC_PROBE: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}
#[cfg(feature = "parity-probe")]
pub fn set_semantic_probe(semantic: bool) {
    SEMANTIC_PROBE.with(|v| v.set(semantic));
}
fn probe_safety_ceiling(original: u32) -> u32 {
    #[cfg(feature = "parity-probe")]
    if SEMANTIC_PROBE.with(|v| v.get()) {
        return 60_000;
    }
    original
}

pub fn run(req: Request) -> Value {
    use aeon_compiler::theorem_completion::{
        TacticSketch, collect_tactic_judgments, rewrite_focal, tactic_feasible, tactic_step,
        tactic_step_with_validator,
    };
    use aeon_compiler::theorem_completion::{get_holes, identify_holes, run_explicit_tactics};
    match req {
        Request::SynthesisScope {
            entries,
            metadata,
            mode,
        } => {
            use aeon_compiler::{
                bindings::BinderData,
                synthesis_scope::{
                    fitness_relevant_names, prepare_scope, shadow_fitness_helpers,
                    without_excluded_names,
                },
            };
            let context = TypingContext::new(entries.into_iter().map(Entry::binder).collect());
            let prepared = match mode.as_str() {
                "shadow" => shadow_fitness_helpers(&context, &metadata),
                "excluded" => without_excluded_names(&context),
                "both" => prepare_scope(&context, &metadata),
                _ => return json!({"error":"unknown scope mode"}),
            };
            let wire = |ctx: &TypingContext| {
                ctx.scope.entries().iter().map(|e| {
                    let data = match e.data() {
                        BinderData::Variable(ty) => json!({"category":"variable","ty":ty}),
                        BinderData::Uninterpreted(ty) => json!({"category":"uninterpreted","ty":ty}),
                        BinderData::Refinement(ty) => json!({"category":"refinement","ty":ty}),
                        BinderData::Reflected { ty, params, body } => json!({"category":"reflected","ty":ty,"params":params.iter().map(|n|n.value()).collect::<Vec<_>>(),"body":body}),
                        BinderData::TypeVariable(kind) => json!({"category":"type_variable","kind":kind}),
                        BinderData::TypeConstructor { args,rforalls,linear,arg_kinds,is_typeclass } => json!({"category":"constructor","args":args.iter().map(|n|n.value()).collect::<Vec<_>>(),"rforalls":rforalls.iter().map(|(n,t)|(n.value(),t)).collect::<Vec<_>>(),"linear":linear,"arg_kinds":arg_kinds,"is_typeclass":is_typeclass}),
                    };
                    json!({"name":e.name().value(),"data":data})
                }).collect::<Vec<_>>()
            };
            json!({"hidden":fitness_relevant_names(&metadata),"original":wire(&context),"prepared":wire(&prepared),"concrete":prepared.concrete_vars(),"vars":prepared.vars()})
        }
        Request::SynthesisTypeclassPrepare {
            entries,
            goal,
            exclude,
            owner,
            registry,
            expired,
        } => {
            use aeon_compiler::{
                ast::{CoreValue, TermNode, default_location},
                synthesis_typeclasses::{
                    PreparationOptions, prepare_typeclass_components, simplify_boolean_conditionals,
                },
            };
            let context = TypingContext::new(entries.into_iter().map(Entry::binder).collect());
            let mut fresh = FreshCounter::default();
            let prepared = match prepare_typeclass_components(
                &context,
                &goal,
                &registry,
                &mut fresh,
                PreparationOptions {
                    exclude: &exclude.into_iter().collect(),
                    owner: owner.as_ref(),
                    deadline: expired.then(std::time::Instant::now),
                    timeout_ms: 5000,
                },
            ) {
                Ok(value) => value,
                Err(error) => return json!({"error":error}),
            };
            let mut expanded = vec![];
            let mut simplified = vec![];
            for (name, _, _) in &prepared.definitions {
                let variable = Term::new(TermNode::Var { name: name.clone() }, default_location());
                let hole = Term::new(TermNode::Hole { name: name.clone() }, default_location());
                let combined = Term::new(
                    TermNode::Application {
                        fun: variable.clone(),
                        arg: hole.clone(),
                    },
                    default_location(),
                );
                let shadow = Term::new(
                    TermNode::Abstraction {
                        var_name: name.clone(),
                        body: variable.clone(),
                    },
                    default_location(),
                );
                let boolean = |value| {
                    Term::new(
                        TermNode::Literal {
                            literal: CoreValue::Bool(value),
                            ty: Type::builtin("Bool"),
                        },
                        default_location(),
                    )
                };
                let identity = Term::new(
                    TermNode::If {
                        cond: variable.clone(),
                        then: boolean(true),
                        otherwise: boolean(false),
                    },
                    default_location(),
                );
                let reversed = Term::new(
                    TermNode::If {
                        cond: variable.clone(),
                        then: boolean(false),
                        otherwise: boolean(true),
                    },
                    default_location(),
                );
                let refinement = Term::new(
                    TermNode::RefinementApplication {
                        body: identity.clone(),
                        refinement: identity.clone(),
                    },
                    default_location(),
                );
                for term in [identity, reversed, refinement] {
                    match prepared
                        .expand(&term)
                        .and_then(|term| simplify_boolean_conditionals(&term))
                    {
                        Ok(term) => simplified.push(term),
                        Err(error) => return json!({"error":error}),
                    }
                }
                for term in [variable, hole, combined, shadow] {
                    match prepared.expand(&term) {
                        Ok(term) => expanded.push(term),
                        Err(error) => return json!({"error":error}),
                    }
                }
            }
            json!({"definitions":prepared.definitions,"vars":prepared.context.concrete_vars(),"expanded":expanded,"simplified":simplified,"fresh":fresh.count().to_string()})
        }
        Request::SynthesisTypeUniverse { entries, goal } => {
            let ctx = TypingContext::new(entries.into_iter().map(Entry::binder).collect());
            match aeon_compiler::synthesis_typeclasses::type_universe(&ctx, &goal) {
                Ok(types) => json!({"types": types}),
                Err(error) => json!({"error": error}),
            }
        }
        Request::SynthesisTypeMatch {
            entries,
            pattern,
            actual,
            parameters,
            mut bindings,
        } => {
            let ctx = TypingContext::new(entries.into_iter().map(Entry::binder).collect());
            match aeon_compiler::synthesis_typeclasses::match_types(
                &ctx,
                &pattern,
                &actual,
                &parameters,
                &mut bindings,
            ) {
                Ok(matched) => json!({"matched":matched,"bindings":bindings}),
                Err(error) => json!({"error": error}),
            }
        }
        Request::SynthesisDictionaryResolve {
            entries,
            goal,
            goals,
            given,
            exclude,
            registry,
            expired,
        } => {
            let ctx = TypingContext::new(entries.into_iter().map(Entry::binder).collect());
            let mut fresh = FreshCounter::default();
            let universe = match aeon_compiler::synthesis_typeclasses::type_universe(&ctx, &goal) {
                Ok(types) => types,
                Err(error) => return json!({"error":error}),
            };
            let mut resolver = aeon_compiler::synthesis_typeclasses::DictionaryResolver::new(
                &ctx,
                &universe,
                &registry,
                given.into_iter().collect(),
                &exclude.into_iter().collect(),
                expired.then(std::time::Instant::now),
                5000,
            );
            let mut terms = vec![];
            for goal in &goals {
                match resolver.resolve(goal, &mut fresh) {
                    Ok(term) => terms.push(term),
                    Err(error) => return json!({"error":error}),
                }
            }
            json!({"terms":terms,"fresh":fresh.count().to_string()})
        }
        Request::SynthesisSourceProblem {
            cwd,
            package,
            path,
            lexical_only,
            joint_models,
            candidate,
        } => {
            use aeon_compiler::{
                compilation::{CompilationSession, CompileOptions},
                module_resolution::{CompilationOptions, SourceSession, package_libraries_dir},
                synthesis_problem::ProblemError,
            };
            let mut session = CompilationSession::new(SourceSession::new(
                cwd,
                package_libraries_dir(&package),
                vec![],
                CompilationOptions::default(),
            ));
            let outcome = session.compile_file(
                &path,
                CompileOptions {
                    is_main: true,
                    is_main_hole: Some(false),
                    ..CompileOptions::default()
                },
            );
            if !outcome.accepted() {
                return json!({"error":"SourceRejected","reason":format!("{:?}",outcome.errors)});
            }
            let unit = outcome.unit.expect("accepted unit");
            if let Some(candidate) = candidate {
                return match session.synthesis_candidate(&unit, lexical_only, &candidate, 1000) {
                    Ok(check) => {
                        serde_json::to_value(check).expect("serializable joint candidate evidence")
                    }
                    Err(e) => joint_error(e),
                };
            }
            if let Some(max_models) = joint_models {
                return match session.synthesis_search(&unit, lexical_only, max_models, 1000) {
                    Ok(search) => serde_json::to_value(search).expect("serializable joint search"),
                    Err(e) => joint_error(e),
                };
            }
            match session.synthesis_problem(&unit, lexical_only, 1000) {
                Ok(problem) => json!({"problem":problem}),
                Err(ProblemError::ResourceLimit) => json!({"error":"ResourceLimit"}),
                Err(ProblemError::Unsupported(reason)) => {
                    json!({"error":"SynthesisNotSuccessful","reason":reason})
                }
            }
        }
        Request::SynthesisProblem {
            term,
            expected,
            entries,
            metadata,
            lexical_only,
            joint_models,
        } => {
            use aeon_compiler::synthesis_problem::{
                ProblemError, ProblemOptions, build_solver_problem, hole_specs,
            };
            let ctx = TypingContext::new(entries.into_iter().map(Entry::binder).collect());
            let mut fresh = FreshCounter::default();
            let registry = ConstructorRegistry::default();
            let result =
                hole_specs(&ctx, &term, &expected, &mut fresh, &registry, 1000).and_then(|holes| {
                    build_solver_problem(
                        &ctx,
                        &term,
                        &holes,
                        &metadata,
                        ProblemOptions {
                            lexical_only,
                            timeout_ms: 1000,
                        },
                        &mut fresh,
                        &registry,
                    )
                });
            match result {
                Ok(problem) => {
                    if let Some(max_models) = joint_models {
                        let result = aeon_compiler::synthesis_problem::checked_search(
                            &ctx,
                            &term,
                            &expected,
                            (problem, &metadata),
                            (max_models, 1000),
                            &mut fresh,
                            &registry,
                        );
                        serde_json::to_value(result).expect("serializable joint search")
                    } else {
                        json!({"problem":problem})
                    }
                }
                Err(ProblemError::ResourceLimit) => json!({"error":"ResourceLimit"}),
                Err(ProblemError::Unsupported(reason)) => {
                    json!({"error":"SynthesisNotSuccessful","reason":reason})
                }
            }
        }
        Request::SearchSourceConstructors {
            cwd,
            package,
            path,
            eager,
        } => {
            use aeon_compiler::{
                compilation::{CompilationSession, CompileOptions},
                module_resolution::{CompilationOptions, SourceSession, package_libraries_dir},
            };
            let mut session = CompilationSession::new(SourceSession::new(
                cwd,
                package_libraries_dir(&package),
                vec![],
                CompilationOptions::default(),
            ));
            let outcome = session.compile_file(
                &path,
                CompileOptions {
                    is_main: true,
                    is_main_hole: Some(false),
                    ..CompileOptions::default()
                },
            );
            if !outcome.accepted() {
                return json!({"error":"SourceRejected","reason":format!("{:?}",outcome.errors)});
            }
            match session.synthesis_constructor_sites(
                &outcome.unit.expect("accepted unit"),
                eager,
                1000,
            ) {
                Ok(sites) => json!({"sites":sites}),
                Err(error) => json!({"error":error}),
            }
        }
        Request::SearchLazyWalk {
            entries,
            partial,
            policy,
            seed,
            max_depth,
            eager,
            first_index,
            prefer_closed,
            initial_type,
            attempts,
            registry,
        } => {
            use aeon_compiler::search_walk::{LazyWalker, WalkError, WalkOptions};
            let ctx = TypingContext::new(entries.into_iter().map(Entry::binder).collect());
            let mut fresh = FreshCounter::default();
            let result = (|| -> Result<Value, WalkError> {
                let mut walker = LazyWalker::new(&seed.0)?;
                let options = WalkOptions {
                    max_depth,
                    eager,
                    timeout_ms: probe_safety_ceiling(5000),
                    ..Default::default()
                };
                let initial = initial_type
                    .as_ref()
                    .map(|ty| {
                        aeon_compiler::search_walk::initial_partial(
                            &ctx, ty, false, &mut fresh, &registry,
                        )
                    })
                    .transpose()?;
                let sample = |walker: &mut LazyWalker, fresh: &mut FreshCounter| {
                    if let Some(initial) = &initial {
                        walker.sample_initial(
                            &ctx,
                            initial,
                            &policy,
                            fresh,
                            &registry,
                            options,
                            prefer_closed,
                        )
                    } else if let Some(prefer_closed) = prefer_closed {
                        walker.sample_eager(
                            &ctx,
                            &partial,
                            &policy,
                            fresh,
                            &registry,
                            options,
                            prefer_closed,
                        )
                    } else {
                        walker.sample(&ctx, &partial, &policy, fresh, &registry, options)
                    }
                };
                let selected = if let Some(index) = first_index {
                    if prefer_closed.is_some() {
                        json!({"options": walker.eager_expansions(&ctx, &partial, index, &policy, &mut fresh, &registry, options)?})
                    } else {
                        json!({"selected":walker.first_expansion(&ctx, &partial, index, &policy, &mut fresh, &registry, options)?})
                    }
                } else if let Some(attempts) = attempts {
                    if attempts > 64 {
                        return Err(WalkError::ResourceLimit);
                    }
                    let mut reports = vec![];
                    for _ in 0..attempts {
                        reports.push(sample(&mut walker, &mut fresh)?);
                    }
                    json!({"reports":reports})
                } else {
                    json!({"report":sample(&mut walker, &mut fresh)?})
                };
                Ok(json!({"walk":selected,"random_witness":walker.random_witness().to_string()}))
            })();
            result.unwrap_or_else(|e| json!({"error":e}))
        }
        Request::SearchSourceJointRandom {
            cwd,
            package,
            path,
            seed,
            max_depth,
            max_attempts,
            limit,
        } => {
            use aeon_compiler::{
                compilation::{CompilationSession, CompileOptions},
                module_resolution::{CompilationOptions, SourceSession, package_libraries_dir},
                search_walk::WalkOptions,
            };
            let mut session = CompilationSession::new(SourceSession::new(
                cwd,
                package_libraries_dir(&package),
                vec![],
                CompilationOptions::default(),
            ));
            let outcome = session.compile_file(
                &path,
                CompileOptions {
                    is_main: true,
                    is_main_hole: Some(false),
                    ..CompileOptions::default()
                },
            );
            if !outcome.accepted() {
                return json!({"error":"SourceRejected","reason":format!("{:?}",outcome.errors)});
            }
            match session.synthesis_joint_random_proposals(
                &outcome.unit.expect("accepted unit"),
                &seed.0,
                WalkOptions {
                    max_depth,
                    timeout_ms: 10_000,
                    ..Default::default()
                },
                max_attempts,
                limit,
            ) {
                Ok(report) => json!(report),
                Err(error) => json!({"error":error}),
            }
        }
        Request::SearchCandidateStream {
            entries,
            goal,
            policy,
            seed,
            mode,
            max_depth,
            limit,
            max_expansions,
            max_worklist,
            max_attempts,
            zero_budget,
            sketch,
            site,
            registry,
        } => {
            use aeon_compiler::search_walk::{
                self, EnumerationOptions, EnumerativeStream, InputPull, LazyWalker, OneStepAction,
                OneStepInputStream, RandomStream, SketchCheck, TdInputMode, TdInputStream,
                WalkError, WalkOptions,
            };
            use std::{collections::HashMap, time::Duration};
            let ctx = TypingContext::new(entries.into_iter().map(Entry::binder).collect());
            let mut fresh = FreshCounter::default();
            let result = (|| -> Result<_, WalkError> {
                let mut walker = LazyWalker::new(&seed.0)?;
                let check = |term: &Term| {
                    search_walk::linked_feasible(
                        sketch.as_ref().expect("checked sketch present"),
                        &ctx,
                        &HashMap::from([(
                            site.as_ref().expect("checked site present").clone(),
                            term.clone(),
                        )]),
                    )
                };
                let gate: Option<&SketchCheck<'_>> = match (&sketch, &site) {
                    (Some(_), Some(_)) => Some(&check),
                    (None, None) => None,
                    _ => {
                        return Err(WalkError::Unsupported {
                            reason: "sketch requires exact site".into(),
                        });
                    }
                };
                if limit > 4096 {
                    return Err(WalkError::ResourceLimit);
                }
                if let Some(action) = mode
                    .strip_prefix("public:")
                    .and_then(OneStepAction::from_name)
                {
                    let result = search_walk::one_step_action(
                        &mut walker,
                        &ctx,
                        &goal,
                        &policy,
                        &mut fresh,
                        &registry,
                        action,
                        10_000,
                        gate,
                        &mut |candidate, fresh, registry, timeout_ms| {
                            Ok(aeon_compiler::verification_driver::CheckedCore::check(
                                &ctx,
                                candidate,
                                &goal,
                                fresh,
                                registry,
                                aeon_compiler::verification_driver::CheckOptions {
                                    timeout_ms,
                                    source_path: None,
                                    strict_decidable: false,
                                },
                            )
                            .accepted())
                        },
                    )?;
                    return Ok(
                        json!({"one_step": result, "random_witness": walker.random_witness().to_string()}),
                    );
                }
                if let Some(action) = OneStepAction::from_name(&mode) {
                    let mut stream = OneStepInputStream::new(
                        &mut walker,
                        &ctx,
                        &goal,
                        &policy,
                        &mut fresh,
                        &registry,
                        action,
                        EnumerationOptions {
                            max_depth,
                            max_expansions,
                            max_worklist,
                            budget: None,
                            timeout_ms: 10_000,
                        },
                    )?;
                    let mut pulls = vec![];
                    for _ in 0..limit {
                        match stream.next_candidate(
                            &mut walker,
                            &ctx,
                            &policy,
                            &mut fresh,
                            &registry,
                            gate,
                        )? {
                            InputPull::Candidate(candidate) => pulls.push(candidate),
                            InputPull::End => break,
                        }
                    }
                    return Ok(
                        json!({"terms": pulls, "stopped": stream.end.is_some(), "random_witness": walker.random_witness().to_string(), "stats": null}),
                    );
                }
                let initial =
                    search_walk::initial_partial(&ctx, &goal, false, &mut fresh, &registry)?;
                let mut terms = vec![];
                let end;
                let mut stats = None;
                match mode.as_str() {
                    "tdsyn" | "tdsyn_enumerative" | "tdsyn_backward" | "tdsyn_random" => {
                        let mode = match mode.as_str() {
                            "tdsyn_backward" => TdInputMode::Backward,
                            "tdsyn_random" => TdInputMode::Random,
                            _ => TdInputMode::Both,
                        };
                        let mut stream = TdInputStream::new(
                            &ctx,
                            initial,
                            mode,
                            EnumerationOptions {
                                max_depth,
                                max_expansions: if mode == TdInputMode::Random {
                                    max_attempts
                                } else {
                                    max_expansions
                                },
                                max_worklist,
                                budget: None,
                                timeout_ms: 10_000,
                            },
                            gate,
                        )?;
                        let mut pulls = vec![];
                        for _ in 0..limit {
                            match stream.next_candidate(
                                &mut walker,
                                &ctx,
                                &policy,
                                &mut fresh,
                                &registry,
                                gate,
                            )? {
                                InputPull::Candidate(candidate) => pulls.push(candidate),
                                InputPull::End => break,
                            }
                        }
                        return Ok(
                            json!({"terms": pulls, "stopped": stream.end.is_some(), "random_witness": walker.random_witness().to_string(), "stats": null}),
                        );
                    }
                    "enumerative" => {
                        let mut stream = EnumerativeStream::new(
                            &ctx,
                            initial,
                            EnumerationOptions {
                                max_depth,
                                max_expansions,
                                max_worklist,
                                budget: zero_budget.then_some(Duration::ZERO),
                                timeout_ms: 10_000,
                            },
                            gate,
                        )?;
                        for _ in 0..limit {
                            let Some(term) = stream.next_candidate(
                                &mut walker,
                                &ctx,
                                &policy,
                                &mut fresh,
                                &registry,
                                gate,
                            )?
                            else {
                                break;
                            };
                            terms.push(term);
                        }
                        end = stream.end;
                        stats = Some(
                            json!({"expanded":stream.expanded(),"leaf_queries":stream.leaf_queries(),"model_rows":stream.model_rows()}),
                        );
                    }
                    "random" => {
                        let mut stream = RandomStream::new(
                            initial,
                            WalkOptions {
                                max_depth,
                                timeout_ms: 10_000,
                                ..Default::default()
                            },
                            max_attempts,
                        );
                        for _ in 0..limit {
                            let Some(term) = stream.next_candidate(
                                &mut walker,
                                &ctx,
                                &policy,
                                &mut fresh,
                                &registry,
                                gate,
                            )?
                            else {
                                break;
                            };
                            terms.push(term);
                        }
                        end = stream.end;
                    }
                    _ => {
                        return Err(WalkError::Unsupported {
                            reason: "unknown candidate stream".into(),
                        });
                    }
                }
                Ok(
                    json!({"terms":terms, "stopped": end.is_some(), "random_witness": walker.random_witness().to_string(), "stats":stats}),
                )
            })();
            result.unwrap_or_else(|error| json!({"error":error}))
        }
        Request::SearchRecursiveFold {
            entries,
            hole,
            policy,
            eager,
            registry,
        } => {
            use aeon_compiler::{
                search_components::LibraryCache, search_recursive::recursive_fold_candidates,
                search_walk::WalkError,
            };
            let ctx = TypingContext::new(entries.into_iter().map(Entry::binder).collect());
            let mut fresh = FreshCounter::default();
            let result = (|| -> Result<Value, WalkError> {
                let lib = LibraryCache::default().get(
                    &ctx,
                    &hole.hole.expected,
                    hole.hole.refinement_domain,
                    &policy,
                    &mut fresh,
                    &registry,
                )?;
                Ok(
                    json!({"folds":recursive_fold_candidates(&ctx,&lib,&hole,&policy,&mut fresh,&registry,eager,5000)?}),
                )
            })();
            result.unwrap_or_else(|e| json!({"error":e}))
        }
        Request::SearchRecursiveContext {
            entries,
            program,
            policy,
            names,
            direct,
            registry,
        } => {
            use aeon_compiler::search_recursive::{prepare_context, recursive_context};
            let ctx = TypingContext::new(entries.into_iter().map(Entry::binder).collect());
            let mut fresh = FreshCounter::default();
            let result = if direct {
                recursive_context(&ctx, &program, &policy.target, &mut fresh, &registry)
                    .map(|c| (c, policy))
            } else {
                prepare_context(&ctx, &program, &policy, &mut fresh, &registry)
            };
            match result {
                Ok((context, policy)) => {
                    json!({"bindings":names.iter().map(|n|(n,context.scope.type_of(n))).collect::<Vec<_>>(),"policy":policy})
                }
                Err(e) => json!({"error":e}),
            }
        }
        Request::SearchRecursiveSource { cwd, package, path } => {
            use aeon_compiler::{
                compilation::{CompilationSession, CompileOptions},
                module_resolution::{CompilationOptions, SourceSession, package_libraries_dir},
                search_components::SkipPolicy,
                search_recursive::prepare_context,
                search_walk::WalkError,
            };
            let mut session = CompilationSession::new(SourceSession::new(
                cwd,
                package_libraries_dir(&package),
                vec![],
                CompilationOptions::default(),
            ));
            let outcome = session.compile_file(
                &path,
                CompileOptions {
                    is_main: true,
                    is_main_hole: Some(false),
                    ..Default::default()
                },
            );
            if !outcome.accepted() {
                return json!({"error":"SourceRejected","reason":format!("{:?}",outcome.errors)});
            }
            let unit = outcome.unit.expect("accepted unit");
            let result = (|| -> Result<Value, WalkError> {
                let linked = session.link_unit(&unit).map_err(|e| format!("{e:?}"))?;
                let top = aeon_compiler::ast::Type::new(
                    aeon_compiler::ast::TypeNode::Top,
                    aeon_compiler::ast::default_location(),
                );
                let mut fresh = FreshCounter::default();
                let holes = aeon_compiler::synthesis_problem::hole_specs(
                    &linked.context,
                    &linked.core,
                    &top,
                    &mut fresh,
                    &unit.registry,
                    5000,
                )
                .map_err(|e| format!("{e:?}"))?;
                let mut sites = vec![];
                for spec in holes {
                    let policy = SkipPolicy {
                        target: spec.function.clone(),
                        recursion: linked
                            .metadata
                            .get(&spec.function)
                            .and_then(|m| m.recursion)
                            .unwrap_or(false),
                        unavailable: vec![],
                    };
                    let (context, policy) = prepare_context(
                        &spec.ctx,
                        &linked.core,
                        &policy,
                        &mut fresh,
                        &unit.registry,
                    )?;
                    sites.push(json!({"name":spec.name,"function":spec.function,"goal":spec.ty,"before":spec.ctx.scope.type_of(&spec.function),
                        "after":context.scope.type_of(&spec.function),"recursion":policy.recursion}));
                }
                Ok(json!({"sites":sites}))
            })();
            result.unwrap_or_else(|e| json!({"error":e}))
        }
        Request::SearchGuardTerms {
            entries,
            atoms,
            guards,
            max_terms,
            registry,
        } => {
            use aeon_compiler::search_guards::{bool_terms, compile_guard, conjunctions, realize};
            use aeon_compiler::search_walk::WalkError;
            let ctx = TypingContext::new(entries.into_iter().map(Entry::binder).collect());
            let result = (|| -> Result<Value, WalkError> {
                Ok(json!({"terms":bool_terms(&ctx,&atoms,max_terms)?,
                    "pairs":conjunctions(&ctx,&atoms,12,2,24)?,"triples":conjunctions(&ctx,&atoms,12,3,16)?,
                    "quads":conjunctions(&ctx,&atoms,12,4,12)?,
                    "realized":guards.iter().map(|g|realize(&ctx,g,&registry)).collect::<Result<Vec<_>,_>>()?,
                    "compiled":guards.iter().map(|g|compile_guard(&ctx,g,&registry)).collect::<Result<Vec<_>,_>>()?}))
            })();
            result.unwrap_or_else(|e| json!({"error":e}))
        }
        Request::SearchGuardVocabulary {
            entries,
            goal,
            registry,
        } => {
            use aeon_compiler::search_guards::vocabulary;
            use aeon_compiler::search_walk::WalkError;
            let ctx = TypingContext::new(entries.into_iter().map(Entry::binder).collect());
            let result = (|| -> Result<Value, WalkError> {
                Ok(
                    json!({"vocabulary":vocabulary(&ctx,&goal,&registry,false)?,"condition":vocabulary(&ctx,&goal,&registry,true)?}),
                )
            })();
            result.unwrap_or_else(|e| json!({"error":e}))
        }
        Request::SearchWeakest {
            entries,
            constraints,
            predicates,
            initial,
            max_checks,
            timeout_ms,
            registry,
        } => {
            let ctx = TypingContext::new(entries.into_iter().map(Entry::binder).collect());
            match aeon_compiler::search_weakest::weakest_assignments(
                Some(&ctx),
                &constraints,
                &predicates,
                &initial,
                &mut FreshCounter::default(),
                &registry,
                timeout_ms,
                max_checks,
            ) {
                Ok((solutions, stats)) => json!({"solutions":solutions,"stats":stats}),
                Err(error) => json!({"error":error}),
            }
        }
        Request::SearchAbduction {
            entries,
            branch,
            goal,
            qualifiers,
            timeout_ms,
            max_checks,
            registry,
        } => {
            let ctx = TypingContext::new(entries.into_iter().map(Entry::binder).collect());
            match aeon_compiler::search_abduction::abduce(
                &ctx,
                &branch,
                &goal,
                qualifiers.as_deref(),
                &mut FreshCounter::default(),
                &registry,
                timeout_ms,
                max_checks,
            ) {
                Ok(result) => json!({"abduction":result}),
                Err(error) => json!({"error":error}),
            }
        }
        Request::SearchAbducedBranches {
            entries,
            hole,
            policy,
            eager,
            registry,
        } => {
            use aeon_compiler::{
                search_abduction::abduced_if_candidates, search_components::LibraryCache,
                search_walk::WalkError,
            };
            let ctx = TypingContext::new(entries.into_iter().map(Entry::binder).collect());
            let mut fresh = FreshCounter::default();
            let result = (|| -> Result<Value, WalkError> {
                let lib = LibraryCache::default().get(
                    &ctx,
                    &hole.hole.expected,
                    hole.hole.refinement_domain,
                    &policy,
                    &mut fresh,
                    &registry,
                )?;
                Ok(
                    json!({"branches":abduced_if_candidates(&ctx,&lib,&hole,&policy,&mut fresh,&registry,eager,probe_safety_ceiling(5000))?}),
                )
            })();
            result.unwrap_or_else(|e| json!({"error":e}))
        }
        Request::SearchLiteralCompletions {
            entries,
            partial,
            registry,
        } => {
            let ctx = TypingContext::new(entries.into_iter().map(Entry::binder).collect());
            match aeon_compiler::search_walk::literal_completions(
                &ctx,
                &partial,
                &mut FreshCounter::default(),
                &registry,
                5000,
            ) {
                Ok(terms) => json!({"terms":terms}),
                Err(e) => json!({"error":e}),
            }
        }
        Request::SearchSourceOneStep {
            cwd,
            package,
            path,
            action,
        } => {
            use aeon_compiler::{
                compilation::{CompilationSession, CompileOptions},
                module_resolution::{CompilationOptions, SourceSession, package_libraries_dir},
            };
            let mut session = CompilationSession::new(SourceSession::new(
                cwd,
                package_libraries_dir(&package),
                vec![],
                CompilationOptions::default(),
            ));
            let outcome = session.compile_file(
                &path,
                CompileOptions {
                    is_main: true,
                    is_main_hole: Some(false),
                    ..CompileOptions::default()
                },
            );
            if !outcome.accepted() {
                return json!({"error":"SourceRejected","reason":format!("{:?}",outcome.errors)});
            }
            match session.synthesis_one_step_site(
                &outcome.unit.expect("accepted unit"),
                action,
                10_000,
            ) {
                Ok(site) => json!({"site":site}),
                Err(error) => json!({"error":error}),
            }
        }
        Request::SearchSourceWalk {
            cwd,
            package,
            path,
            seed,
            max_depth,
            eager,
            prefer_closed,
        } => {
            use aeon_compiler::{
                compilation::{CompilationSession, CompileOptions},
                module_resolution::{CompilationOptions, SourceSession, package_libraries_dir},
                search_walk::WalkOptions,
            };
            let mut session = CompilationSession::new(SourceSession::new(
                cwd,
                package_libraries_dir(&package),
                vec![],
                CompilationOptions::default(),
            ));
            let outcome = session.compile_file(
                &path,
                CompileOptions {
                    is_main: true,
                    is_main_hole: Some(false),
                    ..CompileOptions::default()
                },
            );
            if !outcome.accepted() {
                return json!({"error":"SourceRejected","reason":format!("{:?}",outcome.errors)});
            }
            match session.synthesis_walk_sites(
                &outcome.unit.expect("accepted unit"),
                &seed.0,
                WalkOptions {
                    max_depth,
                    eager,
                    timeout_ms: probe_safety_ceiling(5000),
                    ..Default::default()
                },
                prefer_closed,
            ) {
                Ok(sites) => json!({"sites":sites}),
                Err(error) => json!({"error":error}),
            }
        }
        Request::SearchLibrary {
            entries,
            goal,
            logical,
            policy,
            queries,
            registry,
        } => {
            use aeon_compiler::search_components::{LibraryCache, concrete_vars};
            let ctx = TypingContext::new(entries.into_iter().map(Entry::binder).collect());
            let mut fresh = FreshCounter::default();
            let mut cache = LibraryCache::default();
            let result = (|| -> Result<serde_json::Value, String> {
                let lib = cache.get(&ctx, &goal, logical, &policy, &mut fresh, &registry)?;
                let again = cache.get(&ctx, &goal, logical, &policy, &mut fresh, &registry)?;
                Ok(
                    json!({"library":&*lib,"reused":std::rc::Rc::ptr_eq(&lib,&again),"concrete":concrete_vars(&ctx,logical,&policy),
                    "queries":queries.iter().map(|q|json!({"returning":lib.returning(q),"accepting":lib.accepting(q),"matching":lib.matching(q)})).collect::<Vec<_>>() }),
                )
            })();
            result.unwrap_or_else(|error| json!({"error":error}))
        }
        Request::SearchProductions {
            entries,
            hole,
            policy,
            constructors_only,
            eager,
            forward,
            registry,
        } => {
            use aeon_compiler::search_components::{
                LibraryCache, application_candidate, close_candidate, concrete_vars,
                forward_candidate,
            };
            let ctx = TypingContext::new(entries.into_iter().map(Entry::binder).collect());
            let mut fresh = FreshCounter::default();
            let mut cache = LibraryCache::default();
            let result = (|| -> Result<serde_json::Value, String> {
                let logical = hole.hole.refinement_domain;
                let lib = cache.get(
                    &ctx,
                    &hole.hole.expected,
                    logical,
                    &policy,
                    &mut fresh,
                    &registry,
                )?;
                let mut close = vec![];
                let mut applications = vec![];
                let mut forwarded = vec![];
                for entry in lib.matching(&hole.hole.expected) {
                    if let Some(p) = close_candidate(
                        &ctx,
                        entry,
                        &hole,
                        constructors_only,
                        eager,
                        &mut fresh,
                        &registry,
                        1000,
                    )? {
                        close.push(p);
                    }
                }
                for entry in lib.returning(&hole.hole.expected) {
                    if let Some(p) = application_candidate(
                        &ctx,
                        entry,
                        &hole,
                        constructors_only,
                        eager,
                        &mut fresh,
                        &registry,
                        1000,
                    )? {
                        applications.push(p);
                    }
                }
                if forward && !constructors_only {
                    for v in concrete_vars(&ctx, logical, &policy) {
                        for entry in lib.accepting(&v.1) {
                            if let Some(p) = forward_candidate(
                                &ctx, entry, &v, &hole, eager, &mut fresh, &registry, 1000,
                            )? {
                                forwarded.push(p);
                            }
                        }
                    }
                }
                Ok(json!({"close":close,"applications":applications,"forward":forwarded}))
            })();
            result.unwrap_or_else(|error| json!({"error":error}))
        }
        Request::SearchEqualities { predicates } => {
            match aeon_compiler::search_worklist::conflicting_integer_equalities(&predicates) {
                Ok(conflict) => json!({"conflict":conflict}),
                Err(error) => json!({"error":error}),
            }
        }
        Request::SearchExpand {
            entries,
            partial,
            index,
            replacement,
            children,
            actual_type,
            eager,
        } => {
            use aeon_compiler::search_worklist::{candidate_feasible, expand, obligations};
            let ctx = TypingContext::new(entries.into_iter().map(Entry::binder).collect());
            let registry = ConstructorRegistry::default();
            let result = (|| -> Result<serde_json::Value, String> {
                let hole = partial.holes.get(index).ok_or("bad hole index")?;
                let mut fresh = FreshCounter::default();
                let o = obligations(
                    &ctx,
                    hole,
                    &replacement,
                    &children,
                    actual_type.as_ref(),
                    &mut fresh,
                    &registry,
                )?;
                let feasible = candidate_feasible(&ctx, &o, eager, &mut fresh, &registry, 1000)?;
                let mut value = json!({"obligations":o,"feasible":feasible});
                if feasible {
                    let nxt = expand(
                        &ctx,
                        &partial,
                        hole,
                        &replacement,
                        &children,
                        partial.depth + usize::from(!children.is_empty()),
                        &mut fresh,
                        &registry,
                    )?;
                    value["qtt_feasible"] = json!(nxt.qtt_feasible(&ctx)?);
                    value["partial"] = json!(nxt);
                }
                Ok(value)
            })();
            result.unwrap_or_else(|error| json!({"error":error}))
        }
        Request::SearchTerminals {
            entries,
            partial,
            index,
        } => {
            let ctx = TypingContext::new(entries.into_iter().map(Entry::binder).collect());
            let registry = ConstructorRegistry::default();
            let result = partial
                .holes
                .get(index)
                .ok_or("bad hole index".to_string())
                .and_then(|hole| {
                    aeon_compiler::search_worklist::closed_scalar_expansions(
                        &ctx,
                        &partial,
                        hole,
                        &mut FreshCounter::default(),
                        &registry,
                    )
                });
            match result {
                Ok(partials) => json!({"partials":partials}),
                Err(error) => json!({"error":error}),
            }
        }
        Request::PropertySourcePlan {
            cwd,
            package,
            path,
            timeout_ms,
            backends,
            member,
        } => {
            use aeon_compiler::{
                compilation::{CompilationSession, CompileOptions},
                module_resolution::{CompilationOptions, SourceSession, package_libraries_dir},
            };
            let mut session = CompilationSession::new(SourceSession::new(
                cwd,
                package_libraries_dir(&package),
                vec![],
                CompilationOptions::default(),
            ));
            let outcome = session.compile_file(
                &path,
                CompileOptions {
                    is_main: true,
                    is_main_hole: Some(false),
                    ..CompileOptions::default()
                },
            );
            if !outcome.accepted() {
                return json!({"error":"SourceRejected","reason":format!("{:?}",outcome.errors)});
            }
            if let Some(member) = member {
                use aeon_compiler::{
                    ast::{Literal, TermNode, default_location},
                    property_sampling::{TargetPropertyScope, prepare_for_targets},
                    search_worklist::substitute_holes_map,
                    synthesis_problem::raw_hole_targets,
                };
                use std::collections::{HashMap, HashSet};
                let unit = outcome.unit.expect("accepted unit");
                let Ok(linked) = session.link_unit(&unit) else {
                    return json!({"error":"link failed"});
                };
                let Ok(targets) = raw_hole_targets(&linked.core) else {
                    return json!({"error":"target inventory failed"});
                };
                let mut selected = HashSet::new();
                for name in member.selected {
                    let mut matches = targets.iter().filter(|(n, _)| n.pretty() == name);
                    let Some((n, _)) = matches.next() else {
                        return json!({"error":"missing selected owner"});
                    };
                    if matches.next().is_some() {
                        return json!({"error":"ambiguous selected owner"});
                    }
                    selected.insert(n.clone());
                }
                let originally_open = targets
                    .iter()
                    .map(|(n, _)| n.clone())
                    .collect::<HashSet<_>>();
                let mut sketch = linked.core.clone();
                for (hole, value) in member.fills {
                    let mut matching = targets
                        .iter()
                        .flat_map(|(_, hs)| hs)
                        .filter(|n| n.pretty() == hole);
                    let Some(name) = matching.next() else {
                        return json!({"error":"missing fill"});
                    };
                    if matching.any(|other| other != name) {
                        return json!({"error":"ambiguous fill"});
                    }
                    let ty = Type::builtin(match &value {
                        Literal::Bool(_) => "Bool",
                        Literal::Int(_) => "Int",
                        Literal::Float(_) => "Float",
                        Literal::String(_) => "String",
                        Literal::Unit => "Unit",
                    });
                    let replacement = Term::new(
                        TermNode::Literal {
                            literal: value.into(),
                            ty,
                        },
                        default_location(),
                    );
                    let Ok(next) = substitute_holes_map(
                        &sketch,
                        &HashMap::from([(name.clone(), replacement)]),
                    ) else {
                        return json!({"error":"fill substitution failed"});
                    };
                    sketch = next;
                }
                let plan = prepare_for_targets(
                    &linked.context,
                    &sketch,
                    &linked.metadata,
                    &unit.registry,
                    &session.display_counter(),
                    timeout_ms,
                    TargetPropertyScope {
                        selected: &selected,
                        originally_open: &originally_open,
                    },
                );
                return json!({"property_plan":plan});
            }
            match session.synthesis_property_plan_with_backends(
                &outcome.unit.expect("accepted unit"),
                timeout_ms,
                backends
                    .as_deref()
                    .unwrap_or(&[aeon_compiler::property_sampling::InputBackend::RandomSearch]),
            ) {
                Ok(plan) => json!({"property_plan":plan}),
                Err(error) => json!({"error":error}),
            }
        }
        Request::PropertySamples {
            ty,
            seed,
            count,
            entries,
        } => {
            let ctx = TypingContext::new(entries.into_iter().map(Entry::binder).collect());
            match aeon_compiler::property_sampling::scalar_samples(
                &ctx,
                &ty,
                &seed.0,
                count,
                &ConstructorRegistry::default(),
                &mut FreshCounter::default(),
                probe_safety_ceiling(1000),
            ) {
                Ok(samples) => json!({"status":"ready","samples":samples}),
                Err(e) => serde_json::to_value(e).expect("serializable property preparation error"),
            }
        }
        Request::CnfNormalize {
            term,
            allowed,
            max_nodes,
        } => {
            match aeon_compiler::bounded_cnf::normalize(
                &term,
                &allowed.into_iter().collect(),
                max_nodes,
            ) {
                Ok(clauses) => json!({"status":"passed","clauses":clauses}),
                Err(error) => serde_json::to_value(error).expect("serializable CNF error"),
            }
        }
        Request::CnfProgram { term, metadata } => {
            serde_json::to_value(aeon_compiler::bounded_cnf::check_program(&term, &metadata))
                .expect("serializable CNF check")
        }
        Request::JointWitness {
            problem,
            candidate,
            timeout_ms,
        } => serde_json::to_value(aeon_compiler::smt_solver::verify_joint_witness(
            &problem,
            &candidate,
            timeout_ms,
            &ConstructorRegistry::default(),
        ))
        .expect("serializable witness"),
        Request::LiteralModels {
            entries,
            holes,
            max_models,
            registry,
        } => {
            let ctx = TypingContext::new(entries.into_iter().map(Entry::binder).collect());
            let result = aeon_compiler::literal_models::solve_literals(
                &ctx,
                &holes,
                max_models,
                &mut FreshCounter::default(),
                &registry,
                500,
            )
            .unwrap_or_default();
            json!({"models": result})
        }
        Request::LiteralFeasible {
            entries,
            bindings,
            predicates,
            registry,
        } => {
            let ctx = TypingContext::new(entries.into_iter().map(Entry::binder).collect());
            json!({"feasible": aeon_compiler::literal_models::feasible(&ctx,&bindings,&predicates,&mut FreshCounter::default(),&registry,500)})
        }
        Request::LiteralSatisfies { term, expected } => {
            json!({"satisfies": aeon_compiler::literal_models::literal_satisfies(&term,&expected,&ConstructorRegistry::default())})
        }
        Request::TacticJudgments {
            term,
            expected,
            entries,
            refined,
        } => {
            use aeon_compiler::bindings::BinderData;
            let ctx = TypingContext::new(entries.into_iter().map(Entry::binder).collect());
            match collect_tactic_judgments(
                &ctx,
                &term,
                &expected,
                refined,
                &mut FreshCounter::default(),
                &ConstructorRegistry::default(),
                1000,
            ) {
                Ok(js) => {
                    let mut js: Vec<_> = js.into_iter().collect();
                    js.sort_by(|(a, _), (b, _)| {
                        a.pretty().cmp(b.pretty()).then_with(|| a.id().cmp(b.id()))
                    });
                    json!({"judgments":js.into_iter().map(|(n,j)|json!({"name":n,"expected":j.expected,"concrete":j.context.concrete_vars(),"typevars":j.context.typevars(),"refinements":j.context.scope.entries().iter().filter_map(|b|if let BinderData::Refinement(t)=b.data(){Some((b.name().value(),t))}else{None}).collect::<Vec<_>>(), "reflected":j.context.scope.entries().iter().filter_map(|b|if let BinderData::Reflected{ty,params,body}=b.data(){Some((b.name().value(),ty,params.iter().map(|p|p.value()).collect::<Vec<_>>(),body))}else{None}).collect::<Vec<_>>() })).collect::<Vec<_>>()})
                }
                Err(e) => {
                    json!({"error":match e {aeon_compiler::theorem_completion::ProofError::Unsupported(ref s) if s.contains("unsupported term shape")||s.contains("non-arrow type")=>"AssertionError",_=>"Unsupported"}})
                }
            }
        }
        Request::TacticStep {
            term,
            expected,
            entries,
            target,
            step,
            guard,
        } => {
            let ctx = TypingContext::new(entries.into_iter().map(Entry::binder).collect());
            let mut fresh = FreshCounter::default();
            let state = TacticSketch {
                term,
                goal: expected,
            };
            let registry = ConstructorRegistry::default();
            let result = if let Some(g) = guard {
                let full_context =
                    TypingContext::new(g.entries.into_iter().map(Entry::binder).collect());
                let feasible = |candidate: &Term| match aeon_compiler::core_liquid::substitute_term(
                    &g.term, candidate, &g.target,
                ) {
                    Ok(t) => {
                        matches!(aeon_compiler::linearity::check_linearity(&t,Some(&full_context)),Ok(ds) if ds.is_empty())
                    }
                    Err(_) => false,
                };
                tactic_step_with_validator(
                    &ctx, &state, &target, &step, &mut fresh, &registry, 1000, &feasible,
                )
            } else {
                tactic_step(&ctx, &state, &target, &step, &mut fresh, &registry, 1000)
            };
            match result {
                Ok(s) => json!({"state":s}),
                Err(e) => json!({"error":format!("{e:?}")}),
            }
        }
        Request::TacticFeasible {
            term,
            expected,
            entries,
        } => {
            let ctx = TypingContext::new(entries.into_iter().map(Entry::binder).collect());
            json!({"feasible":tactic_feasible(&ctx,&TacticSketch{term,goal:expected})})
        }
        Request::TacticRewrite {
            term,
            target,
            replacement,
            expected,
        } => match rewrite_focal(&term, &target, replacement.as_ref(), expected.as_ref()) {
            Ok(t) => json!({"term":t}),
            Err(e) => {
                json!({"error":match e {aeon_compiler::theorem_completion::ProofError::Unsupported(ref s) if s.contains("unsupported term shape")=>"AssertionError",_=>"Unsupported"}})
            }
        },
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
