use aeon_compiler::{
    ast::{Literal, Term, TermNode, Type, default_location},
    compilation::{CompilationSession, CompileOptions},
    contata_refinement::{
        self, Call, Edge, Fact, RefinementReport, RelIr, ScalarTraceEntry, TraceAccumulator,
    },
    module_resolution::{CompilationOptions, SourceSession, package_libraries_dir},
};
use serde::Deserialize;
use serde_json::{Value, json};
use std::{collections::HashMap, path::PathBuf};

#[derive(Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum Request {
    Accumulate {
        traces: Vec<Vec<ScalarTraceEntry>>,
    },
    VersionSpace {
        members: Vec<aeon_compiler::contata_version_space::MemberSig>,
        goal: aeon_compiler::contata_version_space::DslType,
        inputs: Vec<Literal>,
        options: aeon_compiler::contata_version_space::SpaceOptions,
        closure: bool,
        limit: usize,
        timeout_ms: u32,
    },
    CataBind {
        members: Vec<aeon_compiler::contata_version_space::MemberSig>,
        goal: aeon_compiler::contata_version_space::DslType,
        inputs: Vec<Literal>,
        options: aeon_compiler::contata_version_space::SpaceOptions,
        bindings: Vec<(aeon_compiler::name::Name, Type)>,
        actual_members: std::collections::BTreeMap<String, aeon_compiler::name::Name>,
        parameter: aeon_compiler::name::Name,
        limit: usize,
        timeout_ms: u32,
    },
    CataBoundGroup {
        cwd: PathBuf,
        package: PathBuf,
        path: PathBuf,
        members: Vec<String>,
        max_size: usize,
        timeout_ms: u32,
    },
    CataDenote {
        members: Vec<aeon_compiler::contata_version_space::MemberSig>,
        goal: aeon_compiler::contata_version_space::DslType,
        inputs: Vec<Literal>,
        options: aeon_compiler::contata_version_space::SpaceOptions,
        limit: usize,
        timeout_ms: u32,
    },
    CataSearch {
        members: Vec<aeon_compiler::contata_version_space::MemberSig>,
        examples: Vec<(String, Literal, Literal)>,
        max_size: usize,
        merge_observations: bool,
        reject_first: usize,
        timeout_ms: u32,
    },
    Solve {
        spec: Vec<Fact>,
        observed: Vec<Fact>,
        symbolic: Vec<Edge>,
        members: Vec<String>,
        relational: Vec<RelIr>,
        timeout_ms: u32,
        #[serde(default)]
        rlimit: Option<u32>,
        #[serde(default)]
        detail: bool,
    },
    MemberFitness {
        cwd: PathBuf,
        package: PathBuf,
        path: PathBuf,
        owner: String,
        sibling_fills: Vec<(String, Literal)>,
        candidates: Vec<Literal>,
        #[serde(default)]
        adapter_budget_ms: Option<u32>,
        timeout_ms: u32,
    },
    OwnerSearch {
        cwd: PathBuf,
        package: PathBuf,
        path: PathBuf,
        backend: String,
        budget_ms: u32,
        timeout_ms: u32,
        #[serde(default)]
        public: bool,
        #[serde(default)]
        detail: bool,
    },
    OwnerRounds {
        cwd: PathBuf,
        package: PathBuf,
        path: PathBuf,
        members: Vec<String>,
        script: Vec<ScriptAction>,
        budget_ms: u32,
        timeout_ms: u32,
    },
    JointAcceptance {
        cwd: PathBuf,
        package: PathBuf,
        path: PathBuf,
        fills: Vec<(String, Literal)>,
        timeout_ms: u32,
        #[serde(default)]
        detail: bool,
    },
    Source {
        cwd: PathBuf,
        package: PathBuf,
        path: PathBuf,
        members: Vec<String>,
        timeout_ms: u32,
        #[serde(default)]
        detail: bool,
    },
}
#[derive(Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum ScriptAction {
    Return { value: Option<Literal> },
    Fail,
}

fn literal_term(value: Literal) -> Term {
    let ty = Type::builtin(match &value {
        Literal::Bool(_) => "Bool",
        Literal::Int(_) => "Int",
        Literal::Float(_) => "Float",
        Literal::String(_) => "String",
        Literal::Unit => "Unit",
    });
    Term::new(
        TermNode::Literal {
            literal: value.into(),
            ty,
        },
        default_location(),
    )
}
fn term_literal(term: &Term) -> Option<Literal> {
    match &*term.node {
        TermNode::Literal { literal, .. } => literal.scalar(),
        TermNode::Annotation { expr, .. } | TermNode::Abstraction { body: expr, .. } => {
            term_literal(expr)
        }
        _ => None,
    }
}
fn sibling_values(program: &Term, members: &[aeon_compiler::name::Name]) -> Vec<Option<Literal>> {
    let mut found = HashMap::new();
    let mut cursor = program;
    while let TermNode::Rec {
        var_name,
        var_value,
        body,
        ..
    } = &*cursor.node
    {
        if members.contains(var_name) {
            found.insert(var_name.clone(), term_literal(var_value));
        }
        cursor = body;
    }
    members.iter().map(|n| found.remove(n).flatten()).collect()
}
fn member_rows(
    metadata: &aeon_compiler::decorators::Metadata,
    members: &[aeon_compiler::name::Name],
) -> Vec<Value> {
    use aeon_compiler::decorators::GroundValue;
    let scalar = |v: &GroundValue| match v {
        GroundValue::Scalar(v) => json!(v),
        other => json!(other),
    };
    members
        .iter()
        .map(|name| {
            json!(
                metadata
                    .get(name)
                    .and_then(|m| m.io_examples.as_ref())
                    .into_iter()
                    .flatten()
                    .map(|(args, output)| json!([
                        args.iter().map(scalar).collect::<Vec<_>>(),
                        scalar(output)
                    ]))
                    .collect::<Vec<_>>()
            )
        })
        .collect()
}
fn call(call: &Call, exact: bool) -> Value {
    json!({"name":if exact{json!(call.name)}else{json!(call.name.pretty())},"args":call.args})
}
fn fact(f: &Fact, exact: bool) -> Value {
    json!({"call":call(&f.call,exact),"result":f.result})
}
fn edge(e: &Edge, exact: bool) -> Value {
    json!({"parent":call(&e.parent,exact),"child":call(&e.child,exact)})
}
fn sorted(mut v: Vec<Value>) -> Vec<Value> {
    v.sort_by_key(Value::to_string);
    v
}
fn normalize(report: RefinementReport) -> Value {
    json!({
        "spec":report.spec.iter().map(|f|fact(f,false)).collect::<Vec<_>>(),
        "observed":sorted(report.observed.iter().map(|f|fact(f,false)).collect()),
        "symbolic":sorted(report.symbolic.iter().map(|e|edge(e,false)).collect()),
        "relational":report.relational,
        "added":sorted(report.added.iter().map(|f|fact(f,false)).collect()),
    })
}
fn scalar_input(v: Literal) -> Option<aeon_compiler::contata_version_space::ScalarInput> {
    use aeon_compiler::contata_version_space::ScalarInput;
    match v {
        Literal::Int(n) => Some(ScalarInput::Int(n.0)),
        Literal::Bool(b) => Some(ScalarInput::Bool(b)),
        _ => None,
    }
}
pub fn run(req: Request) -> Value {
    match req {
        Request::VersionSpace {
            members,
            goal,
            inputs,
            options,
            closure,
            limit,
            timeout_ms,
        } => {
            use aeon_compiler::contata_version_space::{
                DslType, ScalarInput, VersionSpace, scalar_observation_inputs,
            };
            if limit > 8192 {
                return json!({"error":"resource_limit"});
            }
            let mut inputs = match inputs
                .into_iter()
                .map(|value| match value {
                    Literal::Int(n) => Ok(ScalarInput::Int(n.0)),
                    Literal::Bool(b) => Ok(ScalarInput::Bool(b)),
                    _ => Err(()),
                })
                .collect::<Result<Vec<_>, _>>()
            {
                Ok(inputs) => inputs,
                Err(()) => return json!({"error":"unsupported_signature"}),
            };
            if closure {
                inputs = scalar_observation_inputs(&inputs);
            }
            let mut space = match VersionSpace::new(
                members,
                goal,
                inputs.clone(),
                options,
                std::time::Duration::from_millis(timeout_ms.into()),
            ) {
                Ok(space) => space,
                Err(e) => return json!({"error":e}),
            };
            let mut bodies = Vec::new();
            for _ in 0..limit {
                match space.next_body() {
                    Ok(Some(body)) => {
                        let vector = inputs
                            .iter()
                            .map(|input| match goal {
                                DslType::Int => body.concrete_int(input).map(|v| v.to_string()),
                                DslType::Bool => body
                                    .concrete_bool(input)
                                    .map(|v| if v { "1".into() } else { "0".into() }),
                                DslType::List => None,
                            })
                            .collect::<Option<Vec<String>>>();
                        bodies.push(json!([
                            body.syntax(),
                            body.size(),
                            body.recursive(),
                            vector
                        ]));
                    }
                    Ok(None) => return json!({"bodies":bodies,"end":"exhausted"}),
                    Err(e) => return json!({"bodies":bodies,"error":e}),
                }
            }
            json!({"bodies":bodies,"end":"prefix"})
        }
        Request::CataBind {
            members,
            goal,
            inputs,
            options,
            bindings,
            actual_members,
            parameter,
            limit,
            timeout_ms,
        } => {
            use aeon_compiler::{
                contata_binding as binding, contata_version_space::VersionSpace,
                core_typing::TypingContext,
            };
            if limit > 8192 || bindings.len() > 4096 {
                return json!({"error":"resource_limit"});
            }
            let ctx = bindings
                .into_iter()
                .fold(TypingContext::new(vec![]), |ctx, (name, ty)| {
                    ctx.with_var(name, ty)
                });
            let mut fresh = aeon_compiler::name::FreshCounter::default();
            let registry = aeon_compiler::inductives::ConstructorRegistry::default();
            let ops = match binding::operator_names(&ctx, &mut fresh, &registry) {
                Ok(ops) => ops,
                Err(e) => return json!({"error":format!("{e:?}")}),
            };
            let Some(inputs) = inputs
                .into_iter()
                .map(scalar_input)
                .collect::<Option<Vec<_>>>()
            else {
                return json!({"error":"unsupported_signature"});
            };
            let mut space = match VersionSpace::new(
                members,
                goal,
                inputs,
                options,
                std::time::Duration::from_millis(timeout_ms.into()),
            ) {
                Ok(s) => s,
                Err(e) => return json!({"error":e}),
            };
            let mut bodies = vec![];
            for _ in 0..limit {
                match space.next_body() {
                    Ok(Some(body)) => bodies.push(json!([
                        body.syntax(),
                        binding::to_core(&body, &parameter, &actual_members, &ops)
                    ])),
                    Ok(None) => break,
                    Err(e) => return json!({"error":e}),
                }
            }
            json!({"operators":ops,"param_type":binding::param_type(&ctx,&parameter),
                   "param_dsl":binding::dsl_type(binding::param_type(&ctx,&parameter).as_ref()),"bodies":bodies})
        }
        Request::CataBoundGroup {
            cwd,
            package,
            path,
            members,
            max_size,
            timeout_ms,
        } => {
            use aeon_compiler::{
                contata_binding,
                synthesis_problem::{hole_specs, without_main_placeholder},
                verification_driver::CheckOptions,
            };
            let mut s = CompilationSession::new(SourceSession::new(
                cwd,
                package_libraries_dir(&package),
                vec![],
                CompilationOptions::default(),
            ));
            let outcome = s.compile_file(
                &path,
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
            let mut fresh = s.display_counter();
            let top = Type::new(aeon_compiler::ast::TypeNode::Top, default_location());
            let Ok(sites) = hole_specs(
                &linked.context,
                &linked.core,
                &top,
                &mut fresh,
                &unit.registry,
                timeout_ms,
            ) else {
                return json!({"missing_targets":true});
            };
            let mut ordered = vec![];
            let mut sites = sites;
            for member in members {
                let Some(i) = sites
                    .iter()
                    .position(|site| site.function.pretty() == member)
                else {
                    return json!({"missing_member":member});
                };
                ordered.push(sites.remove(i));
            }
            let fills = match contata_binding::group_candidates(
                &ordered,
                &linked.metadata,
                max_size,
                std::time::Duration::from_millis(timeout_ms.into()),
                &mut fresh,
                &unit.registry,
            ) {
                Ok(Some(fills)) => fills,
                Ok(None) => return json!({"bodies":null}),
                Err(e) => return json!({"error":e}),
            };
            let Ok(core) = without_main_placeholder(&linked.core) else {
                return json!({"missing_core":true});
            };
            let Ok(filled) = aeon_compiler::search_worklist::substitute_holes_map(
                &core,
                &fills.iter().cloned().collect(),
            ) else {
                return json!({"fill_error":true});
            };
            let report = aeon_compiler::joint_acceptance::check(
                &linked.context,
                &filled,
                &linked.metadata,
                &unit.registry,
                &mut fresh,
                CheckOptions {
                    timeout_ms,
                    source_path: None,
                    strict_decidable: false,
                },
            );
            if !report.conclusive() {
                return json!({"inconclusive":report});
            }
            // Independent compilers allocate lexical IDs differently. This
            // source-compiled comparison uses textual shape plus actual
            // whole-program gate; the exact-ID seam compares every node.
            fn strip_ids(v: &mut Value) {
                match v {
                    Value::Object(o) => {
                        if o.contains_key("text") && o.contains_key("id") {
                            o.remove("id");
                        }
                        for v in o.values_mut() {
                            strip_ids(v);
                        }
                    }
                    Value::Array(a) => {
                        for v in a {
                            strip_ids(v);
                        }
                    }
                    _ => {}
                }
            }
            let mut bodies = json!(
                fills
                    .iter()
                    .map(|(n, t)| json!([n.pretty(), t]))
                    .collect::<Vec<_>>()
            );
            strip_ids(&mut bodies);
            json!({"bodies":bodies,"accepted":report.accepted()})
        }
        Request::CataDenote {
            members,
            goal,
            inputs,
            options,
            limit,
            timeout_ms,
        } => {
            use aeon_compiler::{
                contata_scalar_cata::Denoter, contata_version_space::VersionSpace,
            };
            use z3::ast::Ast;
            if limit > 8192 || inputs.len() > 32 {
                return json!({"error":"resource_limit"});
            }
            let Some(inputs) = inputs
                .into_iter()
                .map(scalar_input)
                .collect::<Option<Vec<_>>>()
            else {
                return json!({"error":"unsupported_signature"});
            };
            let denoter = match Denoter::new(&members) {
                Ok(d) => d,
                Err(e) => return json!({"error":e}),
            };
            let mut space = match VersionSpace::new(
                members,
                goal,
                inputs.clone(),
                options,
                std::time::Duration::from_millis(timeout_ms.into()),
            ) {
                Ok(s) => s,
                Err(e) => return json!({"error":e}),
            };
            let mut bodies = vec![];
            for _ in 0..limit {
                match space.next_body() {
                    Ok(Some(body)) => {
                        let values = inputs
                            .iter()
                            .map(|input| match denoter.denote(&body, input) {
                                Ok(d) => json!([
                                    d.get_sort().to_string(),
                                    d.to_string()
                                        .split_whitespace()
                                        .collect::<Vec<_>>()
                                        .join(" ")
                                ]),
                                Err(e) => json!({"error":e}),
                            })
                            .collect::<Vec<_>>();
                        bodies.push(json!([body.syntax(), values]));
                    }
                    Ok(None) => return json!({"bodies":bodies,"end":"exhausted"}),
                    Err(e) => return json!({"bodies":bodies,"error":e}),
                }
            }
            json!({"bodies":bodies,"end":"prefix"})
        }
        Request::CataSearch {
            members,
            examples,
            max_size,
            merge_observations,
            reject_first,
            timeout_ms,
        } => {
            use aeon_compiler::contata_scalar_cata::{Example, synthesize_group};
            let Some(examples) = examples
                .into_iter()
                .map(|(member, arg, out)| {
                    Some(Example {
                        member,
                        arg: scalar_input(arg)?,
                        out: scalar_input(out)?,
                    })
                })
                .collect::<Option<Vec<_>>>()
            else {
                return json!({"error":"unsupported_signature"});
            };
            let mut accepted = vec![];
            let mut candidates = vec![];
            let mut seen: HashMap<String, usize> = HashMap::new();
            let result = synthesize_group(
                &members,
                &examples,
                max_size,
                merge_observations,
                std::time::Duration::from_millis(timeout_ms.into()),
                |n, b| {
                    let count = seen.entry(n.into()).or_default();
                    *count += 1;
                    candidates.push(json!([n, b.syntax()]));
                    *count > reject_first
                },
                |n, b| accepted.push(json!([n, b.syntax()])),
            );
            match result {
                Ok(result) => {
                    json!({"bodies":result.map(|r|r.bodies.iter().map(|(n,b)|json!([n,b.syntax()])).collect::<Vec<_>>()),"candidates":candidates,"accepted":accepted})
                }
                Err(e) => json!({"error":e,"candidates":candidates,"accepted":accepted}),
            }
        }
        Request::Accumulate { traces } => {
            let mut a = TraceAccumulator::default();
            for trace in traces {
                if let Err(e) = a.accumulate(&trace) {
                    return json!({"error":e});
                }
            }
            json!({"observed":a.observed,"symbolic":a.symbolic})
        }
        Request::Solve {
            spec,
            observed,
            symbolic,
            members,
            relational,
            timeout_ms,
            rlimit,
            detail,
        } => {
            match contata_refinement::solve_obligations(
                &spec,
                &observed,
                &symbolic,
                &members,
                &relational,
                timeout_ms,
                rlimit,
            ) {
                Ok(r) if detail => json!(r),
                Ok(r) => {
                    json!({"obligations":sorted(r.obligations.iter().map(|f|fact(f,true)).collect())})
                }
                Err(e) => json!({"error":e}),
            }
        }
        Request::MemberFitness {
            cwd,
            package,
            path,
            owner,
            sibling_fills,
            candidates,
            adapter_budget_ms,
            timeout_ms,
        } => {
            use aeon_compiler::{
                ast::TypeNode,
                property_sampling::{PropertyPlan, TargetPropertyScope, prepare_for_targets},
                runtime::{BundledFitness, RuntimeSpecEnd},
                search_worklist::substitute_holes_map,
                synthesis_assessment::{linked_goals, verification_observation},
                synthesis_examples::adapt_examples,
                synthesis_problem::{raw_hole_targets, without_main_placeholder},
                verification_driver::{CheckOptions, CheckedCore},
            };
            use std::collections::HashSet;
            let mut s = CompilationSession::new(SourceSession::new(
                cwd,
                package_libraries_dir(&package),
                vec![],
                CompilationOptions::default(),
            ));
            let outcome = s.compile_file(
                &path,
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
            let Ok(targets) = raw_hole_targets(&linked.core) else {
                return json!({"missing_targets":true});
            };
            let Some((function, holes)) = targets.iter().find(|(n, _)| n.pretty() == owner) else {
                return json!({"missing_owner":true});
            };
            if holes.len() != 1 {
                return json!({"ambiguous_member":true});
            }
            let hole = &holes[0];
            let literal = |value: Literal| {
                let ty = Type::builtin(match &value {
                    Literal::Bool(_) => "Bool",
                    Literal::Int(_) => "Int",
                    Literal::Float(_) => "Float",
                    Literal::String(_) => "String",
                    Literal::Unit => "Unit",
                });
                Term::new(
                    TermNode::Literal {
                        literal: value.into(),
                        ty,
                    },
                    default_location(),
                )
            };
            let Ok(mut sketch) = without_main_placeholder(&linked.core) else {
                return json!({"missing_core":true});
            };
            for (name, value) in sibling_fills {
                let mut matching = targets
                    .iter()
                    .flat_map(|(_, hs)| hs)
                    .filter(|n| n.pretty() == name);
                let Some(n) = matching.next() else {
                    return json!({"missing_fill":true});
                };
                if n == hole || matching.any(|other| other != n) {
                    return json!({"ambiguous_fill":true});
                }
                let Ok(next) =
                    substitute_holes_map(&sketch, &HashMap::from([(n.clone(), literal(value))]))
                else {
                    return json!({"fill_error":true});
                };
                sketch = next;
            }
            let original_targets = targets
                .iter()
                .map(|(n, _)| n.clone())
                .collect::<HashSet<_>>();
            let plan = prepare_for_targets(
                &linked.context,
                &sketch,
                &linked.metadata,
                &unit.registry,
                &s.display_counter(),
                timeout_ms,
                TargetPropertyScope {
                    selected: &HashSet::from([function.clone()]),
                    originally_open: &original_targets,
                },
            );
            let PropertyPlan::Ready { corpora } = plan else {
                return json!({"property_plan":plan});
            };
            // The independently compared local adapter supplies mutable
            // local metadata only; shared specification data is unchanged.
            if let Some(budget_ms) = adapter_budget_ms {
                let entry = linked.metadata.get(function).cloned().unwrap_or_default();
                return match adapt_examples(
                    &sketch,
                    function,
                    &entry,
                    &corpora,
                    &unit.registry,
                    budget_ms,
                ) {
                    Ok(report) => {
                        let meta = report.metadata;
                        let params = meta
                            .io_params
                            .as_ref()
                            .map(|ns| ns.iter().map(|n| n.pretty()).collect::<Vec<_>>());
                        json!({
                            "evaluated_examples":report.evaluated_examples,
                            "property_examples":report.property_examples,
                            "io_examples":meta.io_examples,
                            "constructor_io_examples":meta.constructor_io_examples,
                            "training_data":meta.training_data,
                            "io_params":params,
                            "budget_exhausted":report.budget_exhausted,
                        })
                    }
                    Err(error) => json!({"adapter_error":error}),
                };
            }
            let goals = linked_goals(&linked.metadata, function, &corpora, false);
            let kinds = goals.iter().map(|g| json!(g.kind)).collect::<Vec<_>>();
            let property_names = corpora.iter().map(|c| c.name.pretty()).collect::<Vec<_>>();
            let mut fitness = match BundledFitness::with_properties(
                &sketch,
                function,
                &goals,
                &corpora,
                &unit.registry,
                timeout_ms,
            ) {
                Ok(f) => f,
                Err(end) => return json!({"setup_end":end}),
            };
            let (_, setup) = fitness.take_setup_effects();
            let mut results = vec![];
            for value in candidates {
                let Ok(completed) =
                    substitute_holes_map(&sketch, &HashMap::from([(hole.clone(), literal(value))]))
                else {
                    return json!({"fill_error":true});
                };
                let Ok(remaining) = aeon_compiler::theorem_completion::get_holes(&completed) else {
                    return json!({"inventory_error":true});
                };
                if !remaining.is_empty() {
                    return json!({"unfilled":true});
                }
                let checked = CheckedCore::check(
                    &linked.context,
                    &completed,
                    &Type::new(TypeNode::Top, default_location()),
                    &mut s.display_counter(),
                    &unit.registry,
                    CheckOptions {
                        timeout_ms,
                        source_path: None,
                        strict_decidable: false,
                    },
                );
                let observation = verification_observation(&checked);
                if !observation.conclusive {
                    return json!({"unverified":true});
                }
                if !observation.value {
                    results.push(json!({"status":"type_rejected","score_bits":[],"output":""}));
                    continue;
                }
                let report = fitness.evaluate(&completed, timeout_ms);
                let status = match &report.end {
                    RuntimeSpecEnd::Passed => "passed",
                    RuntimeSpecEnd::Rejected { .. } => "rejected",
                    RuntimeSpecEnd::Error { .. } => "invalid",
                    _ => return json!({"guard":report.end}),
                };
                results.push(
                    json!({"status":status,"score_bits":report.score_bits,"output":report.output}),
                );
            }
            json!({"goals":kinds,"properties":property_names,"setup_output":setup,"scores":results})
        }
        Request::OwnerSearch {
            cwd,
            package,
            path,
            backend,
            budget_ms,
            timeout_ms,
            public,
            detail,
        } => {
            use aeon_compiler::synthesis_public::{
                self, OrdinaryBackend, SynthesisFailure, SynthesisOptions,
            };
            let mut s = CompilationSession::new(SourceSession::new(
                cwd,
                package_libraries_dir(&package),
                vec![],
                CompilationOptions::default(),
            ));
            let outcome = s.compile_file(
                &path,
                CompileOptions {
                    is_main: true,
                    is_main_hole: Some(true),
                    ..Default::default()
                },
            );
            let Some(unit) = outcome.unit.as_deref() else {
                return json!({"compile_errors":format!("{:?}",outcome.errors)});
            };
            let backend = match backend.as_str() {
                "enumerative" => OrdinaryBackend::Enumerative,
                "tdsyn_enumerative" => OrdinaryBackend::Tdsyn {
                    random: false,
                    both: true,
                    lazy: false,
                },
                _ => return json!({"unsupported_backend":backend}),
            };
            let zero = 0.into();
            let options = SynthesisOptions {
                backend,
                seed: &zero,
                tdsyn_expansion_seed: &zero,
                budget: std::time::Duration::from_millis(budget_ms.into()),
                timeout_ms,
                strict_decidable: false,
            };
            if public {
                let (accepted, terms, rejection) =
                    match synthesis_public::synthesize(&mut s, &outcome, options) {
                        Ok(solved) => (true, solved.terms, None),
                        Err(SynthesisFailure::RejectedMutual { terms, reason }) => {
                            (false, terms, Some(reason))
                        }
                        Err(e) => return json!({"search_error":format!("{e:?}")}),
                    };
                let mut result = json!({"accepted":accepted,
                    "filled":terms.iter().map(|(h,_)|json!([h.pretty(),true])).collect::<Vec<_>>(),
                    "rejection":rejection
                });
                if detail {
                    result["terms"] = json!(terms);
                }
                return result;
            }
            let report = match s.synthesis_mutual_scalar_diagnostic(unit, &options) {
                Ok(report) => report,
                Err(e) => return json!({"search_error":format!("{e:?}")}),
            };
            let rounds = &report.rounds[0];
            let mut result = json!({"accepted":rounds.last().is_some_and(|r|r.accepted()),
                "gates":rounds.iter().filter_map(|r|r.gate.as_ref().map(|g|g.accepted())).collect::<Vec<_>>(),
                "refinements":rounds.iter().filter(|r|!r.accepted()).map(|r|r.refinement.as_ref().map_or(0, |f|f.added.len())).collect::<Vec<_>>(),
                "filled":report.mapping.iter().map(|(h,t)|json!([h.pretty(),t.is_some()])).collect::<Vec<_>>()
            });
            if detail {
                result["terms"] = json!(report.mapping);
                result["round_reports"] = json!(report.rounds);
            }
            result
        }
        Request::OwnerRounds {
            cwd,
            package,
            path,
            members,
            script,
            budget_ms,
            timeout_ms,
        } => {
            use aeon_compiler::{
                owner_rounds::{MemberResult, OwnerRounds, per_member_budget},
                synthesis_problem::{hole_specs, without_main_placeholder},
                verification_driver::CheckOptions,
            };
            let mut s = CompilationSession::new(SourceSession::new(
                cwd,
                package_libraries_dir(&package),
                vec![],
                CompilationOptions::default(),
            ));
            let outcome = s.compile_file(
                &path,
                CompileOptions {
                    is_main: true,
                    is_main_hole: Some(true),
                    ..Default::default()
                },
            );
            let Some(unit) = outcome.unit else {
                return json!({"compile_errors":format!("{:?}",outcome.errors)});
            };
            let Ok(linked) = s.link_unit(&unit) else {
                return json!({"link_error":true});
            };
            let Ok(program) = without_main_placeholder(&linked.core) else {
                return json!({"missing_core":true});
            };
            let mut fresh = s.display_counter();
            let top = Type::new(aeon_compiler::ast::TypeNode::Top, default_location());
            let Ok(specs) = hole_specs(
                &linked.context,
                &program,
                &top,
                &mut fresh,
                &unit.registry,
                timeout_ms,
            ) else {
                return json!({"missing_specs":true});
            };
            let Some(sites) = members
                .iter()
                .map(|name| {
                    specs
                        .iter()
                        .find(|spec| spec.function.pretty() == name)
                        .map(|spec| (spec.function.clone(), spec.name.clone(), spec.ty.clone()))
                })
                .collect::<Option<Vec<_>>>()
            else {
                return json!({"missing_member":true});
            };
            let names = sites.iter().map(|(n, _, _)| n.clone()).collect::<Vec<_>>();
            let Ok(mut rounds) = OwnerRounds::new(&sites) else {
                return json!({"round_error":true});
            };
            let mut metadata = linked.metadata.clone();
            let mut script = script.into_iter();
            let mut calls = vec![];
            let mut gates = vec![];
            let mut refinement_rows = vec![];
            let per_budget = per_member_budget(
                std::time::Duration::from_millis(budget_ms.into()),
                sites.len(),
            );
            while !rounds.done() {
                for (i, (owner, _, _)) in sites.iter().enumerate() {
                    let Ok(sketch) = rounds.sketch(&program, i) else {
                        return json!({"sketch_error":true});
                    };
                    calls.push(json!([
                        owner.pretty(),
                        sibling_values(&sketch, &names),
                        member_rows(&metadata, &names),
                        per_budget.as_millis()
                    ]));
                    let Some(action) = script.next() else {
                        return json!({"script_exhausted":true});
                    };
                    let result = match action {
                        ScriptAction::Return { value } => {
                            MemberResult::Returned(value.map(literal_term))
                        }
                        ScriptAction::Fail => MemberResult::Failed,
                    };
                    if let Err(e) = rounds.record(i, result) {
                        return json!({"record_error":e});
                    }
                }
                let report = match rounds.finish_round(
                    &program,
                    &linked.context,
                    &mut metadata,
                    &unit.registry,
                    &mut fresh,
                    CheckOptions {
                        timeout_ms,
                        source_path: None,
                        strict_decidable: false,
                    },
                ) {
                    Ok(report) => report,
                    Err(e) => return json!({"round_error":e}),
                };
                if let Some(gate) = &report.gate {
                    gates.push(gate.accepted());
                }
                if !report.accepted() {
                    refinement_rows.push(member_rows(&metadata, &names));
                }
            }
            json!({"calls":calls,"gates":gates,"refinement_rows":refinement_rows,
                "accepted":rounds.accepted(),"mapping":rounds.mapping().iter().map(|(hole, value)|json!([hole.pretty(),value.as_ref().and_then(term_literal)])).collect::<Vec<_>>()})
        }
        Request::JointAcceptance {
            cwd,
            package,
            path,
            fills,
            timeout_ms,
            detail,
        } => {
            let mut s = CompilationSession::new(SourceSession::new(
                cwd,
                package_libraries_dir(&package),
                vec![],
                CompilationOptions::default(),
            ));
            let outcome = s.compile_file(
                &path,
                CompileOptions {
                    is_main: true,
                    is_main_hole: Some(true),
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
            let Ok(mut core) =
                aeon_compiler::synthesis_problem::without_main_placeholder(&linked.core)
            else {
                return json!({"missing_core":true});
            };
            let Ok(targets) = aeon_compiler::synthesis_problem::raw_hole_targets(&linked.core)
            else {
                return json!({"missing_targets":true});
            };
            for (hole, value) in fills {
                let mut matching = targets
                    .iter()
                    .flat_map(|(_, holes)| holes)
                    .filter(|n| n.pretty() == hole);
                let Some(name) = matching.next() else {
                    return json!({"missing_hole":hole});
                };
                if matching.any(|other| other != name) {
                    return json!({"ambiguous_hole":hole});
                }
                let ty = Type::builtin(match &value {
                    Literal::Bool(_) => "Bool",
                    Literal::Int(_) => "Int",
                    Literal::Float(_) => "Float",
                    Literal::String(_) => "String",
                    Literal::Unit => "Unit",
                });
                let candidate = Term::new(
                    TermNode::Literal {
                        literal: value.into(),
                        ty,
                    },
                    default_location(),
                );
                let Ok(filled) = aeon_compiler::search_worklist::substitute_holes_map(
                    &core,
                    &HashMap::from([(name.clone(), candidate)]),
                ) else {
                    return json!({"fill_error":true});
                };
                core = filled;
            }
            let report = aeon_compiler::joint_acceptance::check(
                &linked.context,
                &core,
                &linked.metadata,
                &unit.registry,
                &mut s.display_counter(),
                aeon_compiler::verification_driver::CheckOptions {
                    timeout_ms,
                    source_path: None,
                    strict_decidable: false,
                },
            );
            if detail || !report.conclusive() {
                json!(report)
            } else {
                use aeon_compiler::joint_acceptance::CheckTrial;
                json!({
                    "accepted": report.accepted(),
                    "examples": report.examples.iter().map(|e|json!([e.owner.pretty(),e.index,e.outcome==CheckTrial::Passed])).collect::<Vec<_>>(),
                    "properties": report.properties.iter().map(|p|json!([p.name.pretty(),p.trials.len(),p.trials.iter().all(|t|*t==CheckTrial::Passed)])).collect::<Vec<_>>(),
                    "skipped": report.skipped_properties.iter().map(|n|n.pretty()).collect::<Vec<_>>(),
                })
            }
        }
        Request::Source {
            cwd,
            package,
            path,
            members,
            timeout_ms,
            detail,
        } => {
            let mut s = CompilationSession::new(SourceSession::new(
                cwd,
                package_libraries_dir(&package),
                vec![],
                CompilationOptions::default(),
            ));
            let outcome = s.compile_file(
                &path,
                CompileOptions {
                    is_main: true,
                    is_main_hole: Some(true),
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
            let mut names = vec![];
            let mut core = &linked.core;
            while let TermNode::Rec { var_name, body, .. } = &*core.node {
                names.push(var_name.clone());
                core = body;
            }
            let members = members
                .iter()
                .map(|s| names.iter().rev().find(|n| n.pretty() == s).cloned())
                .collect::<Option<Vec<_>>>();
            let Some(members) = members else {
                return json!({"missing_member":true});
            };
            let mut metadata = linked.metadata;
            match contata_refinement::refine_obligations(
                &linked.core,
                &members,
                &mut metadata,
                &unit.registry,
                timeout_ms,
                None,
            ) {
                Ok(r) if detail => json!({"report":r,"metadata":metadata}),
                Ok(r) => normalize(r),
                Err(e) => json!({"error":e}),
            }
        }
    }
}
