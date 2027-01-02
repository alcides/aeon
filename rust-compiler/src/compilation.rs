//! Native source compilation. This is a compilation entry point, not a
//! metadata-only probe. Disk artifacts and execution remain separate stages.
use crate::{
    ast::{DecimalInt, Term, Type, TypeNode, default_location},
    bindings::BinderData,
    compilation_artifact::{ArtifactKey, ArtifactStore, CacheStats, Candidate, DependencyInput},
    core_bind::{bind_ids, populate_mutual_companions},
    core_typing::TypingContext,
    decorators::{DecoratorError, Metadata, apply_core_decorators, complete_core_metadata},
    desugar::{DependencyInterfaces, DesugarError, DesugarOptions, DesugarSession},
    elaborate_term::{Elaborator, Error as ElabError, Scope as ElabScope},
    elaboration_remove::Elaborated,
    elaboration_types::{InferError, TypeGraph, elaborate_foralls},
    import_interfaces::{ImportInterface, ImportedExport},
    inductives::ConstructorRegistry,
    location::{Location, Position},
    lowering::{LowerError, Lowerer},
    module_interface::{self as interface, Exports},
    module_link::{self, LinkError},
    module_resolution::{
        ResolveError, SourceSession, canonical_source_path, dependency_order, file_imports,
    },
    name::{FreshCounter, Name},
    name_resolution::{QualifiedScope, UnqualifiedScope},
    preconditions::{Precheck, PreconditionError},
    refinement_exec::{FoldError, Folder, has_user_hole},
    surface_ast::{
        ClassDecl, ImportAe, InductiveDecl, InstanceDecl, Program, STerm, SType, TypeDecl,
    },
    surface_prepare::{self, PreparationError},
    surface_transform::{SurfaceError, parse_program},
    theorem_completion::{self, ProofError},
    typeclasses::Registry,
    verification_driver::{CheckOptions, CheckedCore, Diagnostic, check_type_errors},
};
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};
use std::{
    collections::{HashMap, HashSet},
    path::{Path, PathBuf},
    rc::Rc,
};

pub fn source_hash(source: &str) -> String {
    Sha256::digest(source.as_bytes())
        .iter()
        .map(|b| format!("{b:02x}"))
        .collect()
}

#[derive(Clone, Debug, Serialize)]
pub struct Issue {
    pub stage: &'static str,
    pub category: String,
    pub message: String,
    pub location: Option<Location>,
}
impl Issue {
    fn new(
        stage: &'static str,
        category: impl Into<String>,
        message: impl Into<String>,
        location: Option<Location>,
    ) -> Self {
        Self {
            stage,
            category: category.into(),
            message: message.into(),
            location,
        }
    }
    fn unsupported(stage: &'static str, e: impl std::fmt::Debug) -> Self {
        Self::new(stage, "Unsupported", format!("{e:?}"), None)
    }
}
fn syntax_issue(e: SurfaceError, source: &str, path: &str) -> Issue {
    match e {
        SurfaceError::Syntax(e) => {
            let diag = crate::surface_parser::syntax_diagnostic(&e, source, path);
            Issue::new(
                "parse",
                "AeonSyntaxError",
                diag.as_ref()
                    .map(|d| d.render())
                    .unwrap_or_else(|| e.to_string()),
                diag.map(|d| d.location),
            )
        }
        SurfaceError::Semantic(e) => Issue::new(
            "parse",
            e.cause.unwrap_or(e.category),
            e.to_string(),
            e.loc.clone(),
        ),
    }
}
fn missing(imp: &ImportAe, containers: &[PathBuf]) -> Issue {
    let e = ResolveError::MissingModule {
        import: Box::new(imp.clone()),
        containers: containers.to_vec(),
    };
    Issue::new(
        "imports",
        "ModuleNotFoundAeonError",
        e.to_string(),
        Some(imp.loc.clone()),
    )
}
fn preparation_issue(e: PreparationError) -> Issue {
    match e {
        PreparationError::Statement(e) => Issue::new(
            "prepare",
            "IncompleteTheoremError",
            e.to_string(),
            Some(e.loc),
        ),
        PreparationError::Induction(e) => {
            Issue::new("prepare", "ProofElaborationError", e.message, Some(e.loc))
        }
        PreparationError::Binding(e) => Issue::unsupported("prepare", e),
    }
}
fn desugar_issue(e: DesugarError) -> Issue {
    use crate::{desugar_proofs::ProofPrepError, source_imports::InlineError};
    match e {
        DesugarError::Resolution(e) | DesugarError::Inline(InlineError::Resolution(e)) => {
            Issue::new("desugar", "NameResolutionError", e.message, Some(e.loc))
        }
        DesugarError::Class(e) => Issue::new("desugar", "TypeClassError", e.message, Some(e.loc)),
        DesugarError::Decorator(e) => Issue::new("desugar", e.category, e.message, e.loc),
        DesugarError::Inline(InlineError::Resolve(ResolveError::MissingModule {
            import,
            containers,
        })) => missing(&import, &containers),
        DesugarError::ProofPrep(ProofPrepError::TypeError(e)) => {
            Issue::new("desugar", "TypeError", e, None)
        }
        DesugarError::ProofPrep(ProofPrepError::ValueError(e)) => {
            Issue::new("desugar", "ValueError", e, None)
        }
        e => Issue::unsupported("desugar", e),
    }
}
fn elab_issue(g: &TypeGraph, e: ElabError) -> Issue {
    match e {
        ElabError::Inference(e) => {
            let category = match &e {
                InferError::Conflict { .. } => "UnificationFailedError",
                InferError::Subtyping { .. } => "UnificationSubtypingError",
                InferError::ResourceLimit => "ResourceLimit",
                _ => "Unsupported",
            };
            let diag = g.render_inference_error(&e);
            Issue::new(
                "elaboration",
                category,
                diag.as_ref()
                    .map(|d| d.message.clone())
                    .unwrap_or_else(|| format!("{e:?}")),
                diag.map(|d| d.loc),
            )
        }
        ElabError::Unknown(e) => Issue::new(
            "elaboration",
            "UnificationUnknownTypeError",
            format!("{e:?}"),
            Some(e.loc),
        ),
        ElabError::Instance {
            class_name,
            head,
            loc,
        } => Issue::new(
            "elaboration",
            "InstanceResolutionError",
            format!("{class_name}: {head:?}"),
            Some(loc),
        ),
        ElabError::Class { message, loc } => {
            Issue::new("elaboration", "TypeClassError", message, Some(loc))
        }
        ElabError::Ordering {
            operator,
            type_name,
            loc,
        } => Issue::new(
            "elaboration",
            "NonOrderableComparisonError",
            format!("{operator}: {type_name}"),
            Some(loc),
        ),
        ElabError::Method { method, base, loc } => Issue::new(
            "elaboration",
            "MethodResolutionError",
            format!("{method}: {base:?}"),
            Some(loc),
        ),
    }
}
fn lower_issue(e: LowerError) -> Issue {
    Issue::unsupported("lowering", e)
}
fn hole_issue(path: &str) -> Issue {
    Issue::new(
        "theorem_completion",
        "RefinementExecutionHoleError",
        "synthesis hole",
        Some(Location::File {
            file: path.into(),
            start: Position::ZERO,
            end: Position::ZERO,
        }),
    )
}
fn proof_issue(e: ProofError) -> CompileProblem {
    match e {
        ProofError::Incomplete { name, loc, detail } => CompileProblem::Issue(Issue::new(
            "theorem_completion",
            "IncompleteTheoremError",
            format!("Theorem '{name}' is incomplete: {detail}"),
            Some(loc),
        )),
        ProofError::Diagnostic(d) => CompileProblem::Diagnostic(*d),
        e => CompileProblem::Issue(Issue::unsupported("theorem_completion", e)),
    }
}
/// Actual elaboration shared between module compilation and the connected
/// compiler entry path. No inference-internal type can cross this seam.
pub fn elaborate(
    ctx: &crate::import_interfaces::ElaborationScope,
    term: &STerm,
    fresh: &mut FreshCounter,
    classes: &Registry,
) -> Result<STerm, Vec<Issue>> {
    let mut e = Elaborator::new(fresh);
    let scope = ElabScope::from_surface(ctx, &mut e.graph);
    let term = elaborate_foralls(term).map_err(|x| vec![Issue::unsupported("elaboration", x)])?;
    let expected = e.graph.import_surface(&SType::builtin("Top"));
    let first = e.check_program_spine(&scope, &term, expected);
    match first.and_then(|p| e.complete(&scope, classes, p)) {
        Ok(Elaborated::Ready(t)) => t
            .to_surface(&e.graph)
            .map_err(|x| vec![Issue::unsupported("elaboration", x)]),
        Ok(Elaborated::Rejected(errors)) => Err(errors
            .into_iter()
            .map(|x| elab_issue(&e.graph, x))
            .collect()),
        Err(x) => Err(vec![elab_issue(&e.graph, x)]),
    }
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct SourceIdentity {
    pub path: PathBuf,
    pub hash: String,
}
/// Produced only by the actual source pipeline. Export metadata does not
/// convey permission to skip verification. A library may intentionally
/// defer its core checking until the main program is assembled.
pub struct CompiledUnit {
    pub module_path: String,
    pub source: SourceIdentity,
    pub core_spine: Term,
    pub typing_ctx: TypingContext,
    pub source_metadata: Metadata,
    pub metadata: Metadata,
    pub type_decls: Vec<TypeDecl>,
    pub inductive_decls: Vec<InductiveDecl>,
    pub class_decls: Vec<ClassDecl>,
    pub instance_decls: Vec<InstanceDecl>,
    pub constructor_to_type: UnqualifiedScope,
    pub constructor_defs: UnqualifiedScope,
    pub exports: Exports,
    pub qualified_scope: QualifiedScope,
    pub dependencies: Vec<String>,
    pub dependency_sources: Vec<(String, SourceIdentity)>,
    pub registry: ConstructorRegistry,
    pub is_main: bool,
    pub body_checked: bool,
    pub remaining_holes: Vec<Name>,
    pub deferred: Vec<String>,
    /// Set only by real source compilation (or a validated native artifact).
    pub(crate) artifact_eligible: bool,
    pub output: String,
}
impl CompiledUnit {
    pub fn interface(&self) -> ImportInterface {
        ImportInterface {
            dependencies: self.dependencies.clone(),
            type_decls: self.type_decls.clone(),
            inductive_decls: self.inductive_decls.clone(),
            class_decls: self.class_decls.clone(),
            instance_decls: self.instance_decls.clone(),
            qualified_scope: self.qualified_scope.clone(),
            exports: self
                .exports
                .iter()
                .map(|(n, e)| {
                    (
                        n.clone(),
                        ImportedExport {
                            internal_name: e.internal_name.clone(),
                            sugar_type: e.sugar_type.clone(),
                        },
                    )
                })
                .collect(),
            constructor_to_type: self.constructor_to_type.clone(),
            uninterpreted: self
                .typing_ctx
                .scope
                .entries()
                .iter()
                .filter_map(|b| {
                    if let BinderData::Uninterpreted(t) = b.data() {
                        Some((b.name().value(), t))
                    } else {
                        None
                    }
                })
                .collect(),
        }
    }
    pub fn exported_names(&self) -> HashSet<Name> {
        self.exports
            .iter()
            .map(|(_, e)| e.internal_name.clone())
            .collect()
    }
}
pub struct LinkedProgram {
    pub core: Term,
    pub context: TypingContext,
    pub metadata: Metadata,
    pub dependency_order: Vec<String>,
}
#[derive(Clone, Debug)]
pub enum CompileProblem {
    Issue(Issue),
    Diagnostic(Diagnostic),
}
pub struct CompileOutcome {
    pub unit: Option<Rc<CompiledUnit>>,
    pub errors: Vec<CompileProblem>,
    pub warnings: Vec<crate::refinement_warnings::Warning>,
    pub false_parameter_warnings: Vec<crate::refinement_warnings::Warning>,
}
impl CompileOutcome {
    pub fn accepted(&self) -> bool {
        self.unit.as_ref().is_some_and(|u| u.deferred.is_empty()) && self.errors.is_empty()
    }
    fn issue(i: Issue) -> Self {
        Self::issues(vec![i])
    }
    fn issues(issues: Vec<Issue>) -> Self {
        Self::problems(issues.into_iter().map(CompileProblem::Issue).collect())
    }
    fn problems(errors: Vec<CompileProblem>) -> Self {
        Self {
            unit: None,
            errors,
            warnings: vec![],
            false_parameter_warnings: vec![],
        }
    }
    fn unit(unit: Rc<CompiledUnit>) -> Self {
        Self {
            unit: Some(unit),
            errors: vec![],
            warnings: vec![],
            false_parameter_warnings: vec![],
        }
    }
    fn diagnostics(diagnostics: Vec<Diagnostic>) -> Self {
        Self::problems(
            diagnostics
                .into_iter()
                .map(CompileProblem::Diagnostic)
                .collect(),
        )
    }
}
#[derive(Clone, Debug)]
pub struct CompileOptions {
    pub is_main: bool,
    pub module_path: Option<String>,
    pub is_main_hole: Option<bool>,
    pub strict_decidable: bool,
    pub use_cache: bool,
    pub timeout_ms: u32,
}
impl Default for CompileOptions {
    fn default() -> Self {
        Self {
            is_main: true,
            module_path: None,
            is_main_hole: None,
            strict_decidable: false,
            use_cache: true,
            timeout_ms: 1000,
        }
    }
}
/// One logical disk lookup, optionally tried twice against a leaf-before-
/// parse key and a non-leaf-after-real-dependencies key. No source stage
/// can be skipped on an authenticated candidate until the appropriate
/// current inputs match.
struct ArtifactAttempt {
    key: Option<ArtifactKey>,
    candidate: Option<Candidate>,
    hit: bool,
}
impl ArtifactAttempt {
    fn restore(
        &mut self,
        fresh: &mut FreshCounter,
    ) -> Option<crate::compilation_artifact::Restored> {
        let key = self.key.as_ref()?;
        if !self.candidate.as_ref()?.matches(key) {
            return None;
        }
        let restored = self.candidate.take()?.restore(key)?;
        if !fresh.advance_to(&restored.fresh_after.0) {
            return None;
        }
        self.hit = true;
        Some(restored)
    }
}
pub struct CompilationSession {
    pub source: SourceSession,
    fresh: FreshCounter,
    constructors: ConstructorRegistry,
    classes: Registry,
    modules: HashMap<String, Rc<CompiledUnit>>,
    active: HashSet<PathBuf>,
    work: usize,
    artifacts: Option<ArtifactStore>,
    persist_this_request: bool,
    compile_output: String,
}
impl CompilationSession {
    pub fn new(source: SourceSession) -> Self {
        Self {
            source,
            fresh: FreshCounter::default(),
            constructors: ConstructorRegistry::default(),
            classes: Registry::default(),
            modules: HashMap::new(),
            active: HashSet::new(),
            work: 0,
            artifacts: None,
            persist_this_request: false,
            compile_output: String::new(),
        }
    }
    /// Match the source process's import-time prelude parsing before the
    /// first compilation. The direct compilation/probe seam intentionally
    /// starts from an explicit zero counter instead.
    pub fn new_cli(source: SourceSession) -> Result<Self, crate::surface_transform::SurfaceError> {
        let mut session = Self::new(source);
        crate::desugar::parse_prelude_types(&mut session.fresh)?;
        Ok(session)
    }
    /// Use explicitly designated, private and trusted local native cache
    /// storage. The default compiler never reads or writes disk artifacts.
    pub fn attach_artifact_store(&mut self, store: ArtifactStore) {
        self.artifacts = Some(store);
    }
    pub fn artifact_stats(&self) -> Option<CacheStats> {
        self.artifacts.as_ref().map(ArtifactStore::stats)
    }
    /// Observed compile-time stdout for the latest public request, in
    /// actual recursive compilation order. A memory or disk cache hit
    /// contributes no historical output; main fold still runs normally.
    pub fn compile_output(&self) -> &str {
        &self.compile_output
    }
    fn record_output(&mut self, output: &str) -> Result<(), Issue> {
        const MAX_OUTPUT: usize = 4 * 1024 * 1024;
        if output.len() > MAX_OUTPUT.saturating_sub(self.compile_output.len()) {
            return Err(Issue::new(
                "refinement_execution",
                "ResourceLimit",
                "compile-time output exceeds session limit",
                None,
            ));
        }
        self.compile_output.push_str(output);
        Ok(())
    }
    /// Construct shared synthesis VCs from an actual successful main
    /// compilation, using the same compilation-local fresh allocator and
    /// checked constructor registry. Construction does not solve the
    /// unknowns, authorize evaluation, or mark the unit body checked.
    pub fn synthesis_problem(
        &mut self,
        unit: &CompiledUnit,
        lexical_only: bool,
        timeout_ms: u32,
    ) -> Result<crate::synthesis_problem::SolverProblem, crate::synthesis_problem::ProblemError>
    {
        use crate::synthesis_problem::{
            ProblemError, ProblemOptions, build_solver_problem, hole_specs,
        };
        if !unit.is_main || unit.remaining_holes.is_empty() || !unit.deferred.is_empty() {
            return Err(ProblemError::Unsupported(
                "synthesis requires a main unit with ordinary holes and no deferred work".into(),
            ));
        }
        let linked = self
            .link_unit(unit)
            .map_err(|e| ProblemError::Unsupported(format!("{e:?}")))?;
        let top = crate::ast::Type::new(crate::ast::TypeNode::Top, crate::ast::default_location());
        let holes = hole_specs(
            &linked.context,
            &linked.core,
            &top,
            &mut self.fresh,
            &unit.registry,
            timeout_ms,
        )?;
        build_solver_problem(
            &linked.context,
            &linked.core,
            &holes,
            &linked.metadata,
            ProblemOptions {
                lexical_only,
                timeout_ms,
            },
            &mut self.fresh,
            &unit.registry,
        )
    }

    /// Expose real source-compiled constructor productions for the
    /// synthesis worklist. Linking and ordinary hole judgments are the
    /// same ones used by solver synthesis; no source fixture declarations
    /// or Python execution occur on the native side.
    pub fn synthesis_constructor_sites(
        &mut self,
        unit: &CompiledUnit,
        eager: bool,
        timeout_ms: u32,
    ) -> Result<Vec<crate::search_components::ConstructorSite>, String> {
        use crate::search_components::{
            ConstructorSite, LibraryCache, SkipPolicy, constructor_expansions,
        };
        use crate::search_worklist::Partial;
        if !unit.is_main || unit.remaining_holes.is_empty() || !unit.deferred.is_empty() {
            return Err(
                "synthesis requires a main unit with ordinary holes and no deferred work".into(),
            );
        }
        let linked = self.link_unit(unit).map_err(|e| format!("{e:?}"))?;
        let top = crate::ast::Type::new(crate::ast::TypeNode::Top, crate::ast::default_location());
        let holes = crate::synthesis_problem::hole_specs(
            &linked.context,
            &linked.core,
            &top,
            &mut self.fresh,
            &unit.registry,
            timeout_ms,
        )
        .map_err(|e| format!("{e:?}"))?;
        let mut cache = LibraryCache::default();
        let mut result = vec![];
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
            let root = Partial::leaf(crate::literal_models::LiteralHole::new(
                spec.name.clone(),
                spec.ty.clone(),
            ));
            let lib = cache.get(
                &spec.ctx,
                &spec.ty,
                false,
                &policy,
                &mut self.fresh,
                &unit.registry,
            )?;
            let expansions = constructor_expansions(
                &spec.ctx,
                &lib,
                &root,
                &root.holes[0],
                eager,
                &mut self.fresh,
                &unit.registry,
                timeout_ms,
            )?;
            result.push(ConstructorSite {
                name: spec.name,
                function: spec.function,
                goal: spec.ty,
                expansions,
            });
        }
        Ok(result)
    }

    /// Sample the actual compiled source site's lexical grammar. Samples
    /// are proposals only; linked whole-program validation is separate.
    pub fn synthesis_lazy_walk_sites(
        &mut self,
        unit: &CompiledUnit,
        seed: &num_bigint::BigInt,
        options: crate::search_walk::WalkOptions,
    ) -> Result<Vec<crate::search_walk::WalkSite>, crate::search_walk::WalkError> {
        self.synthesis_walk_sites(unit, seed, options, None)
    }

    /// The same actual compiled source sites, with an explicit choice
    /// of the ordered eager walk instead of lazy production consumption.
    pub fn synthesis_walk_sites(
        &mut self,
        unit: &CompiledUnit,
        seed: &num_bigint::BigInt,
        options: crate::search_walk::WalkOptions,
        prefer_closed: Option<bool>,
    ) -> Result<Vec<crate::search_walk::WalkSite>, crate::search_walk::WalkError> {
        use crate::search_components::SkipPolicy;
        use crate::search_walk::{LazyWalker, WalkSite};
        use crate::search_worklist::Partial;
        if !unit.is_main || unit.remaining_holes.is_empty() || !unit.deferred.is_empty() {
            return Err(
                "synthesis requires a main unit with ordinary holes and no deferred work"
                    .to_string()
                    .into(),
            );
        }
        let linked = self.link_unit(unit).map_err(|e| format!("{e:?}"))?;
        let top = crate::ast::Type::new(crate::ast::TypeNode::Top, crate::ast::default_location());
        let holes = crate::synthesis_problem::hole_specs(
            &linked.context,
            &linked.core,
            &top,
            &mut self.fresh,
            &unit.registry,
            options.timeout_ms,
        )
        .map_err(|e| format!("{e:?}"))?;
        let mut result = vec![];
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
            let (context, policy) = crate::search_recursive::prepare_context(
                &spec.ctx,
                &linked.core,
                &policy,
                &mut self.fresh,
                &unit.registry,
            )?;
            let root = Partial::leaf(crate::literal_models::LiteralHole::new(
                spec.name.clone(),
                spec.ty.clone(),
            ));
            let mut walker = LazyWalker::new(seed)?;
            let report = if let Some(prefer_closed) = prefer_closed {
                walker.sample_eager(
                    &context,
                    &root,
                    &policy,
                    &mut self.fresh,
                    &unit.registry,
                    options,
                    prefer_closed,
                )?
            } else {
                walker.sample(
                    &context,
                    &root,
                    &policy,
                    &mut self.fresh,
                    &unit.registry,
                    options,
                )?
            };
            result.push(WalkSite {
                name: spec.name,
                function: spec.function,
                goal: spec.ty,
                report,
                random_witness: walker.random_witness(),
            });
        }
        Ok(result)
    }

    /// One named action at an actual single linked ordinary hole. Check
    /// ownership in the enclosing sketch; complete choices must pass the
    /// original whole program verifier and bounded-CNF gate. Public typeclass
    /// component expansion/fitness orchestration is a separate seam.
    pub fn synthesis_one_step_site(
        &mut self,
        unit: &CompiledUnit,
        action: crate::search_walk::OneStepAction,
        timeout_ms: u32,
    ) -> Result<crate::search_walk::OneStepSite, crate::search_walk::WalkError> {
        use crate::search_components::SkipPolicy;
        use crate::search_walk::{LazyWalker, OneStepSite, linked_feasible, one_step_action};
        use crate::search_worklist::substitute_holes_map;
        use std::collections::HashMap;
        if !unit.is_main || unit.remaining_holes.len() != 1 || !unit.deferred.is_empty() {
            return Err(
                "single-step checked seam requires one ordinary hole and no deferred work"
                    .to_string()
                    .into(),
            );
        }
        let linked = self.link_unit(unit).map_err(|e| format!("{e:?}"))?;
        let program = crate::synthesis_problem::without_main_placeholder(&linked.core)
            .map_err(|e| format!("{e:?}"))?;
        let top = crate::ast::Type::new(crate::ast::TypeNode::Top, crate::ast::default_location());
        let mut holes = crate::synthesis_problem::hole_specs(
            &linked.context,
            &program,
            &top,
            &mut self.fresh,
            &unit.registry,
            timeout_ms,
        )
        .map_err(|e| format!("{e:?}"))?;
        if holes.len() != 1 {
            return Err("single-step checked seam requires exactly one linked site"
                .to_string()
                .into());
        }
        let spec = holes.pop().expect("single checked site");
        let policy = SkipPolicy {
            target: spec.function.clone(),
            recursion: linked
                .metadata
                .get(&spec.function)
                .and_then(|m| m.recursion)
                .unwrap_or(false),
            unavailable: vec![],
        };
        let gate = |candidate: &crate::ast::Term| {
            linked_feasible(
                &program,
                &linked.context,
                &HashMap::from([(spec.name.clone(), candidate.clone())]),
            )
        };
        let mut walker = LazyWalker::new(&0.into())?;
        let outcome = one_step_action(
            &mut walker,
            &spec.ctx,
            &spec.ty,
            &policy,
            &mut self.fresh,
            &unit.registry,
            action,
            timeout_ms,
            Some(&gate),
            &mut |candidate, fresh, registry, ms| {
                let completed = substitute_holes_map(
                    &program,
                    &HashMap::from([(spec.name.clone(), candidate.clone())]),
                )?;
                if !crate::bounded_cnf::check_program(&completed, &linked.metadata).passed() {
                    return Ok(false);
                }
                Ok(crate::verification_driver::CheckedCore::check(
                    &linked.context,
                    &completed,
                    &top,
                    fresh,
                    registry,
                    crate::verification_driver::CheckOptions {
                        timeout_ms: ms,
                        source_path: None,
                        strict_decidable: false,
                    },
                )
                .accepted())
            },
        )?;
        Ok(OneStepSite {
            name: spec.name,
            function: spec.function,
            goal: spec.ty,
            outcome,
        })
    }

    /// Assess real candidate expressions for one ordinary linked site.
    /// Static size, numeric/mandatory, fixed property and measured resource
    /// fitness; joint and typeclass search retain explicit gates.
    fn linked_assessment<'registry>(
        &mut self,
        unit: &'registry CompiledUnit,
        timeout_ms: u32,
    ) -> Result<
        crate::synthesis_assessment::LinkedAssessment<'registry>,
        crate::search_walk::WalkError,
    > {
        if !unit.is_main || !unit.deferred.is_empty() {
            return Err(
                "candidate assessment requires one ordinary hole and no deferred work"
                    .to_string()
                    .into(),
            );
        }
        let linked = self.link_unit(unit).map_err(|e| format!("{e:?}"))?;
        let program = crate::synthesis_problem::without_main_placeholder(&linked.core)
            .map_err(|e| format!("{e:?}"))?;
        let top = crate::ast::Type::new(crate::ast::TypeNode::Top, crate::ast::default_location());
        let mut sites = crate::synthesis_problem::hole_specs(
            &linked.context,
            &program,
            &top,
            &mut self.fresh,
            &unit.registry,
            timeout_ms,
        )
        .map_err(|e| format!("{e:?}"))?;
        if sites.len() != 1 {
            return Err("candidate assessment requires exactly one linked site"
                .to_string()
                .into());
        }
        let spec = sites.pop().expect("single checked site");
        let property_plan = crate::property_sampling::prepare(
            &linked.context,
            &linked.core,
            &linked.metadata,
            &unit.registry,
            &self.fresh,
            timeout_ms,
        );
        crate::synthesis_assessment::LinkedAssessment::new(
            program,
            linked.context,
            spec,
            linked.metadata,
            property_plan,
            &unit.registry,
            timeout_ms,
            true,
        )
    }

    pub fn synthesis_assess_candidates(
        &mut self,
        unit: &CompiledUnit,
        candidates: &[crate::ast::Term],
        seed: &num_bigint::BigInt,
        capacity: Option<usize>,
        timeout_ms: u32,
    ) -> Result<crate::synthesis_assessment::AssessmentReport, crate::search_walk::WalkError> {
        use crate::search_walk::WalkError;
        use crate::search_worklist::Partial;
        use crate::synthesis_assessment::{AssessmentFault, AssessmentOutcome, AssessmentState};
        use crate::synthesis_typeclasses::{PreparationOptions, prepare_typeclass_components};
        let site = self.linked_assessment(unit, timeout_ms)?;
        let synthesis_scope = crate::synthesis_scope::prepare_scope(&site.site.ctx, &site.metadata);
        let components = prepare_typeclass_components(
            &synthesis_scope,
            &site.site.ty,
            &unit.registry,
            &mut self.fresh,
            PreparationOptions {
                exclude: &std::collections::HashSet::from([site.site.function.clone()]),
                owner: None,
                deadline: Some(
                    std::time::Instant::now() + std::time::Duration::from_millis(timeout_ms.into()),
                ),
                timeout_ms,
            },
        )?;
        let mut state =
            AssessmentState::new(site.has_goals, site.minimize.clone(), capacity, timeout_ms)?;
        let gate = |term: &crate::ast::Term| site.gate(&components.expand(term)?);
        let mut validate = |candidate: &crate::ast::Term,
                            fresh: &mut crate::name::FreshCounter,
                            registry: &crate::inductives::ConstructorRegistry,
                            ms: u32| {
            site.validate(
                &components
                    .expand(candidate)
                    .map_err(|e| AssessmentFault::Hard(e.into()))?,
                fresh,
                registry,
                ms,
            )
        };
        let mut evaluate = |candidate: &crate::ast::Term,
                            _: &mut crate::name::FreshCounter,
                            _: &crate::inductives::ConstructorRegistry,
                            ms: u32| {
            site.evaluate(
                &components
                    .expand(candidate)
                    .map_err(|e| AssessmentFault::Hard(e.into()))?,
                ms,
            )
        };
        let mut events = vec![];
        for term in candidates {
            let holes =
                crate::theorem_completion::get_holes(term).map_err(|_| WalkError::ResourceLimit)?;
            if !holes.is_empty() {
                events.push(AssessmentOutcome::Incomplete);
                continue;
            }
            let partial = Partial {
                term: term.clone(),
                holes: vec![],
                depth: 0,
                constraints: vec![],
                expected_type: Some(site.site.ty.clone()),
            };
            let event = state.assess(
                &partial,
                &components.context,
                &mut self.fresh,
                &unit.registry,
                Some(&gate),
                &mut validate,
                &mut evaluate,
            )?;
            let accepted = matches!(event, AssessmentOutcome::Accepted { .. });
            events.push(event);
            if accepted {
                break;
            }
        }
        let mut report = state.finish(events, seed)?;
        site.finish_typeclass_selection(
            &components,
            &mut report,
            &mut self.fresh,
            &unit.registry,
            timeout_ms,
        )?;
        Ok(report)
    }

    /// The full source eager fair grammar loop, connected to the same
    /// whole linked single-site ownership/type/CNF and runtime fitness
    /// gate. Typeclass aliases are exposed to the grammar but expanded before
    /// all linked checks and fitness; joint scheduling remains separate.
    pub fn synthesis_full_search(
        &mut self,
        unit: &CompiledUnit,
        seed: &num_bigint::BigInt,
        capacity: Option<usize>,
        options: crate::search_walk::FullSearchOptions,
        random: bool,
        lazy: bool,
    ) -> Result<crate::search_walk::FullSearchReport, crate::search_walk::WalkError> {
        self.synthesis_full_search_impl(unit, seed, capacity, options, random, lazy, None)
    }

    /// The real public TDSyn wrapper, with recursive context preparation
    /// before dictionary aliases and mandatory runtime validation.
    pub fn synthesis_public_tdsyn(
        &mut self,
        unit: &CompiledUnit,
        seed: &num_bigint::BigInt,
        expansion_seed: &num_bigint::BigInt,
        options: crate::search_walk::FullSearchOptions,
        random: bool,
        lazy: bool,
    ) -> Result<crate::search_walk::FullSearchReport, crate::search_walk::WalkError> {
        self.synthesis_full_search_impl(
            unit,
            seed,
            Some(4096),
            options,
            random,
            lazy,
            Some(expansion_seed),
        )
    }

    #[allow(clippy::too_many_arguments)]
    fn synthesis_full_search_impl(
        &mut self,
        unit: &CompiledUnit,
        seed: &num_bigint::BigInt,
        capacity: Option<usize>,
        options: crate::search_walk::FullSearchOptions,
        random: bool,
        lazy: bool,
        expansion_seed: Option<&num_bigint::BigInt>,
    ) -> Result<crate::search_walk::FullSearchReport, crate::search_walk::WalkError> {
        let site = self.linked_assessment(unit, options.timeout_ms)?;
        let mut walker = crate::search_walk::LazyWalker::new(expansion_seed.unwrap_or(seed))?;
        self.search_linked_tdsyn(
            unit,
            site,
            seed,
            capacity,
            options,
            random,
            lazy,
            expansion_seed.is_some(),
            &mut walker,
        )
    }

    #[allow(clippy::too_many_arguments)]
    fn search_linked_tdsyn(
        &mut self,
        unit: &CompiledUnit,
        site: crate::synthesis_assessment::LinkedAssessment<'_>,
        seed: &num_bigint::BigInt,
        capacity: Option<usize>,
        mut options: crate::search_walk::FullSearchOptions,
        random: bool,
        lazy: bool,
        public: bool,
        walker: &mut crate::search_walk::LazyWalker,
    ) -> Result<crate::search_walk::FullSearchReport, crate::search_walk::WalkError> {
        use crate::search_components::SkipPolicy;
        use crate::search_walk::{WalkError, full_enumerative_search, initial_partial};
        use crate::synthesis_assessment::AssessmentFault;
        use crate::synthesis_typeclasses::{PreparationOptions, prepare_typeclass_components};
        let mut policy = SkipPolicy {
            target: site.site.function.clone(),
            recursion: site
                .metadata
                .get(&site.site.function)
                .and_then(|m| m.recursion)
                .unwrap_or(false),
            unavailable: vec![],
        };
        options.recursive_guidance =
            crate::search_recursive::has_recursive_metric(&site.program, &policy.target);
        let mut prepared_at = std::time::Instant::now();
        let mut synthesis_scope =
            crate::synthesis_scope::prepare_scope(&site.site.ctx, &site.metadata);
        if public {
            (synthesis_scope, policy) = crate::search_recursive::prepare_context(
                &synthesis_scope,
                &site.program,
                &policy,
                &mut self.fresh,
                &unit.registry,
            )?;
            // Public source starts the alias-preparation allowance after
            // prepare_context; the older isolated fixture has its own seam.
            prepared_at = std::time::Instant::now();
        }
        let deadline = prepared_at
            .checked_add(options.budget)
            .ok_or(WalkError::ResourceLimit)?;
        let components = prepare_typeclass_components(
            &synthesis_scope,
            &site.site.ty,
            &unit.registry,
            &mut self.fresh,
            PreparationOptions {
                exclude: &std::collections::HashSet::from([policy.target.clone()]),
                owner: None,
                deadline: Some(deadline),
                timeout_ms: options.timeout_ms,
            },
        )?;
        options.budget = options.budget.saturating_sub(prepared_at.elapsed());
        let (ctx, policy) = if public {
            (components.context.snapshot(), policy)
        } else {
            crate::search_recursive::prepare_context(
                &components.context,
                &site.program,
                &policy,
                &mut self.fresh,
                &unit.registry,
            )?
        };
        let initial = initial_partial(&ctx, &site.site.ty, false, &mut self.fresh, &unit.registry)?;
        // The owner supplies the persistent expansion RNG. The per-walk
        // RNG and final Pareto choice use the configured seed.
        walker.reset_problem_cache();
        let gate = |term: &crate::ast::Term| site.gate(&components.expand(term)?);
        let mut validate = |candidate: &crate::ast::Term,
                            fresh: &mut crate::name::FreshCounter,
                            registry: &crate::inductives::ConstructorRegistry,
                            ms: u32| {
            let expanded = components
                .expand(candidate)
                .map_err(|e| AssessmentFault::Hard(e.into()))?;
            if public {
                site.validate_public(&expanded, fresh, registry, ms)
            } else {
                site.validate(&expanded, fresh, registry, ms)
            }
        };
        let mut evaluate = |candidate: &crate::ast::Term,
                            fresh: &mut crate::name::FreshCounter,
                            registry: &crate::inductives::ConstructorRegistry,
                            ms: u32| {
            let expanded = components
                .expand(candidate)
                .map_err(|e| AssessmentFault::Hard(e.into()))?;
            if public && site.guarded {
                let observed = site.validate_public(&expanded, fresh, registry, ms)?;
                if !observed.value || !observed.conclusive {
                    return Err(AssessmentFault::Invalid);
                }
            }
            site.evaluate(&expanded, ms)
        };
        let mut full = if random {
            crate::search_walk::full_random_search(
                walker,
                &ctx,
                &initial,
                &policy,
                &mut self.fresh,
                &unit.registry,
                options,
                seed,
                lazy,
                site.has_goals,
                site.minimize.clone(),
                capacity,
                Some(&gate),
                &mut validate,
                &mut evaluate,
            )
        } else {
            full_enumerative_search(
                walker,
                &ctx,
                &initial,
                &policy,
                &mut self.fresh,
                &unit.registry,
                options,
                seed,
                lazy,
                site.has_goals,
                site.minimize.clone(),
                capacity,
                Some(&gate),
                &mut validate,
                &mut evaluate,
            )
        }?;
        if public {
            site.finish_public_selection(
                &components,
                &mut full.report,
                &mut self.fresh,
                &unit.registry,
                options.timeout_ms,
            )?;
        } else {
            site.finish_typeclass_selection(
                &components,
                &mut full.report,
                &mut self.fresh,
                &unit.registry,
                options.timeout_ms,
            )?;
        }
        Ok(full)
    }

    /// One source judgment inventory and one backend RNG for the complete
    /// schedule. Independent owners see the original sketch, mutual members
    /// see the original sketch with current sibling fills.
    pub(crate) fn synthesis_owner_groups(
        &mut self,
        unit: &CompiledUnit,
        ordered: &[crate::synthesis_public::OwnerGroup],
        options: &crate::synthesis_public::SynthesisOptions<'_>,
    ) -> Result<
        Vec<(crate::name::Name, Option<crate::ast::Term>)>,
        crate::synthesis_public::SynthesisFailure,
    > {
        self.search_owner_groups(unit, ordered, options, false)
            .map(|report| report.mapping)
    }

    /// Diagnostic entry point for actual ordinary backend search over one
    /// closed scalar mutual group. It reports the real per-round joint gate
    /// separately from the source fallback's possibly rejected mapping.
    /// The public CLI uses this same narrow guarded objective-bearing route.
    pub fn synthesis_mutual_scalar_diagnostic(
        &mut self,
        unit: &CompiledUnit,
        options: &crate::synthesis_public::SynthesisOptions<'_>,
    ) -> Result<crate::owner_rounds::GroupSearchReport, crate::synthesis_public::SynthesisFailure>
    {
        use crate::{search_walk::WalkError, synthesis_public::SynthesisFailure};
        let linked = self
            .link_unit(unit)
            .map_err(|e| WalkError::from(format!("{e:?}")))?;
        let targets = crate::synthesis_problem::raw_hole_targets(&linked.core)
            .map_err(|e| WalkError::from(format!("{e:?}")))?;
        let groups = crate::synthesis_public::owner_groups(&linked.core, &targets);
        if groups.len() != 1
            || groups[0].len() < 2
            || targets.iter().any(|(_, holes)| holes.len() != 1)
            || groups[0].len() != targets.len()
        {
            return Err(SynthesisFailure::Unsupported(
                "objective-bearing mutual search requires one closed mutual owner group".into(),
            ));
        }
        self.search_owner_groups(unit, &groups, options, true)
    }

    fn search_owner_groups(
        &mut self,
        unit: &CompiledUnit,
        ordered: &[crate::synthesis_public::OwnerGroup],
        options: &crate::synthesis_public::SynthesisOptions<'_>,
        diagnostic_objectives: bool,
    ) -> Result<crate::owner_rounds::GroupSearchReport, crate::synthesis_public::SynthesisFailure>
    {
        use crate::{
            search_walk::{LazyWalker, WalkError},
            synthesis_public::SynthesisFailure,
        };
        if !unit.is_main || !unit.deferred.is_empty() || ordered.is_empty() {
            return Err(SynthesisFailure::Unverified(
                "incomplete independent synthesis input".into(),
            ));
        }
        let linked = self
            .link_unit(unit)
            .map_err(|e| WalkError::from(format!("{e:?}")))?;
        if !diagnostic_objectives
            && linked.metadata.functions.iter().any(|(_, m)| {
                m.goals.as_ref().is_some_and(|g| !g.is_empty())
                    || m.property.is_some()
                    || m.bounded_cnf.is_some()
            })
        {
            return Err(SynthesisFailure::Unsupported(
                "independent native search cannot score an open sibling sketch".into(),
            ));
        }
        let program = crate::synthesis_problem::without_main_placeholder(&linked.core)
            .map_err(|e| WalkError::from(format!("{e:?}")))?;
        let top = crate::ast::Type::new(crate::ast::TypeNode::Top, crate::ast::default_location());
        let specs = crate::synthesis_problem::hole_specs(
            &linked.context,
            &program,
            &top,
            &mut self.fresh,
            &unit.registry,
            options.timeout_ms,
        )
        .map_err(|e| WalkError::from(format!("{e:?}")))?;
        let specs = specs
            .into_iter()
            .map(|spec| (spec.name.clone(), spec))
            .collect::<std::collections::HashMap<_, _>>();
        // The factory seed initializes this RNG once for the lifetime of the
        // source TDSyn instance; do not re-seed for the second function.
        let mut walker = LazyWalker::new(options.tdsyn_expansion_seed)?;
        let mut mapping = Vec::new();
        let mut round_reports = Vec::new();
        let mut shared_metadata = linked.metadata.clone();
        let mut scheduled = HashSet::new();
        for group in ordered {
            let sites = group
                .iter()
                .map(|(owner, name)| {
                    if !scheduled.insert(name.clone()) {
                        return Err(SynthesisFailure::Unsupported(
                            "repeated hole identity".into(),
                        ));
                    }
                    let spec = specs.get(name).ok_or_else(|| {
                        SynthesisFailure::Unsupported(
                            "repeated hole identity or absent judgment".into(),
                        )
                    })?;
                    if &spec.function != owner {
                        return Err(SynthesisFailure::Unsupported("ambiguous hole owner".into()));
                    }
                    Ok(spec)
                })
                .collect::<Result<Vec<_>, SynthesisFailure>>()?;
            if sites.is_empty() {
                return Err(SynthesisFailure::Unverified("empty owner group".into()));
            }
            let originally_open = sites
                .iter()
                .map(|s| s.function.clone())
                .collect::<HashSet<_>>();
            if sites.len() == 1 {
                let spec = sites[0];
                mapping.push((
                    spec.name.clone(),
                    self.search_owner_site(
                        unit,
                        &linked,
                        &shared_metadata,
                        &program,
                        spec,
                        &originally_open,
                        options,
                        options.budget,
                        &mut walker,
                    )?,
                ));
                continue;
            }

            use crate::owner_rounds::{MemberResult, OwnerRounds, per_member_budget};
            let mut rounds = OwnerRounds::new(
                &sites
                    .iter()
                    .map(|s| (s.function.clone(), s.name.clone(), s.ty.clone()))
                    .collect::<Vec<_>>(),
            )?;
            if diagnostic_objectives
                && (!rounds.has_all_stubs()
                    || linked.metadata.functions.iter().any(|(_, m)| {
                        m.bounded_cnf.is_some()
                            || m.cluster.is_some()
                            || m.tactic_scripts.as_ref().is_some_and(|s| !s.is_empty())
                    }))
            {
                return Err(SynthesisFailure::Unsupported(
                    "objective-bearing mutual search requires scalar stubs and ordinary goals"
                        .into(),
                ));
            }
            let mut reports = Vec::new();
            let per_budget = per_member_budget(options.budget, sites.len());
            while !rounds.done() {
                for (i, spec) in sites.iter().enumerate() {
                    let sketch = rounds.sketch(&program, i)?;
                    let result = match self.search_owner_site(
                        unit,
                        &linked,
                        &shared_metadata,
                        &sketch,
                        spec,
                        &originally_open,
                        options,
                        per_budget,
                        &mut walker,
                    ) {
                        Ok(term) => MemberResult::Returned(term),
                        Err(SynthesisFailure::TdsynBudgetExhausted) => MemberResult::Failed,
                        Err(other) => return Err(other),
                    };
                    rounds.record(i, result)?;
                }
                reports.push(rounds.finish_round(
                    &program,
                    &linked.context,
                    &mut shared_metadata,
                    &unit.registry,
                    &mut self.fresh,
                    CheckOptions {
                        timeout_ms: options.timeout_ms,
                        source_path: None,
                        strict_decidable: options.strict_decidable,
                    },
                )?);
            }
            // Source fallback returns genuine fills even on exhaustion.
            // This mapping alone is NOT evidence that the joint gate passed.
            mapping.extend(rounds.mapping());
            round_reports.push(reports);
        }
        Ok(crate::owner_rounds::GroupSearchReport {
            mapping,
            rounds: round_reports,
        })
    }

    #[allow(clippy::too_many_arguments)]
    fn search_owner_site(
        &mut self,
        unit: &CompiledUnit,
        linked: &LinkedProgram,
        shared_metadata: &Metadata,
        program: &Term,
        spec: &crate::synthesis_problem::HoleSpec,
        originally_open: &HashSet<crate::name::Name>,
        options: &crate::synthesis_public::SynthesisOptions<'_>,
        budget: std::time::Duration,
        walker: &mut crate::search_walk::LazyWalker,
    ) -> Result<Option<Term>, crate::synthesis_public::SynthesisFailure> {
        use crate::{
            joint_assessment::{DriverKind, JointAssessment, JointRandomEnd},
            property_sampling::{PropertyPlan, TargetPropertyScope, prepare_for_targets},
            search_walk::{FullSearchOptions, WalkError},
            synthesis_assessment::{AssessmentOutcome, LinkedAssessment},
            synthesis_public::{OrdinaryBackend, SynthesisFailure},
        };
        let name = &spec.name;
        let spec = crate::synthesis_problem::HoleSpec {
            name: spec.name.clone(),
            function: spec.function.clone(),
            ty: spec.ty.clone(),
            ctx: spec.ctx.snapshot(),
        };
        // A true member uses the current filled sketch and its original
        // open-owner set, preserving shared metadata for other owners.
        // An objective-bearing sketch must not contain any unrelated or
        // unfilled sibling holes.
        let other_holes = crate::theorem_completion::get_holes(program)
            .map_err(|_| WalkError::ResourceLimit)?
            .into_iter()
            .any(|hole| hole != *name);
        if other_holes
            && shared_metadata.functions.iter().any(|(_, m)| {
                m.goals.as_ref().is_some_and(|g| !g.is_empty()) || m.property.is_some()
            })
        {
            return Err(SynthesisFailure::Unsupported(
                "objective-bearing owner search has an unfilled sibling".into(),
            ));
        }
        let plan = prepare_for_targets(
            &linked.context,
            program,
            shared_metadata,
            &unit.registry,
            &self.fresh,
            options.timeout_ms,
            TargetPropertyScope {
                selected: &HashSet::from([spec.function.clone()]),
                originally_open,
            },
        );
        let PropertyPlan::Ready { corpora } = &plan else {
            return Err(match plan {
                PropertyPlan::Unsupported { reason } => WalkError::Unsupported { reason },
                PropertyPlan::ResourceLimit => WalkError::ResourceLimit,
                PropertyPlan::Timeout => WalkError::Timeout,
                PropertyPlan::Ready { .. } => unreachable!(),
            }
            .into());
        };
        let started = std::time::Instant::now();
        let adapter_budget_ms = (budget.as_millis() / 5).min(2000) as u32;
        let mut metadata = shared_metadata.clone();
        let original_entry = metadata.get(&spec.function).cloned().unwrap_or_default();
        let adapted = crate::synthesis_examples::adapt_examples(
            program,
            &spec.function,
            &original_entry,
            corpora,
            &unit.registry,
            adapter_budget_ms,
        )?;
        if adapted.budget_exhausted {
            return Err(WalkError::Timeout.into());
        }
        if adapted.metadata != original_entry {
            *metadata.entry(&spec.function) = adapted.metadata;
        }
        let budget = budget.saturating_sub(started.elapsed());
        Ok(match options.backend {
            OrdinaryBackend::Tdsyn { random, both, lazy } => {
                let site = LinkedAssessment::new(
                    program.clone(),
                    linked.context.snapshot(),
                    spec,
                    metadata,
                    plan,
                    &unit.registry,
                    options.timeout_ms,
                    false,
                )?;
                let run = self.search_linked_tdsyn(
                    unit,
                    site,
                    options.seed,
                    Some(4096),
                    FullSearchOptions {
                        budget,
                        timeout_ms: options.timeout_ms,
                        both,
                        recursive_guidance: false,
                    },
                    random,
                    lazy,
                    true,
                    walker,
                )?;
                if run.report.selected.is_none()
                    && run.report.archive.is_empty()
                    && !run
                        .report
                        .events
                        .iter()
                        .any(|e| matches!(e, AssessmentOutcome::Accepted { .. }))
                {
                    return Err(SynthesisFailure::TdsynBudgetExhausted);
                }
                run.report.selected
            }
            OrdinaryBackend::Enumerative => {
                let site = JointAssessment::new(
                    program.clone(),
                    linked.context.snapshot(),
                    vec![spec],
                    metadata,
                    plan,
                    &unit.registry,
                    &mut self.fresh,
                    options.timeout_ms,
                    Some(budget),
                    DriverKind::SingleEnumerative,
                    false,
                )?;
                let site = if other_holes {
                    site.with_independent_siblings()?
                } else {
                    site
                };
                let run = site.single(options.seed, &mut self.fresh, 4096, 4096, 65536)?;
                if matches!(
                    run.end,
                    JointRandomEnd::AttemptLimit
                        | JointRandomEnd::PrefixLimit
                        | JointRandomEnd::ExpansionLimit
                        | JointRandomEnd::WorklistLimit
                ) {
                    return Err(SynthesisFailure::NativeGuard(run.end));
                }
                if run.report.names != [name.clone()] {
                    return Err(SynthesisFailure::Unverified(
                        "wrong independent FIFO target".into(),
                    ));
                }
                match run.report.selected {
                    None => None,
                    Some(mut terms) if terms.len() == 1 => terms.pop(),
                    _ => {
                        return Err(SynthesisFailure::Unverified(
                            "wrong independent FIFO arity".into(),
                        ));
                    }
                }
            }
            OrdinaryBackend::RandomSearch => {
                return Err(SynthesisFailure::Unsupported(
                    "random multi-hole search is joint".into(),
                ));
            }
        })
    }

    /// Assess fixed joint products against the actual whole linked program.
    pub fn synthesis_assess_joint_candidates(
        &mut self,
        unit: &CompiledUnit,
        candidates: &[Vec<crate::ast::Term>],
        seed: &num_bigint::BigInt,
        timeout_ms: u32,
    ) -> Result<crate::joint_assessment::JointAssessmentReport, crate::search_walk::WalkError> {
        if candidates.len() > 4096 {
            return Err(crate::search_walk::WalkError::ResourceLimit);
        }
        let site = self.prepare_native_search_assessment(
            unit,
            timeout_ms,
            None,
            crate::joint_assessment::DriverKind::Joint,
        )?;
        site.assess(candidates, seed, &mut self.fresh)
    }

    /// Actual native random joint search; finite prefix/attempt limits are
    /// explicit native guards, not claimed source wall-time equivalence.
    pub fn synthesis_joint_random_search(
        &mut self,
        unit: &CompiledUnit,
        seed: &num_bigint::BigInt,
        budget: std::time::Duration,
        timeout_ms: u32,
        max_attempts: usize,
        limit: usize,
    ) -> Result<crate::joint_assessment::JointRandomReport, crate::search_walk::WalkError> {
        if limit > 4096 || max_attempts > 4096 {
            return Err(crate::search_walk::WalkError::ResourceLimit);
        }
        let site = self.prepare_native_search_assessment(
            unit,
            timeout_ms,
            Some(budget),
            crate::joint_assessment::DriverKind::Joint,
        )?;
        site.random(seed, &mut self.fresh, max_attempts, limit)
    }

    /// One actual ordinary random or FIFO enumerative stream, validated
    /// and evaluated interleaved on the full linked program. Limits are
    /// native guards, not an assertion of exhaustive synthesis.
    #[allow(clippy::too_many_arguments)]
    pub fn synthesis_single_search(
        &mut self,
        unit: &CompiledUnit,
        seed: &num_bigint::BigInt,
        budget: std::time::Duration,
        timeout_ms: u32,
        random: bool,
        limit: usize,
        max_steps: usize,
        max_worklist: usize,
    ) -> Result<crate::joint_assessment::SingleSearchReport, crate::search_walk::WalkError> {
        use crate::joint_assessment::DriverKind;
        if limit > 4096 || max_steps > 4096 || max_worklist > 65536 {
            return Err(crate::search_walk::WalkError::ResourceLimit);
        }
        let kind = if random {
            DriverKind::SingleRandom
        } else {
            DriverKind::SingleEnumerative
        };
        let site = self.prepare_native_search_assessment(unit, timeout_ms, Some(budget), kind)?;
        site.single(seed, &mut self.fresh, limit, max_steps, max_worklist)
    }

    fn prepare_native_search_assessment<'a>(
        &mut self,
        unit: &'a CompiledUnit,
        timeout_ms: u32,
        budget: Option<std::time::Duration>,
        kind: crate::joint_assessment::DriverKind,
    ) -> Result<crate::joint_assessment::JointAssessment<'a>, crate::search_walk::WalkError> {
        if !unit.is_main || unit.remaining_holes.is_empty() || !unit.deferred.is_empty() {
            return Err(
                "joint assessment requires a main unit with ordinary holes and no deferred work"
                    .to_string()
                    .into(),
            );
        }
        let linked = self.link_unit(unit).map_err(|e| format!("{e:?}"))?;
        let program = crate::synthesis_problem::without_main_placeholder(&linked.core)
            .map_err(|e| format!("{e:?}"))?;
        let top = crate::ast::Type::new(crate::ast::TypeNode::Top, crate::ast::default_location());
        let holes = crate::synthesis_problem::hole_specs(
            &linked.context,
            &program,
            &top,
            &mut self.fresh,
            &unit.registry,
            timeout_ms,
        )
        .map_err(|e| format!("{e:?}"))?;
        let plan = crate::property_sampling::prepare(
            &linked.context,
            &linked.core,
            &linked.metadata,
            &unit.registry,
            &self.fresh,
            timeout_ms,
        );
        crate::joint_assessment::JointAssessment::new(
            program,
            linked.context,
            holes,
            linked.metadata,
            plan,
            &unit.registry,
            &mut self.fresh,
            timeout_ms,
            budget,
            kind,
            true,
        )
    }

    /// Native random product proposals over the actual linked source
    /// program. All sites share the surrounding ownership gate and one
    /// RNG; this does not evaluate fitness or assert full type validity.
    pub fn synthesis_joint_random_proposals(
        &mut self,
        unit: &CompiledUnit,
        seed: &num_bigint::BigInt,
        mut options: crate::search_walk::WalkOptions,
        max_attempts: usize,
        limit: usize,
    ) -> Result<crate::search_walk::JointWalkReport, crate::search_walk::WalkError> {
        use crate::search_components::SkipPolicy;
        use crate::search_walk::{JointRandomStream, JointSite, LazyWalker, WalkError};
        if !unit.is_main || unit.remaining_holes.is_empty() || !unit.deferred.is_empty() {
            return Err(
                "joint random requires a main unit with ordinary holes and no deferred work"
                    .to_string()
                    .into(),
            );
        }
        if limit > 4096 || max_attempts > 4096 {
            return Err(WalkError::ResourceLimit);
        }
        let linked = self.link_unit(unit).map_err(|e| format!("{e:?}"))?;
        let program = crate::synthesis_problem::without_main_placeholder(&linked.core)
            .map_err(|e| format!("{e:?}"))?;
        let top = crate::ast::Type::new(crate::ast::TypeNode::Top, crate::ast::default_location());
        let holes = crate::synthesis_problem::hole_specs(
            &linked.context,
            &program,
            &top,
            &mut self.fresh,
            &unit.registry,
            options.timeout_ms,
        )
        .map_err(|e| format!("{e:?}"))?;
        use crate::synthesis_typeclasses::{PreparationOptions, prepare_typeclass_components};
        let exclude = holes
            .iter()
            .map(|spec| spec.function.clone())
            .collect::<std::collections::HashSet<_>>();
        let prepared_at = std::time::Instant::now();
        let prep_deadline =
            prepared_at + std::time::Duration::from_millis(options.timeout_ms.into());
        // All sites are prepared in source target order before backend-specific
        // recursive context preparation; they share one deadline and allocator.
        let mut prepared = Vec::with_capacity(holes.len());
        for spec in holes {
            let scope = crate::synthesis_scope::prepare_scope(&spec.ctx, &linked.metadata);
            let components = prepare_typeclass_components(
                &scope,
                &spec.ty,
                &unit.registry,
                &mut self.fresh,
                PreparationOptions {
                    exclude: &exclude,
                    owner: Some(&spec.function),
                    deadline: Some(prep_deadline),
                    timeout_ms: options.timeout_ms,
                },
            )?;
            prepared.push((spec, components));
        }
        let remaining = prep_deadline.saturating_duration_since(std::time::Instant::now());
        options.timeout_ms =
            u32::try_from(remaining.as_millis()).map_err(|_| WalkError::ResourceLimit)?;
        if options.timeout_ms == 0 {
            return Err(WalkError::Timeout);
        }
        let mut sites = vec![];
        for (spec, components) in prepared {
            let policy = SkipPolicy {
                target: spec.function.clone(),
                recursion: linked
                    .metadata
                    .get(&spec.function)
                    .and_then(|m| m.recursion)
                    .unwrap_or(false),
                unavailable: vec![],
            };
            let (context, policy) = crate::search_recursive::prepare_context(
                &components.context,
                &program,
                &policy,
                &mut self.fresh,
                &unit.registry,
            )?;
            sites.push(JointSite {
                name: spec.name,
                goal: spec.ty,
                context,
                policy,
                components,
            });
        }
        let mut stream = JointRandomStream::new(
            &sites,
            &program,
            &linked.context,
            &mut self.fresh,
            &unit.registry,
            options,
            max_attempts,
        )?;
        let mut walker = LazyWalker::new(seed)?;
        let mut result = vec![];
        let mut raw = vec![];
        for _ in 0..limit {
            let Some(terms) =
                stream.next_candidate(&mut walker, &mut self.fresh, &unit.registry)?
            else {
                break;
            };
            result.push(stream.expanded_product(&terms)?);
            raw.push(terms);
        }
        Ok(crate::search_walk::JointWalkReport {
            products: result,
            raw_products: raw,
            attempts: stream.attempted(),
        })
    }

    /// Prepare the fixed property corpus from the real linked sketch
    /// without requiring that a different joint SMT backend encode it.
    pub fn synthesis_property_plan(
        &mut self,
        unit: &CompiledUnit,
        timeout_ms: u32,
    ) -> Result<crate::property_sampling::PropertyPlan, String> {
        self.synthesis_property_plan_with_backends(
            unit,
            timeout_ms,
            &[crate::property_sampling::InputBackend::RandomSearch],
        )
    }

    pub fn synthesis_property_plan_with_backends(
        &mut self,
        unit: &CompiledUnit,
        timeout_ms: u32,
        backends: &[crate::property_sampling::InputBackend],
    ) -> Result<crate::property_sampling::PropertyPlan, String> {
        if !unit.is_main || unit.remaining_holes.is_empty() || !unit.deferred.is_empty() {
            return Err(
                "property corpus requires a main unit with ordinary holes and no deferred work"
                    .into(),
            );
        }
        let linked = self.link_unit(unit).map_err(|e| format!("{e:?}"))?;
        Ok(crate::property_sampling::prepare_with_backends(
            &linked.context,
            &linked.core,
            &linked.metadata,
            &unit.registry,
            &self.fresh,
            timeout_ms,
            backends,
        ))
    }

    /// Search actual shared models and independently check each decoded
    /// program. Neither a model nor a successful refinement/ownership check
    /// is a runtime specification or fitness result.
    pub fn synthesis_search(
        &mut self,
        unit: &CompiledUnit,
        lexical_only: bool,
        max_models: usize,
        timeout_ms: u32,
    ) -> Result<crate::synthesis_problem::CheckedSearch, crate::synthesis_problem::ProblemError>
    {
        let problem = self.synthesis_problem(unit, lexical_only, timeout_ms)?;
        let linked = self
            .link_unit(unit)
            .map_err(|e| crate::synthesis_problem::ProblemError::Unsupported(format!("{e:?}")))?;
        let top = crate::ast::Type::new(crate::ast::TypeNode::Top, crate::ast::default_location());
        Ok(crate::synthesis_problem::checked_search(
            &linked.context,
            &linked.core,
            &top,
            (problem, &linked.metadata),
            (max_models, timeout_ms),
            &mut self.fresh,
            &unit.registry,
        ))
    }

    /// Validate an explicitly supplied candidate against the actual checked
    /// linked sketch, including the supported scalar runtime specifications.
    pub fn synthesis_candidate(
        &mut self,
        unit: &CompiledUnit,
        lexical_only: bool,
        terms: &[crate::ast::Term],
        timeout_ms: u32,
    ) -> Result<crate::synthesis_problem::CandidateCheck, crate::synthesis_problem::ProblemError>
    {
        let problem = self.synthesis_problem(unit, lexical_only, timeout_ms)?;
        let linked = self
            .link_unit(unit)
            .map_err(|e| crate::synthesis_problem::ProblemError::Unsupported(format!("{e:?}")))?;
        let top = crate::ast::Type::new(crate::ast::TypeNode::Top, crate::ast::default_location());
        Ok(crate::synthesis_problem::check_candidate(
            &linked.context,
            &linked.core,
            &top,
            (&problem, terms, &linked.metadata),
            &mut self.fresh,
            &unit.registry,
            timeout_ms,
        ))
    }

    pub fn clear_units(&mut self) {
        self.modules.clear();
        self.source.clear_import_cache();
    }
    pub fn cached_module(&self, name: &str) -> Option<&CompiledUnit> {
        self.modules.get(name).map(Rc::as_ref)
    }
    fn begin(&mut self, options: &CompileOptions, from_file: bool) {
        self.compile_output.clear();
        self.persist_this_request = from_file
            && options.use_cache
            && !self.source.options.package_only_imports
            && self.source.source_overrides.is_empty();
        self.source.clear_import_cache();
        self.active.clear();
        self.work = 0;
        self.constructors.clear();
        self.classes.clear();
        if !options.use_cache || self.source.options.package_only_imports {
            self.modules.clear();
        }
    }
    pub fn compile_file(&mut self, path: &Path, options: CompileOptions) -> CompileOutcome {
        self.begin(&options, true);
        let path = match canonical_source_path(&self.source.cwd, path, false) {
            Ok(p) => p,
            Err(e) => return CompileOutcome::issue(Issue::unsupported("source", e)),
        };
        let module = path
            .file_stem()
            .and_then(|n| n.to_str())
            .unwrap_or("Main")
            .to_owned();
        let module = options.module_path.as_deref().unwrap_or(&module);
        self.compile_path(&path, module, &options, 0)
    }
    pub fn compile_program(
        &mut self,
        source: &str,
        filename: &str,
        options: CompileOptions,
    ) -> CompileOutcome {
        self.begin(&options, false);
        let path = if filename == "<stdin>" {
            PathBuf::from(filename)
        } else {
            match canonical_source_path(&self.source.cwd, Path::new(filename), false) {
                Ok(p) => p,
                Err(e) => return CompileOutcome::issue(Issue::unsupported("source", e)),
            }
        };
        let module = path
            .file_stem()
            .and_then(|n| n.to_str())
            .filter(|n| *n != "<stdin>")
            .unwrap_or("Main")
            .to_owned();
        let module = options.module_path.as_deref().unwrap_or(&module);
        self.compile_text(source, &path, module, &options, 0)
    }
    fn cache_valid(&mut self, u: &CompiledUnit, path: &Path, hash: &str) -> bool {
        if u.source.path != path || u.source.hash != hash {
            return false;
        }
        for (module, old) in &u.dependency_sources {
            let Ok(Some(current)) = self.source.resolve_module_source(module) else {
                return false;
            };
            if current != old.path {
                return false;
            }
            let Ok(contents) = self.source.read_source(&current) else {
                return false;
            };
            if source_hash(&contents) != old.hash {
                return false;
            }
            if !self.modules.get(module).is_some_and(|d| &d.source == old) {
                return false;
            }
        }
        true
    }
    fn restore_registry(&mut self, unit: &CompiledUnit) {
        // Only actual local declarations of cached units, not arbitrary
        // metadata from a supplied import interface.
        for decl in &unit.inductive_decls {
            let name = decl.name.pretty();
            if let Some(ctors) = unit.registry.groups.get(name) {
                let fields = ctors
                    .iter()
                    .filter_map(|c| unit.registry.fields.get(c).map(|f| (c.clone(), f.clone())))
                    .collect();
                self.constructors.register_constructors(
                    name,
                    ctors.clone(),
                    unit.registry.type_param_count(name),
                    fields,
                );
            }
            if let Some(measures) = unit.registry.measures.get(name) {
                self.constructors.register_measures(
                    name,
                    measures.clone(),
                    unit.registry.structural_measures(name).to_vec(),
                );
            }
        }
    }
    fn compile_path(
        &mut self,
        path: &Path,
        module: &str,
        options: &CompileOptions,
        depth: usize,
    ) -> CompileOutcome {
        let text = match self.source.read_source(path) {
            Ok(s) => s,
            Err(e) => return CompileOutcome::issue(Issue::unsupported("source", e)),
        };
        self.compile_text(&text, path, module, options, depth)
    }
    fn compile_text(
        &mut self,
        text: &str,
        path: &Path,
        module: &str,
        options: &CompileOptions,
        depth: usize,
    ) -> CompileOutcome {
        self.work += 1;
        if depth > 64 || self.work > 4096 {
            return CompileOutcome::issue(Issue::new(
                "imports",
                "ResourceLimit",
                "module compilation resource limit",
                None,
            ));
        }
        if self.active.contains(path) {
            return CompileOutcome::issue(Issue::new(
                "imports",
                "CyclicImport",
                "cyclic source import",
                None,
            ));
        }
        let digest = source_hash(text);
        if !options.is_main
            && options.use_cache
            && path != Path::new("<stdin>")
            && let Some(u) = self.modules.get(module).cloned()
            && self.cache_valid(&u, path, &digest)
        {
            for (name, _) in &u.dependency_sources {
                if let Some(dep) = self.modules.get(name).cloned() {
                    self.restore_registry(&dep);
                }
            }
            self.restore_registry(&u);
            return CompileOutcome::unit(u);
        }
        let artifact_key = if self.persist_this_request
            && self.artifacts.is_some()
            && !options.is_main
            && options.use_cache
            && path != Path::new("<stdin>")
        {
            Some(ArtifactKey {
                source: SourceIdentity {
                    path: path.to_path_buf(),
                    hash: digest.clone(),
                },
                module: module.into(),
                fresh_before: DecimalInt(self.fresh.count().clone()),
                constructors_before: self.constructors.clone(),
                dependencies: vec![],
                main_hole: options.is_main_hole.unwrap_or(false),
                timeout_ms: options.timeout_ms,
                session_smt_timeout_ms: self.source.options.smt_timeout_ms,
                session_smt_rlimit: self.source.options.smt_rlimit,
                session_cache_limit: self.source.options.cache_limit,
            })
        } else {
            None
        };
        let attempted = artifact_key.is_some();
        let candidate = artifact_key
            .as_ref()
            .and_then(|key| self.artifacts.as_ref()?.candidate(key));
        let mut attempt = ArtifactAttempt {
            key: artifact_key,
            candidate,
            hit: false,
        };
        if let Some(restored) = attempt.restore(&mut self.fresh) {
            // A leaf hit may skip parsing. Non-leaf candidates have a
            // different key and are not reusable until real imports run.
            self.constructors = restored.unit.registry.clone();
            self.classes = restored.classes;
            let unit = Rc::new(restored.unit);
            self.modules.insert(module.into(), unit.clone());
            self.artifacts
                .as_mut()
                .expect("active store")
                .record_lookup(true);
            return CompileOutcome::unit(unit);
        }
        let identity = SourceIdentity {
            path: path.to_path_buf(),
            hash: digest,
        };
        self.active.insert(path.to_path_buf());
        let res = self.compile_uncached(text, &identity, module, options, depth, &mut attempt);
        self.active.remove(path);
        if attempted && let Some(store) = &mut self.artifacts {
            store.record_lookup(attempt.hit);
        }
        if res.accepted() && !options.is_main && path != Path::new("<stdin>") {
            let u = res.unit.as_ref().expect("accepted unit");
            if u.artifact_eligible
                && !attempt.hit
                && let Some(key) = attempt.key
                && let Some(store) = &mut self.artifacts
            {
                store.write(
                    key,
                    u,
                    DecimalInt(self.fresh.count().clone()),
                    &self.classes,
                );
            }
            self.modules.insert(module.into(), u.clone());
        }
        res
    }
    fn collect_imports(
        &mut self,
        p: &Program,
        options: &CompileOptions,
        depth: usize,
    ) -> Result<Vec<(String, Rc<CompiledUnit>)>, CompileOutcome> {
        let imports = file_imports(p);
        let mut errors = vec![];
        let mut paths = HashMap::new();
        for imp in &imports {
            match self.source.resolve_import_path(imp) {
                Ok(Some(path)) => {
                    paths.insert(imp.module_path.clone(), path);
                }
                Ok(None) => errors.push(missing(
                    imp,
                    &self.source.search_containers().unwrap_or_default(),
                )),
                Err(e) => errors.push(Issue::unsupported("imports", e)),
            }
        }
        if !errors.is_empty() {
            return Err(CompileOutcome::issues(errors));
        }
        let mut pending: Vec<_> = imports.iter().map(|i| i.module_path.clone()).collect();
        let mut seen = HashSet::new();
        let mut units = vec![];
        let mut failures = HashMap::new();
        let dep_options = CompileOptions {
            is_main: false,
            is_main_hole: None,
            strict_decidable: false,
            use_cache: true,
            ..options.clone()
        };
        while let Some(module) = pending.pop() {
            if !seen.insert(module.clone()) {
                continue;
            }
            let path = if let Some(p) = paths.get(&module) {
                p.clone()
            } else {
                match self.source.resolve_module_source(&module) {
                    Ok(Some(p)) => p,
                    _ => {
                        return Err(CompileOutcome::issue(Issue::new(
                            "imports",
                            "ModuleNotFoundAeonError",
                            module,
                            None,
                        )));
                    }
                }
            };
            // The recursively compiled source cache is separate from the
            // order of the dependency dictionary used by desugaring.
            let r = self.compile_path(&path, &module, &dep_options, depth + 1);
            if !r.accepted() {
                let mut problems = r.errors;
                if let Some(u) = r.unit {
                    problems.extend(u.deferred.iter().map(|reason| {
                        CompileProblem::Issue(Issue::new(
                            "imports",
                            "Unsupported",
                            reason.clone(),
                            None,
                        ))
                    }));
                }
                failures.insert(module, problems);
                continue;
            }
            let u = r.unit.expect("successful dependency");
            pending.extend(u.dependencies.iter().cloned());
            units.push((module, u));
        }
        if !failures.is_empty() {
            // Source compiles the pending dictionary LIFO, but reports
            // rejected direct imports in the original declaration order.
            let mut problems = vec![];
            for imp in imports {
                if let Some(errs) = failures.get(&imp.module_path) {
                    problems.extend(errs.iter().cloned());
                }
            }
            if problems.is_empty() {
                return Err(CompileOutcome::issue(Issue::new(
                    "imports",
                    "Unsupported",
                    "transitive import failed",
                    None,
                )));
            }
            return Err(CompileOutcome::problems(problems));
        }
        Ok(units)
    }
    fn compile_uncached(
        &mut self,
        text: &str,
        identity: &SourceIdentity,
        module: &str,
        options: &CompileOptions,
        depth: usize,
        artifact: &mut ArtifactAttempt,
    ) -> CompileOutcome {
        let Some(filename) = identity.path.to_str() else {
            return CompileOutcome::issue(Issue::new(
                "source",
                "IOError",
                "non-UTF-8 source path",
                None,
            ));
        };
        self.classes.clear();
        let raw = match parse_program(text, filename, &mut self.fresh) {
            Ok(p) => p,
            Err(e) => return CompileOutcome::issue(syntax_issue(e, text, filename)),
        };
        // Decorators may read external files, and theorems must run their
        // proof checks. Ordinary units with these anywhere in their graph
        // are conservatively excluded from persistence.
        let own_artifact_eligible = !options.is_main
            && raw
                .definitions
                .iter()
                .chain(
                    raw.inductive_decls
                        .iter()
                        .flat_map(|decl| decl.constructors.iter().chain(decl.measures.iter())),
                )
                .all(|d| d.decorators.is_empty() && !d.is_theorem);
        let class_decls = raw.class_decls.clone();
        let instance_decls = raw.instance_decls.clone();
        let dependencies: Vec<_> = file_imports(&raw)
            .iter()
            .map(|i| i.module_path.clone())
            .collect();
        let units = match self.collect_imports(&raw, options, depth) {
            Ok(u) => u,
            Err(e) => return e,
        };
        let artifact_eligible =
            own_artifact_eligible && units.iter().all(|(_, u)| u.artifact_eligible);
        if !artifact_eligible {
            artifact.key = None;
        } else if !units.is_empty()
            && let Some(key) = &mut artifact.key
        {
            // A dependent artifact can only skip elaboration/lowering after
            // obtaining the actual current imports, in their source order.
            // Recompute the complete bound unit fingerprints as well as
            // paths and hashes; same source spelling is insufficient.
            let inputs = units
                .iter()
                .map(|(name, unit)| DependencyInput::from_unit(name, unit))
                .collect::<Option<Vec<_>>>();
            if let Some(inputs) = inputs {
                key.dependencies = inputs;
                key.fresh_before = DecimalInt(self.fresh.count().clone());
                key.constructors_before = self.constructors.clone();
                if let Some(restored) = artifact.restore(&mut self.fresh) {
                    self.constructors = restored.unit.registry.clone();
                    self.classes = restored.classes;
                    return CompileOutcome::unit(Rc::new(restored.unit));
                }
            } else {
                artifact.key = None;
            }
        }
        let imported: Vec<_> = units
            .iter()
            .flat_map(|(_, u)| u.inductive_decls.clone())
            .collect();
        let mut interfaces = DependencyInterfaces::default();
        for (n, u) in &units {
            interfaces.insert(n.clone(), u.interface());
        }
        let p = match surface_prepare::prepare_program(&raw, &imported, &mut self.fresh) {
            Ok(p) => p,
            Err(e) => return CompileOutcome::issue(preparation_issue(e)),
        };
        let theorem_names: Vec<_> = p
            .definitions
            .iter()
            .filter(|d| d.is_theorem)
            .map(|d| d.name.pretty().to_owned())
            .collect();
        let prefix = (!options.is_main).then(|| interface::export_prefix(module));
        let cwd = self.source.cwd.clone();
        let mut desugared = match (DesugarSession {
            source: &mut self.source,
            constructors: &mut self.constructors,
            classes: &mut self.classes,
            fresh: &mut self.fresh,
        })
        .desugar(
            &p,
            DesugarOptions {
                is_main_hole: options.is_main_hole.unwrap_or(options.is_main),
                module_export_name: prefix.as_deref(),
                dependencies: &interfaces,
            },
            &mut vec![],
            |n| {
                std::fs::read_to_string(cwd.join(n))
                    .map(|s| s.replace("\r\n", "\n").replace('\r', "\n"))
                    .map_err(|e| DecoratorError::new("IOError", e.to_string()))
            },
        ) {
            Ok(d) => d,
            Err(e) => return CompileOutcome::issue(desugar_issue(e)),
        };
        if let Err(e) = surface_prepare::bind_desugared(&mut desugared, &mut self.fresh) {
            return CompileOutcome::issue(Issue::unsupported("binding", e));
        }
        let sugar = interface::sugar_types_from_spine(&desugared.program);
        let term = match elaborate(
            &desugared.elabcontext,
            &desugared.program,
            &mut self.fresh,
            &self.classes,
        ) {
            Ok(t) => t,
            Err(e) => return CompileOutcome::issues(e),
        };
        let before = match Lowerer::new(&mut self.fresh, &self.constructors)
            .lower_context(&desugared.elabcontext)
        {
            Ok(c) => TypingContext::from_initialized_scope(c),
            Err(e) => return CompileOutcome::issue(lower_issue(e)),
        };
        if let Err(e) = Precheck::new(
            &mut self.fresh,
            &self.constructors,
            options.timeout_ms,
            Some(filename),
        )
        .check(&term, &before)
        {
            return CompileOutcome::issue(match e {
                PreconditionError::Call {
                    function,
                    predicate,
                    loc,
                    ..
                } => Issue::new(
                    "preconditions",
                    "RefinementPreconditionError",
                    format!("{function}: {predicate}"),
                    loc,
                ),
                e => Issue::unsupported("preconditions", e),
            });
        }
        let direct: Vec<_> = dependencies
            .iter()
            .filter_map(|n| units.iter().find(|(k, _)| k == n).map(|(_, u)| u))
            .collect();
        let dep_terms: Vec<_> = direct.iter().map(|u| u.core_spine.clone()).collect();
        let (term, output, deferred) = match has_user_hole(&term) {
            Ok(true) if !options.is_main && theorem_names.is_empty() => {
                return CompileOutcome::issue(hole_issue(filename));
            }
            Ok(true) => (term, String::new(), vec![]),
            Ok(false) => {
                let folded = Folder::new(&term, &dep_terms, &self.constructors, &mut self.fresh)
                    .run_observed();
                let observed = match &folded {
                    Ok(r) => &r.output,
                    Err(e) => &e.output,
                };
                if let Err(issue) = self.record_output(observed) {
                    return CompileOutcome::issue(issue);
                }
                match folded {
                    Ok(r) => (r.term, r.output, r.deferred),
                    Err(e) if matches!(e.error, FoldError::OpenHole) => {
                        return CompileOutcome::issue(hole_issue(filename));
                    }
                    Err(e) => {
                        return CompileOutcome::issue(Issue::unsupported(
                            "refinement_execution",
                            e.error,
                        ));
                    }
                }
            }
            Err(e) => return CompileOutcome::issue(Issue::unsupported("refinement_execution", e)),
        };
        let mut lower = Lowerer::new(&mut self.fresh, &self.constructors);
        let c = match lower.lower_context(&desugared.elabcontext) {
            Ok(c) => c,
            Err(e) => return CompileOutcome::issue(lower_issue(e)),
        };
        let core = match lower.lower_to_core(&term) {
            Ok(t) => t,
            Err(e) => return CompileOutcome::issue(lower_issue(e)),
        };
        let (c, core) = match bind_ids(&c, &core, &mut self.fresh) {
            Ok(v) => v,
            Err(e) => return CompileOutcome::issue(Issue::unsupported("binding", e)),
        };
        let ctx = TypingContext::from_initialized_scope(c);
        let core = populate_mutual_companions(&core);
        let core = match theorem_completion::complete_theorems(
            &core,
            &ctx,
            &theorem_names,
            &desugared.metadata,
            prefix.as_deref(),
            &mut self.fresh,
            &self.constructors,
            options.timeout_ms,
        ) {
            Ok(c) => c,
            Err(e) => {
                return CompileOutcome::problems(vec![proof_issue(e)]);
            }
        };
        let holes = match theorem_completion::get_holes(&core) {
            Ok(h) => h,
            Err(e) => return CompileOutcome::issue(Issue::unsupported("theorem_completion", e)),
        };
        if !options.is_main && !holes.is_empty() {
            return CompileOutcome::issue(hole_issue(filename));
        }
        // Main includes real imported bodies already. A theorem library
        // must independently check actual dependencies rather than silently
        // skipping bodies based on unverified interface signatures.
        let top = Type::new(TypeNode::Top, default_location());
        let mut diagnostics = vec![];
        let mut warnings = vec![];
        let mut false_parameter_warnings = vec![];
        if options.is_main {
            let report = CheckedCore::check(
                &ctx,
                &core,
                &top,
                &mut self.fresh,
                &self.constructors,
                CheckOptions {
                    timeout_ms: options.timeout_ms,
                    source_path: Some(filename),
                    // Strict decidability is a driver policy, not a
                    // failed source-unit type check. Preserve exports.
                    strict_decidable: false,
                },
            );
            diagnostics = report.diagnostics;
            warnings = report.decidability_warnings;
            false_parameter_warnings = report.false_parameter_warnings;
        } else if !theorem_names.is_empty() {
            let order = self.order(&dependencies);
            let deps: Vec<_> = order.iter().filter_map(|n| self.modules.get(n)).collect();
            let linked = module_link::link_rec_spines(deps.iter().map(|u| &u.core_spine), &core);
            let dep_names: HashSet<_> = deps.iter().flat_map(|u| u.exported_names()).collect();
            let linked_ctx = module_link::link_typing_context(
                deps.iter().map(|u| &u.typing_ctx),
                &ctx,
                &dep_names,
            );
            diagnostics = check_type_errors(
                &linked_ctx,
                &linked,
                &top,
                &mut self.fresh,
                &self.constructors,
                options.timeout_ms,
            );
            if !diagnostics.is_empty() {
                return CompileOutcome::diagnostics(diagnostics);
            }
        }
        let mut exports = vec![];
        if diagnostics.is_empty() {
            exports = match interface::exports_from_spine(
                &core,
                &p.definitions,
                prefix.as_deref(),
                &sugar,
            ) {
                Ok(e) => e,
                Err(e) => return CompileOutcome::issue(Issue::unsupported("exports", e)),
            };
            if let Some(prefix) = &prefix {
                interface::add_inductive_member_aliases(
                    &mut exports,
                    &desugared.local_inductive_decls,
                    prefix,
                );
                interface::filter_exports(&mut exports, &p.definitions, prefix, &p.export_names);
                for (module, members) in &p.reexports {
                    let Some((_, u)) = units.iter().find(|(n, _)| n == module) else {
                        continue;
                    };
                    for member in members {
                        if interface::find_export(&exports, member).is_some() {
                            return CompileOutcome::issue(Issue::new(
                                "exports",
                                "ValueError",
                                format!("duplicate exported name '{member}'"),
                                None,
                            ));
                        }
                        let Some(e) = interface::find_export(&u.exports, member) else {
                            return CompileOutcome::issue(Issue::new(
                                "exports",
                                "ValueError",
                                format!("cannot re-export '{member}' from '{module}'"),
                                None,
                            ));
                        };
                        interface::set_export(&mut exports, member.clone(), e.clone());
                    }
                }
            }
            if let Err(e) = interface::export_uninterpreted(&mut exports, &ctx, prefix.as_deref()) {
                return CompileOutcome::issue(Issue::unsupported("exports", e));
            }
        }
        let qualified_scope = if options.is_main {
            QualifiedScope::default()
        } else {
            interface::qualified_scope(&exports, module)
        };
        let mut dependency_sources = vec![];
        for u in &direct {
            for (n, s) in &u.dependency_sources {
                set_source(&mut dependency_sources, n.clone(), s.clone());
            }
            set_source(
                &mut dependency_sources,
                u.module_path.clone(),
                u.source.clone(),
            );
        }
        let constructor_defs = interface::module_constructor_defs(
            &desugared.local_inductive_decls,
            &desugared.constructor_defs,
            prefix.as_deref(),
        );
        let mut source_metadata = desugared.metadata;
        let metadata = if options.is_main && diagnostics.is_empty() {
            match complete_core_metadata(&mut source_metadata) {
                Ok(metadata) => metadata,
                Err(e) => {
                    return CompileOutcome::issue(Issue::new(
                        "core_decorators",
                        e.category,
                        e.message,
                        e.loc,
                    ));
                }
            }
        } else {
            // The source library and failed main units publish no final
            // metadata. Preserve the source queue for tooling/real linking.
            Metadata::default()
        };
        let unit = Rc::new(CompiledUnit {
            module_path: module.into(),
            source: identity.clone(),
            core_spine: core,
            typing_ctx: ctx,
            source_metadata,
            metadata,
            type_decls: p.type_decls,
            inductive_decls: desugared.local_inductive_decls,
            class_decls,
            instance_decls,
            constructor_to_type: desugared.constructor_to_type,
            constructor_defs,
            exports,
            qualified_scope,
            dependencies,
            dependency_sources,
            registry: self.constructors.clone(),
            is_main: options.is_main,
            body_checked: (options.is_main || !theorem_names.is_empty())
                && diagnostics.is_empty()
                && holes.is_empty()
                && deferred.is_empty(),
            remaining_holes: holes,
            deferred,
            artifact_eligible,
            output,
        });
        if options.is_main && options.strict_decidable && diagnostics.is_empty() {
            diagnostics.extend(
                warnings
                    .iter()
                    .cloned()
                    .map(|warning| Diagnostic::Undecidable { warning }),
            );
        }
        CompileOutcome {
            unit: Some(unit),
            errors: diagnostics
                .into_iter()
                .map(CompileProblem::Diagnostic)
                .collect(),
            warnings,
            false_parameter_warnings,
        }
    }
    /// New independent display allocator seeded after real checking. It
    /// cannot reserve names in the authoritative compiler or affect proofs.
    pub fn display_counter(&self) -> FreshCounter {
        let mut display = FreshCounter::default();
        let _ = display.advance_to(self.fresh.count());
        display
    }
    /// Read only a source file tracked by this compilation. SourceSession
    /// resolves the same current editor overlay and newline behavior as
    /// compilation; an unrelated diagnostic path cannot trigger a read.
    pub fn diagnostic_excerpt(&mut self, location: &Location) -> Option<String> {
        let Location::File { file, .. } = location else {
            return None;
        };
        let path = Path::new(file);
        if !self.source.source_paths.contains(path) {
            return None;
        }
        let source = self.source.read_source(path).ok()?;
        crate::vc_display::source_excerpt(location, &source, file)
    }
    fn order(&self, roots: &[String]) -> Vec<String> {
        let graph = self
            .modules
            .iter()
            .map(|(n, u)| (n.clone(), u.dependencies.clone()))
            .collect();
        dependency_order(roots.iter().map(String::as_str), &graph)
    }
    pub fn link_unit(&self, unit: &CompiledUnit) -> Result<LinkedProgram, LinkError> {
        if unit.is_main {
            // Source _link_compiled_unit applies from its source metadata
            // again, including error-path main units used by tooling.
            let mut metadata = unit.source_metadata.clone();
            apply_core_decorators(&mut metadata).map_err(|e| LinkError::CoreDecorator {
                category: e.category,
                message: e.message,
            })?;
            return Ok(LinkedProgram {
                core: unit.core_spine.clone(),
                context: unit.typing_ctx.snapshot(),
                metadata,
                dependency_order: self.order(&unit.dependencies),
            });
        }
        let order = self.order(&unit.dependencies);
        // Link only units whose identities are recorded in the source
        // snapshot. No accepting stale/imported arbitrary artifacts here.
        let mut deps = vec![];
        for name in &order {
            let Some(u) = self.modules.get(name) else {
                return Err(LinkError::MissingDependency(name.clone()));
            };
            if !unit
                .dependency_sources
                .iter()
                .any(|(n, s)| n == name && s == &u.source)
            {
                return Err(LinkError::StaleDependency(name.clone()));
            }
            deps.push(u);
        }
        if order.len() != unit.dependency_sources.len() {
            return Err(LinkError::IncompleteDependencySet);
        }
        let core = module_link::reconcile_linked_names(&module_link::link_rec_spines(
            deps.iter().map(|u| &u.core_spine),
            &unit.core_spine,
        ))?;
        let dep_names = deps.iter().flat_map(|u| u.exported_names()).collect();
        let context = module_link::link_typing_context(
            deps.iter().map(|u| &u.typing_ctx),
            &unit.typing_ctx,
            &dep_names,
        );
        let metadata = module_link::merge_metadata(
            deps.iter()
                .map(|u| &u.metadata)
                .chain(std::iter::once(&unit.metadata)),
        );
        Ok(LinkedProgram {
            core,
            context,
            metadata,
            dependency_order: order,
        })
    }
}
fn set_source(parts: &mut Vec<(String, SourceIdentity)>, name: String, source: SourceIdentity) {
    if let Some((_, old)) = parts.iter_mut().find(|(n, _)| n == &name) {
        *old = source;
    } else {
        parts.push((name, source));
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::sync::atomic::{AtomicUsize, Ordering};
    static NEXT: AtomicUsize = AtomicUsize::new(0);
    struct Fixture(PathBuf);
    impl Fixture {
        fn new() -> Self {
            // PID reuse after an interrupted test process can leave an
            // old fixture behind. Never delete or reuse an existing path.
            loop {
                let path = std::env::temp_dir().join(format!(
                    "aeon-compiler-unit-{}-{}",
                    std::process::id(),
                    NEXT.fetch_add(1, Ordering::Relaxed)
                ));
                match std::fs::create_dir(&path) {
                    Ok(()) => return Self(path),
                    Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => continue,
                    Err(e) => panic!("test fixture: {e}"),
                }
            }
        }
        fn write(&self, name: &str, text: &str) -> PathBuf {
            let path = self.0.join(name);
            std::fs::write(&path, text).unwrap();
            path
        }
        fn session(&self) -> CompilationSession {
            CompilationSession::new(SourceSession::new(
                self.0.clone(),
                None,
                vec![],
                crate::module_resolution::CompilationOptions::default(),
            ))
        }
    }
    impl Drop for Fixture {
        fn drop(&mut self) {
            let _ = std::fs::remove_dir_all(&self.0);
        }
    }
    fn library() -> CompileOptions {
        CompileOptions {
            is_main: false,
            ..CompileOptions::default()
        }
    }
    #[test]
    fn public_tdsyn_require_only_uses_zero_dimensional_archive_and_checks_specs() {
        use crate::search_walk::{FullSearchEnd, FullSearchOptions};
        use crate::synthesis_assessment::AssessmentOutcome;
        use std::time::Duration;
        let f = Fixture::new();
        // These are also executed independently by native_synthesis_cli.py
        // through AeonDriver and the actual source worker pool.
        let run = |expected| {
            let main = f.write("Main.ae", &format!(
                "def answer:{{v:Int | v=3}}:=?body; @require(answer={expected}) def benchmark:Bool:=true;"
            ));
            let mut session = f.session();
            let compiled = session.compile_file(
                &main,
                CompileOptions {
                    is_main: true,
                    is_main_hole: Some(true),
                    ..Default::default()
                },
            );
            assert!(compiled.accepted(), "{:?}", compiled.errors);
            session
                .synthesis_public_tdsyn(
                    &compiled.unit.unwrap(),
                    &7.into(),
                    &0.into(),
                    FullSearchOptions {
                        budget: Duration::from_secs(3),
                        timeout_ms: 10_000,
                        both: true,
                        recursive_guidance: false,
                    },
                    false,
                    false,
                )
                .unwrap()
        };
        let success = run(3);
        assert!(matches!(success.end, FullSearchEnd::Budget));
        assert!(success.report.selected.is_some());
        assert_eq!(success.report.archive.len(), 1);
        assert!(success.report.archive[0].score_bits.is_empty());
        assert!(success.report.events.iter().any(|e| matches!(e, AssessmentOutcome::Scored { score_bits, joined: true, .. } if score_bits.is_empty())));
        assert!(
            !success
                .report
                .events
                .iter()
                .any(|e| matches!(e, AssessmentOutcome::Accepted { .. }))
        );
        let failure = run(4);
        assert!(matches!(failure.end, FullSearchEnd::Budget));
        assert!(failure.report.selected.is_none());
        assert!(failure.report.archive.is_empty());
        assert!(
            failure
                .report
                .events
                .iter()
                .any(|e| matches!(e, AssessmentOutcome::Invalid))
        );
    }

    #[test]
    fn public_tdsyn_runtime_error_is_not_a_definitive_rejection() {
        use crate::ast::{CoreValue, DecimalInt, Term, TermNode, Type, default_location};
        let f = Fixture::new();
        let main = f.write(
            "Main.ae",
            r#"@require(native "1 // 0 == 0") def f:{v:Int|v=1}:=?h;"#,
        );
        let mut session = f.session();
        let compiled = session.compile_file(
            &main,
            CompileOptions {
                is_main: true,
                is_main_hole: Some(true),
                ..Default::default()
            },
        );
        assert!(compiled.accepted(), "{:?}", compiled.errors);
        let unit = compiled.unit.unwrap();
        let site = session.linked_assessment(&unit, 5000).unwrap();
        let candidate = Term::new(
            TermNode::Literal {
                literal: CoreValue::Int(DecimalInt(1.into())),
                ty: Type::builtin("Int"),
            },
            default_location(),
        );
        for _ in 0..2 {
            let verdict = site
                .validate_public(&candidate, &mut session.fresh, &unit.registry, 5000)
                .unwrap();
            assert!(!verdict.value && !verdict.conclusive);
        }
    }

    #[test]
    fn public_independent_search_retains_original_sibling_holes_and_mapping_order() {
        use crate::synthesis_problem::raw_hole_targets;
        use crate::synthesis_public::{OrdinaryBackend, SynthesisOptions};
        use std::time::Duration;
        let f = Fixture::new();
        let main = f.write("Main.ae", "def f(x:{v:Int|v=1}):Int:=let a:= (?first:{v:Int|v=1}) in (a+(?second:{v:Int|v=2})); def g:{v:Bool|v=true}:=?third;");
        for backend in [
            OrdinaryBackend::Enumerative,
            OrdinaryBackend::Tdsyn {
                random: false,
                both: true,
                lazy: false,
            },
        ] {
            let mut session = f.session();
            let compiled = session.compile_file(
                &main,
                CompileOptions {
                    is_main: true,
                    is_main_hole: Some(true),
                    ..Default::default()
                },
            );
            assert!(compiled.accepted(), "{:?}", compiled.errors);
            let unit = compiled.unit.unwrap();
            let original = session.link_unit(&unit).unwrap().core;
            let targets = raw_hole_targets(&original).unwrap();
            assert_eq!(targets.len(), 2);
            assert_eq!(targets[0].1.len(), 2);
            let ordered = targets
                .iter()
                .map(|(owner, holes)| vec![(owner.clone(), holes[0].clone())])
                .collect::<Vec<_>>();
            let mapping = session
                .synthesis_owner_groups(
                    &unit,
                    &ordered,
                    &SynthesisOptions {
                        backend,
                        seed: &7.into(),
                        tdsyn_expansion_seed: &4.into(),
                        budget: Duration::from_secs(10),
                        timeout_ms: 10_000,
                        strict_decidable: false,
                    },
                )
                .unwrap();
            assert_eq!(
                mapping.iter().map(|(h, _)| h).collect::<Vec<_>>(),
                vec![&targets[0].1[0], &targets[1].1[0]]
            );
            assert!(mapping.iter().all(|(_, term)| term.is_some()));
            assert_eq!(
                raw_hole_targets(&session.link_unit(&unit).unwrap().core).unwrap(),
                targets
            );
            let mut completed = original.clone();
            for (name, term) in mapping {
                completed = crate::search_worklist::substitute_holes_map(
                    &completed,
                    &std::collections::HashMap::from([(name, term.unwrap())]),
                )
                .unwrap();
            }
            assert_eq!(
                raw_hole_targets(&completed).unwrap()[0].1,
                vec![targets[0].1[1].clone()]
            );
        }
    }

    #[test]
    fn public_independent_fifo_keeps_failed_site_none_and_continues() {
        use crate::synthesis_problem::raw_hole_targets;
        use crate::synthesis_public::{OrdinaryBackend, SynthesisOptions};
        use std::time::Duration;
        let f = Fixture::new();
        let main = f.write(
            "Main.ae",
            "def f:{v:Int|v=3 && v=4}:=?first; def g:{v:Bool|v=true}:=?second;",
        );
        let mut session = f.session();
        let compiled = session.compile_file(
            &main,
            CompileOptions {
                is_main: true,
                is_main_hole: Some(true),
                ..Default::default()
            },
        );
        assert!(compiled.accepted(), "{:?}", compiled.errors);
        let unit = compiled.unit.unwrap();
        let targets = raw_hole_targets(&session.link_unit(&unit).unwrap().core).unwrap();
        let ordered = targets
            .iter()
            .map(|(owner, holes)| vec![(owner.clone(), holes[0].clone())])
            .collect::<Vec<_>>();
        let mapping = session
            .synthesis_owner_groups(
                &unit,
                &ordered,
                &SynthesisOptions {
                    backend: OrdinaryBackend::Enumerative,
                    seed: &0.into(),
                    tdsyn_expansion_seed: &0.into(),
                    budget: Duration::ZERO,
                    timeout_ms: 60_000,
                    strict_decidable: false,
                },
            )
            .unwrap();
        assert_eq!(mapping.len(), 2);
        assert!(mapping[0].1.is_none() && mapping[1].1.is_some());
        assert_eq!(mapping[0].0, targets[0].1[0]);
        assert_eq!(mapping[1].0, targets[1].1[0]);
    }

    #[test]
    fn public_mutual_stub_failure_and_fifo_recovery() {
        use crate::synthesis_problem::raw_hole_targets;
        use crate::synthesis_public::{OrdinaryBackend, SynthesisOptions};
        use std::time::Duration;
        let f = Fixture::new();
        let main = f.write("Main.ae", "mutual def f(n:{v:Int|v>=0}):{v:Int|v=3} decreasing_by [n] := ?first; def g(n:{v:Int|v>=0}):{v:Int|v=2} decreasing_by [n] := ?second; end");
        for backend in [
            OrdinaryBackend::Tdsyn {
                random: false,
                both: true,
                lazy: false,
            },
            OrdinaryBackend::Enumerative,
        ] {
            let mut session = f.session();
            let compiled = session.compile_file(
                &main,
                CompileOptions {
                    is_main: true,
                    is_main_hole: Some(true),
                    ..Default::default()
                },
            );
            assert!(compiled.accepted(), "{:?}", compiled.errors);
            let unit = compiled.unit.unwrap();
            let original = session.link_unit(&unit).unwrap().core;
            let targets = raw_hole_targets(&original).unwrap();
            let sites = targets
                .iter()
                .map(|(owner, holes)| (owner.clone(), holes[0].clone()))
                .collect();
            let mapping = session
                .synthesis_owner_groups(
                    &unit,
                    &[sites],
                    &SynthesisOptions {
                        backend,
                        seed: &0.into(),
                        tdsyn_expansion_seed: &0.into(),
                        budget: Duration::ZERO,
                        timeout_ms: 10_000,
                        strict_decidable: false,
                    },
                )
                .unwrap();
            assert_eq!(mapping.len(), 2);
            assert_eq!(mapping[0].0, targets[0].1[0]);
            assert_eq!(mapping[1].0, targets[1].1[0]);
            if backend == OrdinaryBackend::Enumerative {
                // Source FIFO returning None removes the invalid stub;
                // sibling can then solve and the first recovers next round.
                assert!(mapping.iter().all(|(_, v)| v.is_some()));
            } else {
                // TDSyn exhaustion retains the sibling stub but discards
                // its synthesized marker. Neither zero can escape as a fill.
                assert!(mapping.iter().all(|(_, v)| v.is_none()));
            }
            assert_eq!(
                raw_hole_targets(&session.link_unit(&unit).unwrap().core).unwrap(),
                targets
            );
        }
    }

    #[test]
    fn actual_ordinary_search_distinguishes_zero_budget_and_bounds() {
        use crate::joint_assessment::JointRandomEnd;
        use crate::search_walk::WalkError;
        use std::time::Duration;
        let f = Fixture::new();
        let main = f.write("Main.ae", "def f:Bool:=?body;");
        let run = |random, budget, limit, steps, worklist| {
            let mut s = f.session();
            let compiled = s.compile_file(
                &main,
                CompileOptions {
                    is_main: true,
                    is_main_hole: Some(false),
                    ..Default::default()
                },
            );
            assert!(compiled.accepted(), "{:?}", compiled.errors);
            s.synthesis_single_search(
                &compiled.unit.unwrap(),
                &7.into(),
                budget,
                10_000,
                random,
                limit,
                steps,
                worklist,
            )
        };
        let available = Duration::from_secs(60);
        for random in [false, true] {
            let empty = run(random, available, 0, 4096, 65536).unwrap();
            assert!(matches!(empty.end, JointRandomEnd::PrefixLimit));
            assert_eq!(empty.attempts, 0);
            assert_eq!(empty.expanded, 0);
            assert!(empty.report.selected.is_none());
            assert!(matches!(
                run(random, available, 4097, 4096, 65536),
                Err(WalkError::ResourceLimit)
            ));
            let first = run(random, available, 5, 4096, 65536).unwrap();
            assert!(matches!(first.end, JointRandomEnd::FirstValid));
            assert_eq!(first.report.events.len(), 1);
            assert!(first.report.selected.is_some());
        }
        let zero_random = run(true, Duration::ZERO, 5, 4096, 65536).unwrap();
        assert!(matches!(zero_random.end, JointRandomEnd::Budget));
        assert_eq!(zero_random.attempts, 0);
        assert!(zero_random.report.events.is_empty());
        let zero_enum = run(false, Duration::ZERO, 5, 4096, 65536).unwrap();
        assert!(matches!(zero_enum.end, JointRandomEnd::FirstValid));
        assert_eq!(zero_enum.report.events.len(), 1);
        let max_attempts = run(true, available, 5, 0, 65536).unwrap();
        assert!(matches!(max_attempts.end, JointRandomEnd::AttemptLimit));
        assert!(max_attempts.report.selected.is_none());
    }

    #[test]
    fn actual_joint_random_first_valid_and_explicit_budget_guards() {
        use crate::joint_assessment::JointRandomEnd;
        use crate::search_walk::WalkError;
        use std::time::Duration;
        let f = Fixture::new();
        let main = f.write("Main.ae", "def f:Bool:=?a; def g:Bool:=?b;");
        let run = |budget, attempts, limit| {
            let mut s = f.session();
            let compiled = s.compile_file(
                &main,
                CompileOptions {
                    is_main: true,
                    is_main_hole: Some(false),
                    ..Default::default()
                },
            );
            assert!(compiled.accepted(), "{:?}", compiled.errors);
            s.synthesis_joint_random_search(
                &compiled.unit.unwrap(),
                &7.into(),
                budget,
                10_000,
                attempts,
                limit,
            )
        };
        let available = Duration::from_secs(60);
        let empty = run(available, 4096, 0).unwrap();
        assert!(matches!(empty.end, JointRandomEnd::PrefixLimit));
        assert_eq!(empty.attempts, 0);
        assert!(empty.report.events.is_empty() && empty.report.selected.is_none());
        let attempts = run(available, 0, 4).unwrap();
        assert!(matches!(attempts.end, JointRandomEnd::AttemptLimit));
        assert_eq!(attempts.attempts, 0);
        assert!(attempts.report.events.is_empty() && attempts.report.selected.is_none());
        let zero = run(Duration::ZERO, 4096, 4).unwrap();
        assert!(matches!(zero.end, JointRandomEnd::Budget));
        assert_eq!(zero.attempts, 1);
        assert!(zero.report.events.is_empty() && zero.report.selected.is_none());
        let result = run(available, 4096, 4).unwrap();
        assert!(matches!(result.end, JointRandomEnd::FirstValid));
        assert_eq!(result.attempts, 1);
        assert_eq!(result.report.events.len(), 1);
        assert_eq!(result.report.selected.unwrap().len(), 2);
        assert_eq!(
            result.report.events[0].score_bits.as_ref().unwrap().len(),
            0
        );
        assert!(matches!(
            run(available, 4097, 1),
            Err(WalkError::ResourceLimit)
        ));
        assert!(matches!(
            run(available, 1, 4097),
            Err(WalkError::ResourceLimit)
        ));
    }

    #[test]
    fn real_core_decorators_run_only_at_source_main_and_tooling_seams() {
        use crate::ast::Literal;
        let f = Fixture::new();
        let library_path = f.write(
            "Lib.ae",
            "@doc(\"library\")\n@llvm(debug:=true)\ndef inc(n:Int):Int:=n+1;",
        );
        let main_path = f.write("Main.ae", "import Lib as L; def main(u:Int):Int:=L.inc 41;");
        let mut s = f.session();
        let lib = s.compile_file(&library_path, library()).unit.unwrap();
        assert!(lib.metadata.functions.is_empty());
        assert!(
            lib.source_metadata
                .core_queue
                .as_ref()
                .is_some_and(|q| q.len() == 1)
        );
        assert!(!lib.artifact_eligible);
        let main = s.compile_file(&main_path, CompileOptions::default());
        assert!(main.accepted());
        let u = main.unit.unwrap();
        assert!(u.body_checked && u.deferred.is_empty());
        assert!(u.metadata.core_queue.is_none());
        assert!(u.metadata.functions.iter().any(
            |(n, m)| n.pretty().ends_with("_inc") && m.llvm_debug == Some(Literal::Bool(true))
        ));
        assert_eq!(s.link_unit(&u).unwrap().metadata, u.metadata);
        let bad = f.write(
            "Bad.ae",
            "@after_typecheck(1)\ndef f(x:Int):{r:Int | r>x}:=x; def main(u:Int):Int:=f u;",
        );
        let invalid = s.compile_file(&bad, CompileOptions::default());
        assert!(!invalid.accepted());
        let unit = invalid.unit.unwrap();
        assert!(unit.metadata.functions.is_empty());
        assert!(
            matches!(s.link_unit(&unit),Err(LinkError::CoreDecorator{category,..}) if category=="AssertionError")
        );
    }
    #[test]
    fn actual_recursive_fold_stdout_is_per_request_and_never_replayed_from_memory() {
        let f = Fixture::new();
        f.write(
            "A.ae",
            "def effect:{v:Unit | print 7=unit}:=unit; def value:Int:=41;",
        );
        f.write(
            "B.ae",
            "import A; def effectB:{v:Unit | print 8=unit}:=unit; def value:Int:=A.value+1;",
        );
        let main = f.write("Main.ae", "import B; def main(u:Int):Int:=B.value;");
        let mut s = f.session();
        let cold = s.compile_file(&main, CompileOptions::default());
        assert!(cold.accepted());
        assert_eq!(cold.unit.unwrap().output, "7\n8\n");
        assert_eq!(s.compile_output(), "7\n7\n8\n");
        assert!(s.compile_file(&main, CompileOptions::default()).accepted());
        assert_eq!(s.compile_output(), "7\n8\n");
        let bad = f.write(
            "Bad.ae",
            "import A; @after_typecheck(1)\ndef f(x:Int):Int:=x; def main(u:Int):Int:=f u;",
        );
        let mut cold = f.session();
        let invalid = cold.compile_file(&bad, CompileOptions::default());
        assert!(!invalid.accepted());
        assert!(invalid.unit.is_none());
        assert_eq!(cold.compile_output(), "7\n7\n");
    }
    #[test]
    fn actual_cache_reuses_same_unit_and_invalidates_transitive_source() {
        let f = Fixture::new();
        let a = f.write("A.ae", "def value:Int:=1;");
        f.write("B.ae", "import A; def value:Int:=A.value;");
        let c = f.write("C.ae", "import B; def value:Int:=B.value;");
        let mut s = f.session();
        let first = s.compile_file(&c, library());
        assert!(first.accepted());
        let first = first.unit.unwrap();
        assert!(!first.body_checked);
        let same = s.compile_file(&c, library()).unit.unwrap();
        assert!(Rc::ptr_eq(&first, &same));
        let changed = "def value:Int:=2;";
        s.source.source_overrides.insert(a.clone(), changed.into());
        let after = s.compile_file(&c, library());
        assert!(after.accepted());
        let after = after.unit.unwrap();
        assert!(!Rc::ptr_eq(&first, &after));
        assert!(
            after
                .dependency_sources
                .iter()
                .any(|(n, x)| n == "A" && x.hash == source_hash(changed))
        );
        assert!(matches!(
            s.link_unit(&first),
            Err(LinkError::StaleDependency(_))
        ));
        assert!(s.link_unit(&after).is_ok());
        s.source
            .source_overrides
            .insert(a, "def value:Bool:=true;".into());
        let rejected = s.compile_file(&c, library());
        assert!(!rejected.accepted());
        assert!(!rejected.errors.is_empty());
    }
    #[test]
    fn recursive_source_cycles_cannot_supply_a_module_interface() {
        let f = Fixture::new();
        let a = f.write("A.ae", "import B; def value:Int:=1;");
        f.write("B.ae", "import A; def value:Int:=2;");
        let mut s = f.session();
        let result = s.compile_file(&a, library());
        assert!(!result.accepted());
        assert!(
            matches!(result.errors.first(),Some(CompileProblem::Issue(i)) if i.category=="CyclicImport")
        );
        assert!(s.cached_module("A").is_none());
        assert!(s.cached_module("B").is_none());
    }
    #[test]
    fn theorem_library_never_grants_proof_from_unchecked_export() {
        let f = Fixture::new();
        let a = f.write("A.ae", "def bad:{v:Int | v=1}:=0;");
        let b = f.write("B.ae", "import A; theorem bogus:A.bad=1:=by smt;");
        let mut s = f.session();
        let ordinary = s.compile_file(&a, library());
        assert!(ordinary.accepted()); // source library stage intentionally defers body checks
        let unit = ordinary.unit.unwrap();
        assert!(!unit.body_checked);
        let export = &unit.exports[0].1.internal_name;
        assert!(!unit.typing_ctx.is_trusted(export));
        let proof = s.compile_file(&b, library());
        assert!(!proof.accepted());
        assert!(
            matches!(proof.errors.first(),Some(CompileProblem::Diagnostic(Diagnostic::Refinement{location:Location::File{file,..},..})) if file==a.to_str().unwrap())
        );
        assert!(s.cached_module("B").is_none());
    }
    #[cfg(unix)]
    #[test]
    fn native_artifact_replays_real_unit_and_allocator_without_granting_trust() {
        let f = Fixture::new();
        let a = f.write("A.ae", "def inc(n:Int):{r:Int | r=n+1}:=n+1;");
        let cache = f.0.join("native-cache");
        let make = || {
            let mut s = f.session();
            s.attach_artifact_store(ArtifactStore::open(&cache).unwrap());
            s
        };
        let mut cold = make();
        let first = cold.compile_file(&a, library()).unit.unwrap();
        assert_eq!(
            cold.artifact_stats().unwrap(),
            CacheStats {
                hits: 0,
                misses: 1,
                writes: 1
            }
        );
        let mut warm = make();
        let second = warm.compile_file(&a, library()).unit.unwrap();
        assert_eq!(
            warm.artifact_stats().unwrap(),
            CacheStats {
                hits: 1,
                misses: 0,
                writes: 0
            }
        );
        assert_eq!(first.core_spine, second.core_spine);
        assert_eq!(
            serde_json::to_value(&first.exports).unwrap(),
            serde_json::to_value(&second.exports).unwrap()
        );
        assert_eq!(first.registry, second.registry);
        assert_eq!(cold.fresh.count(), warm.fresh.count());
        assert!(!second.body_checked);
        assert!(
            second
                .exports
                .iter()
                .all(|(_, e)| !second.typing_ctx.is_trusted(&e.internal_name))
        );
        assert_eq!(
            cold.link_unit(&first).unwrap().core,
            warm.link_unit(&second).unwrap().core
        );

        // A different module identity cannot load the prior name allocation.
        let mut named = make();
        let other = named
            .compile_file(
                &a,
                CompileOptions {
                    module_path: Some("Pkg.A".into()),
                    ..library()
                },
            )
            .unit
            .unwrap();
        assert_eq!(other.module_path, "Pkg.A");
        assert_eq!(named.artifact_stats().unwrap().hits, 0);
        // A different compiler bound is a cache miss, not reuse of an old
        // successful SMT-precondition check.
        let mut changed_options = make();
        let changed = changed_options.compile_file(
            &a,
            CompileOptions {
                timeout_ms: 77,
                ..library()
            },
        );
        assert!(changed.accepted());
        assert_eq!(changed_options.artifact_stats().unwrap().hits, 0);

        // Editor buffers and explicit no-cache requests never persist.
        let mut overlay = make();
        overlay
            .source
            .source_overrides
            .insert(a.clone(), "def inc(n:Int):Int:=n+2;".into());
        let res = overlay.compile_file(&a, library());
        assert!(res.accepted());
        assert_eq!(overlay.artifact_stats().unwrap(), CacheStats::default());
        let mut memory = make();
        assert!(
            memory
                .compile_program("def inc(n:Int):Int:=n+3;", a.to_str().unwrap(), library())
                .accepted()
        );
        assert_eq!(memory.artifact_stats().unwrap(), CacheStats::default());
        let mut disabled = make();
        let main = f.write("Main.ae", "import A; def main(u:Int):Int:=A.inc 41;");
        assert!(
            disabled
                .compile_file(
                    &main,
                    CompileOptions {
                        use_cache: false,
                        ..CompileOptions::default()
                    }
                )
                .accepted()
        );
        assert_eq!(disabled.artifact_stats().unwrap(), CacheStats::default());
        let mut package_only = make();
        package_only.source.options.package_only_imports = true;
        assert!(package_only.compile_file(&a, library()).accepted());
        assert_eq!(
            package_only.artifact_stats().unwrap(),
            CacheStats::default()
        );
    }

    #[cfg(unix)]
    #[test]
    fn native_dependency_artifact_revalidates_actual_transitive_values_and_bound_context() {
        use crate::{
            ast::{CoreValue, DecimalInt},
            runtime::Evaluator,
        };
        let f = Fixture::new();
        let a = f.write("A.ae", "def value:Int:=40;");
        f.write("B.ae", "import A; def value:Int:=A.value+1;");
        f.write("C.ae", "import B; def value:Int:=B.value+1;");
        let main = f.write("Main.ae", "import C; def main(u:Int):Int:=C.value;");
        let cache = f.0.join("native-cache");
        let run = || {
            let mut s = f.session();
            s.attach_artifact_store(ArtifactStore::open(&cache).unwrap());
            let u = s.compile_file(&main, CompileOptions::default());
            assert!(u.accepted());
            let u = u.unit.unwrap();
            let linked = s.link_unit(&u).unwrap();
            let value = Evaluator::new(&u.registry)
                .evaluate(&linked.core)
                .unwrap()
                .scalar()
                .unwrap();
            (
                s.artifact_stats().unwrap(),
                linked.core,
                value,
                s.fresh.count().clone(),
            )
        };
        let (cold, cold_core, value, allocated) = run();
        assert_eq!(
            cold,
            CacheStats {
                hits: 0,
                misses: 3,
                writes: 3
            }
        );
        assert_eq!(value, CoreValue::Int(DecimalInt(42.into())));
        let (warm, warm_core, value, warm_allocated) = run();
        assert_eq!(
            warm,
            CacheStats {
                hits: 3,
                misses: 0,
                writes: 0
            }
        );
        assert_eq!(warm_core, cold_core);
        assert_eq!(warm_allocated, allocated);
        assert_eq!(value, CoreValue::Int(DecimalInt(42.into())));
        std::fs::write(&a, "def value:Int:=41;").unwrap();
        let (changed, changed_core, changed_value, _) = run();
        assert_eq!(
            changed,
            CacheStats {
                hits: 0,
                misses: 3,
                writes: 3
            }
        );
        assert_ne!(changed_core, cold_core);
        assert_eq!(changed_value, CoreValue::Int(DecimalInt(43.into())));
        let (warm_changed, warm_changed_core, warm_changed_value, _) = run();
        assert_eq!(
            warm_changed,
            CacheStats {
                hits: 3,
                misses: 0,
                writes: 0
            }
        );
        assert_eq!(warm_changed_core, changed_core);
        assert_eq!(warm_changed_value, changed_value);
        // New actual path, same module spelling/content: all three units
        // must be revalidated and regenerated in this fresh process.
        std::fs::create_dir(f.0.join("libraries")).unwrap();
        std::fs::rename(a, f.0.join("libraries/A.ae")).unwrap();
        let (moved, _, value, _) = run();
        assert_eq!(
            moved,
            CacheStats {
                hits: 0,
                misses: 3,
                writes: 3
            }
        );
        assert_eq!(value, CoreValue::Int(DecimalInt(43.into())));
    }

    #[cfg(unix)]
    #[test]
    fn native_cached_ordinary_provider_cannot_prove_false_theorem() {
        let f = Fixture::new();
        let a = f.write("A.ae", "def bad:{v:Int | v=1}:=0;");
        let b = f.write("B.ae", "import A; theorem bogus:A.bad=1:=by smt;");
        let cache = f.0.join("native-cache");
        // Populate with the theorem library compilation, which must reject
        // but may cache the ordinary provider's actual unchecked unit.
        let mut cold = f.session();
        cold.attach_artifact_store(ArtifactStore::open(&cache).unwrap());
        let rejected = cold.compile_file(&b, library());
        assert!(!rejected.accepted());
        assert_eq!(cold.artifact_stats().unwrap().writes, 1);
        let mut warm = f.session();
        warm.attach_artifact_store(ArtifactStore::open(&cache).unwrap());
        let rejected = warm.compile_file(&b, library());
        assert!(!rejected.accepted());
        assert_eq!(warm.artifact_stats().unwrap().hits, 1);
        assert!(
            matches!(rejected.errors.first(), Some(CompileProblem::Diagnostic(Diagnostic::Refinement {location: Location::File {file,..},..})) if file == a.to_str().unwrap())
        );
        assert!(!warm.cached_module("A").unwrap().body_checked);
        assert!(warm.cached_module("B").is_none());
    }

    #[test]
    fn actual_main_never_grafts_imports_twice() {
        let f = Fixture::new();
        f.write("A.ae", "def value:Int:=41;");
        let main = f.write("Main.ae", "import A; def main(u:Int):Int:=A.value+1;");
        let mut s = f.session();
        let r = s.compile_file(&main, CompileOptions::default());
        assert!(r.accepted());
        let u = r.unit.unwrap();
        assert!(u.body_checked);
        let linked = s.link_unit(&u).unwrap();
        assert_eq!(u.core_spine, linked.core);
        let mut t = &linked.core;
        let mut names = vec![];
        while let crate::ast::TermNode::Rec { var_name, body, .. } = &*t.node {
            names.push(var_name.pretty());
            t = body;
        }
        assert_eq!(names, ["A_value", "main"]);
    }
}
