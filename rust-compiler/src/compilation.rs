//! Native source compilation. This is a compilation entry point, not a
//! metadata-only probe. Disk artifacts and execution remain separate stages.
use crate::{
    ast::{Term, Type, TypeNode, default_location},
    bindings::BinderData,
    core_bind::{bind_ids, populate_mutual_companions},
    core_typing::TypingContext,
    decorators::{DecoratorError, Metadata},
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
use serde::Serialize;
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

#[derive(Clone, Debug, Eq, PartialEq, Serialize)]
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
pub struct CompilationSession {
    pub source: SourceSession,
    fresh: FreshCounter,
    constructors: ConstructorRegistry,
    classes: Registry,
    modules: HashMap<String, Rc<CompiledUnit>>,
    active: HashSet<PathBuf>,
    work: usize,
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
        }
    }
    pub fn clear_units(&mut self) {
        self.modules.clear();
        self.source.clear_import_cache();
    }
    pub fn cached_module(&self, name: &str) -> Option<&CompiledUnit> {
        self.modules.get(name).map(Rc::as_ref)
    }
    fn begin(&mut self, options: &CompileOptions) {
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
        self.begin(&options);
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
        self.begin(&options);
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
        self.active.insert(path.to_path_buf());
        let res = self.compile_uncached(text, path, module, &digest, options, depth);
        self.active.remove(path);
        if res.accepted() && !options.is_main && path != Path::new("<stdin>") {
            let u = res.unit.as_ref().expect("accepted unit");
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
        path: &Path,
        module: &str,
        digest: &str,
        options: &CompileOptions,
        depth: usize,
    ) -> CompileOutcome {
        let Some(filename) = path.to_str() else {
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
        let (term, output, mut deferred) = match has_user_hole(&term) {
            Ok(true) if !options.is_main && theorem_names.is_empty() => {
                return CompileOutcome::issue(hole_issue(filename));
            }
            Ok(true) => (term, String::new(), vec![]),
            Ok(false) => {
                match Folder::new(&term, &dep_terms, &self.constructors, &mut self.fresh).run() {
                    Ok(r) => (r.term, r.output, r.deferred),
                    Err(FoldError::OpenHole) => return CompileOutcome::issue(hole_issue(filename)),
                    Err(e) => {
                        return CompileOutcome::issue(Issue::unsupported(
                            "refinement_execution",
                            e,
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
        if options.is_main
            && desugared
                .metadata
                .core_queue
                .as_ref()
                .is_some_and(|q| !q.is_empty())
        {
            deferred.push("core decorator execution is not yet ported".into());
        }
        let metadata = if options.is_main {
            desugared.metadata.clone()
        } else {
            Metadata::default()
        };
        let unit = Rc::new(CompiledUnit {
            module_path: module.into(),
            source: SourceIdentity {
                path: path.to_path_buf(),
                hash: digest.into(),
            },
            core_spine: core,
            typing_ctx: ctx,
            source_metadata: desugared.metadata,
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
            return Ok(LinkedProgram {
                core: unit.core_spine.clone(),
                context: unit.typing_ctx.snapshot(),
                metadata: unit.metadata.clone(),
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
            let path = std::env::temp_dir().join(format!(
                "aeon-compiler-unit-{}-{}",
                std::process::id(),
                NEXT.fetch_add(1, Ordering::Relaxed)
            ));
            std::fs::create_dir(&path).unwrap();
            Self(path)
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
