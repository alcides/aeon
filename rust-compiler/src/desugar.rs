//! Connected surface desugaring. This boundary consumes a prebound program,
//! as the Python desugar function does. Interfaces are metadata, not proofs.
use crate::{
    bindings::{Binder, BinderData, Scope, SharedName},
    decorators::{self, DecoratorError, Metadata},
    desugar_helpers::{self as helpers, MatchLowering},
    desugar_proofs::{self as proofs, ProofPrepError},
    desugar_types::{self as types, RefinementInferenceError},
    import_interfaces::{self as interfaces, ElaborationScope, ImportInterface, Interfaces},
    inductives::{self, ConstructorRegistry, InductiveError},
    lifting::LiftError,
    module_resolution::{self, SourceSession},
    name::{FreshCounter, Name},
    name_resolution::{
        self as names, Bound, QualifiedScope, ResolutionError, Resolver, UnqualifiedScope,
    },
    provider_hoist,
    source_imports::{self, InlineError},
    surface_ast::{Definition, InductiveDecl, Program, STerm, SType, TypeBinders, TypeDecl},
    surface_substitute::SubstitutionError,
    surface_transform::{SurfaceError, parse_type},
    typeclasses::{self, Registry, TypeClassError},
};
use std::collections::{HashMap, HashSet};

/// Source signatures only. Runtime implementations of these primitives must
/// be supplied by the eventual native evaluator, not by a Python interpreter.
pub const PRELUDE: &[(&str, &str)] = &[
    ("native", "forall a:B, (x:String) -> {x:a | false}"),
    ("native_import", "forall a:B, (x:String) -> {x:a | false}"),
    ("unit", "Unit"),
    ("print", "forall a:B, (1 x:a) -> Unit"),
    ("==", "forall a:B, (n x:a) -> (n y:a) -> Bool"),
    ("!=", "forall a:B, (n x:a) -> (n y:a) -> Bool"),
    ("<", "forall a:B, (n x:a) -> (n y:a) -> Bool"),
    ("<=", "forall a:B, (n x:a) -> (n y:a) -> Bool"),
    (">", "forall a:B, (n x:a) -> (n y:a) -> Bool"),
    (">=", "forall a:B, (n x:a) -> (n y:a) -> Bool"),
    ("+", "forall a:B, (n x:a) -> (n y:a) -> a"),
    ("-", "forall a:B, (n x:a) -> (n y:a) -> a"),
    ("*", "forall a:B, (n x:a) -> (n y:a) -> a"),
    ("/", "forall a:B, (n x:a) -> (n y:a) -> a"),
    ("%", "(n x:Int) -> (n y:Int) -> Int"),
    ("toFloat", "(x:Int) -> Float"),
    ("&&", "(n x:Bool) -> (n y:Bool) -> Bool"),
    ("||", "(n x:Bool) -> (n y:Bool) -> Bool"),
    ("-->", "(n x:Bool) -> (n y:Bool) -> Bool"),
    ("!", "(n x:Bool) -> Bool"),
    ("Set_empty", "forall a:B, (Set a)"),
    ("Set_sng", "forall a:B, (x:a) -> (Set a)"),
    (
        "Set_cup",
        "forall a:B, (s:(Set a)) -> (t:(Set a)) -> (Set a)",
    ),
    (
        "Set_cap",
        "forall a:B, (s:(Set a)) -> (t:(Set a)) -> (Set a)",
    ),
    (
        "Set_dif",
        "forall a:B, (s:(Set a)) -> (t:(Set a)) -> (Set a)",
    ),
    ("Set_mem", "forall a:B, (x:a) -> (s:(Set a)) -> Bool"),
    ("Set_sub", "forall a:B, (s:(Set a)) -> (t:(Set a)) -> Bool"),
    (
        "$",
        "forall a:B, forall b:B, forall <p:a -> Bool>, forall <q:b -> Bool>, (f:(x:a<p>) -> b<q>) -> (x:a<p>) -> b<q>",
    ),
    ("__index__", "forall a:B, (t:Tensor) -> (i:Int) -> a"),
];
pub const BUILTIN_TYPES: &[&str] = &[
    "Top", "Bool", "Int", "Float", "String", "Unit", "Set", "Tensor",
];

/// Import-time prelude parsing has its own counter in the reference. Reusing
/// the caller's counter here would shift all later bound and generated names.
pub fn prelude_types() -> Result<TypeBinders, SurfaceError> {
    parse_prelude_types(&mut FreshCounter::default())
}

/// Parse exactly the startup signatures against the supplied counter.
/// The CLI uses their allocation count once, matching source module import;
/// normal desugaring must not allocate them again from the program counter.
pub(crate) fn parse_prelude_types(fresh: &mut FreshCounter) -> Result<TypeBinders, SurfaceError> {
    PRELUDE
        .iter()
        .map(|(n, t)| Ok((Name::new(n, 0), parse_type(t, "<prelude>", fresh)?)))
        .collect()
}
fn update_var(vars: &mut TypeBinders, n: Name, t: SType) {
    if let Some((_, old)) = vars.iter_mut().find(|(k, _)| k == &n) {
        *old = t;
    } else {
        vars.push((n, t));
    }
}

pub struct DesugaredProgram {
    pub program: STerm,
    pub elabcontext: ElaborationScope,
    pub metadata: Metadata,
    pub constructor_to_type: UnqualifiedScope,
    pub constructor_defs: UnqualifiedScope,
    pub inductive_decls: Vec<InductiveDecl>,
    pub local_inductive_decls: Vec<InductiveDecl>,
}
#[derive(Debug)]
pub enum DesugarError {
    Prelude(SurfaceError),
    Inline(InlineError),
    Inductive(InductiveError),
    Class(TypeClassError),
    Resolution(ResolutionError),
    ProofPrep(ProofPrepError),
    Decorator(DecoratorError),
    Refinement(RefinementInferenceError),
    Substitution(SubstitutionError),
    Lift(LiftError),
    /// The reference would invoke recursive module compilation here. A
    /// metadata-only native port must not fabricate a checked module.
    MissingInterfaces,
}
macro_rules! convert_error {
    ($ty:ty, $variant:ident) => {
        impl From<$ty> for DesugarError {
            fn from(e: $ty) -> Self {
                Self::$variant(e)
            }
        }
    };
}
convert_error!(SurfaceError, Prelude);
convert_error!(InlineError, Inline);
convert_error!(InductiveError, Inductive);
convert_error!(TypeClassError, Class);
convert_error!(ResolutionError, Resolution);
convert_error!(ProofPrepError, ProofPrep);
convert_error!(DecoratorError, Decorator);
convert_error!(RefinementInferenceError, Refinement);
convert_error!(SubstitutionError, Substitution);
convert_error!(LiftError, Lift);

/// Preserve caller order of dependency units as the source uses dict.values()
/// to choose the first canonical declaration. This is separate from DFS order.
#[derive(Default)]
pub struct DependencyInterfaces {
    units: Interfaces,
    order: Vec<String>,
}
impl DependencyInterfaces {
    pub fn insert(&mut self, name: String, unit: ImportInterface) {
        if !self.units.contains_key(&name) {
            self.order.push(name.clone());
        }
        self.units.insert(name, unit);
    }
    pub fn values(&self) -> impl Iterator<Item = &ImportInterface> {
        self.order.iter().map(|n| &self.units[n])
    }
    pub fn as_map(&self) -> &Interfaces {
        &self.units
    }
}
pub struct DesugarOptions<'a> {
    pub is_main_hole: bool,
    pub module_export_name: Option<&'a str>,
    pub dependencies: &'a DependencyInterfaces,
}
pub struct DesugarSession<'a> {
    pub source: &'a mut SourceSession,
    pub constructors: &'a mut ConstructorRegistry,
    pub classes: &'a mut Registry,
    pub fresh: &'a mut FreshCounter,
}

fn combined_inductives(
    local: &[InductiveDecl],
    imported: Vec<InductiveDecl>,
) -> Vec<InductiveDecl> {
    let mut out: Vec<InductiveDecl> = Vec::new();
    let mut positions = HashMap::new();
    for d in local.iter().cloned().chain(imported) {
        if let Some(&i) = positions.get(&d.name) {
            out[i] = d;
        } else {
            positions.insert(d.name.clone(), out.len());
            out.push(d);
        }
    }
    out
}
fn recursors(inductives: &[InductiveDecl], qualified: &QualifiedScope) -> HashMap<String, Name> {
    inductives
        .iter()
        .filter_map(|d| {
            let n = d.name.pretty().to_owned();
            qualified
                .get(&(n.clone(), "rec".into()))
                .map(|t| (n, t.clone()))
        })
        .collect()
}
fn resolve_local_definitions(
    defs: &[Definition],
    q: &QualifiedScope,
    u: &UnqualifiedScope,
    constructors: &UnqualifiedScope,
) -> Result<Vec<Definition>, ResolutionError> {
    let mut namespaces: HashMap<&str, Vec<(String, Name)>> = HashMap::new();
    for d in defs {
        if let Some((ns, bare)) = d.name.pretty().rsplit_once('.') {
            namespaces
                .entry(ns)
                .or_default()
                .push((bare.into(), d.name.clone()));
        }
    }
    defs.iter()
        .map(|d| {
            let mut local = u.clone();
            if let Some((ns, _)) = d.name.pretty().rsplit_once('.')
                && let Some(members) = namespaces.get(ns)
            {
                for (bare, n) in members {
                    local.insert(bare.clone(), n.clone());
                }
            }
            Resolver {
                qualified: q,
                unqualified: &local,
                constructors: Some(constructors),
            }
            .definition(d)
        })
        .collect()
}

fn typing_context(
    vars: &TypeBinders,
    decls: &[TypeDecl],
    constructor_to_type: UnqualifiedScope,
    constructor_defs: UnqualifiedScope,
) -> ElaborationScope {
    let entries = vars
        .iter()
        .map(|(n, t)| Binder::new(SharedName::new(n.clone()), BinderData::Variable(t.clone())))
        .chain(decls.iter().map(interfaces::type_binder))
        .collect();
    ElaborationScope {
        entries: Scope::new(entries),
        constructor_to_type,
        constructor_defs,
        instances: vec![],
    }
}

impl DesugarSession<'_> {
    /// Actual connected desugar phase, including source inlining and all
    /// preparation passes. The prebound input is never claimed to be checked.
    /// The CSV reader is supplied by the caller so filesystem policy is not
    /// hidden inside a transformation.
    pub fn desugar(
        &mut self,
        p: &Program,
        options: DesugarOptions<'_>,
        extra_vars: &mut TypeBinders,
        read_csv: impl FnMut(&str) -> Result<String, DecoratorError>,
    ) -> Result<DesugaredProgram, DesugarError> {
        for (n, t) in prelude_types()? {
            update_var(extra_vars, n, t);
        }
        let mutual: HashMap<_, _> = p
            .definitions
            .iter()
            .filter_map(|d| {
                d.mutual_group_id
                    .as_ref()
                    .map(|g| (d.name.clone(), g.clone()))
            })
            .collect();
        let mut p = proofs::inject_gpu_import(p);
        let units = options.dependencies.as_map();
        let (mut classes, mut instances) = if options.module_export_name.is_none() {
            module_resolution::collect_imported_typeclasses(&p, self.source, self.fresh)
        } else {
            interfaces::collect_interface_typeclasses(&p, units)
        };
        classes.append(&mut p.class_decls);
        instances.append(&mut p.instance_decls);
        p.class_decls = classes;
        p.instance_decls = instances;
        if options.module_export_name.is_none() {
            self.constructors.clear();
        }
        let orig: HashSet<_> = p.definitions.iter().map(|d| d.name.clone()).collect();
        p = typeclasses::expand_typeclasses(&p, self.classes, self.fresh)?;
        let providers: HashSet<_> = p
            .definitions
            .iter()
            .filter(|d| !orig.contains(&d.name))
            .map(|d| d.name.clone())
            .collect();
        p = inductives::infer_inductive_rforall_decls(&p)?;
        let local = p.inductive_decls.clone();
        p = inductives::expand_inductive_decls(&p, self.constructors, self.fresh)?;
        let mut term = helpers::determine_main_function(&p, options.is_main_hole);
        let local_names: HashSet<_> = local.iter().map(|d| d.name.pretty()).collect();
        let (open, file_imports): (Vec<_>, Vec<_>) = p
            .imports
            .into_iter()
            .partition(|i| i.is_open && local_names.contains(i.module_path.as_str()));
        let open_names: HashSet<_> = open.iter().map(|i| i.module_path.as_str()).collect();
        let (mut defs, tds, imported, mut qualified, mut unqualified) =
            if options.module_export_name.is_none() {
                let i = source_imports::handle_imports(
                    &file_imports,
                    &p.definitions,
                    &p.type_decls,
                    self.source,
                    self.constructors,
                    self.fresh,
                    &mut HashMap::new(),
                )?;
                (
                    i.definitions,
                    i.type_decls,
                    i.inductive_decls,
                    i.qualified,
                    i.unqualified,
                )
            } else {
                if !file_imports.is_empty() && units.is_empty() {
                    return Err(DesugarError::MissingInterfaces);
                }
                let i = interfaces::handle_import_interfaces(
                    &file_imports,
                    &p.type_decls,
                    units,
                    HashMap::new(),
                );
                (
                    p.definitions,
                    i.type_decls,
                    i.inductive_decls,
                    i.qualified,
                    i.unqualified,
                )
            };
        defs = provider_hoist::hoist_native_imports(&defs);
        let combined = combined_inductives(&local, imported);
        let tds = helpers::dedupe_type_decls(&tds);
        let mut constructor_to_type = UnqualifiedScope::default();
        let mut constructor_defs = UnqualifiedScope::default();
        for d in &combined {
            let dt = d.name.pretty();
            for c in &d.constructors {
                let key = (dt.into(), c.name.pretty().into());
                let n = qualified.get(&key).cloned().unwrap_or_else(|| {
                    Name::new(&format!("{dt}_{}", c.name.pretty()), c.name.id().clone())
                });
                qualified.insert(key, n.clone());
                constructor_to_type.insert(c.name.pretty().into(), d.name.clone());
                constructor_defs.insert(c.name.pretty().into(), n.clone());
                if open_names.contains(dt) {
                    names::add_unqualified(&mut unqualified, c.name.pretty(), n);
                }
            }
            for m in &d.measures {
                let n = inductives::canonical_measure_name(&d.name, &m.name);
                qualified.insert((dt.into(), m.name.pretty().into()), n.clone());
                if open_names.contains(dt) || local_names.contains(dt) {
                    names::add_unqualified(&mut unqualified, m.name.pretty(), n);
                }
            }
        }
        for d in &defs {
            if let Some((qual, bare)) = d.name.pretty().rsplit_once('.') {
                qualified.insert((qual.into(), bare.into()), d.name.clone());
            }
        }
        if let Some(module) = options.module_export_name {
            defs =
                names::build_module_scopes(&defs, module, &mut qualified, &unqualified, &combined)?;
            self.classes.qualify_providers(
                &qualified
                    .iter()
                    .filter(|((m, _), _)| m == module)
                    .map(|((_, n), v)| (n.clone(), v.clone()))
                    .collect(),
            );
            names::refresh_inductive_constructor_scopes(
                &combined,
                &defs,
                module,
                &mut qualified,
                &mut constructor_defs,
            );
        } else {
            defs = resolve_local_definitions(&defs, &qualified, &unqualified, &constructor_defs)?;
            if !providers.is_empty() {
                let recs = recursors(&combined, &qualified);
                let lower = MatchLowering::new(&combined, &recs);
                for d in &mut defs {
                    d.body = lower.term(&d.body);
                }
            }
            defs = provider_hoist::hoist_typeclass_providers(&defs, &providers);
        }
        term = Resolver {
            qualified: &qualified,
            unqualified: &unqualified,
            constructors: Some(&constructor_defs),
        }
        .term(&term, &Bound::new())?;
        defs = proofs::inline_refinement_library_predicates(&defs)?;
        defs = proofs::reflect_underscore(&defs, self.constructors)?;
        let mut metadata = Metadata::default();
        defs = decorators::Expander {
            fresh: self.fresh,
            constructors: self.constructors,
            read_csv,
        }
        .apply_definitions(&defs, &mut metadata)?;
        defs = decorators::lower_by_with_metadata(&defs, &mut metadata, self.fresh)?;
        defs = types::expand_bare_parametric_type_ctors(&defs, &tds, self.fresh);
        defs = types::introduce_forall(
            &defs,
            &tds,
            &combined
                .iter()
                .map(|d| d.name.pretty().to_owned())
                .collect(),
            self.classes,
        );
        defs = types::introduce_rforall(
            &defs,
            &qualified
                .iter()
                .map(|(_, n)| Name::unresolved(n.pretty()))
                .collect(),
        )?;
        defs = decorators::collect_core_queue(&defs, &mut metadata);
        for d in &mut defs {
            if d.mutual_group_id.is_none() {
                d.mutual_group_id = mutual.get(&d.name).cloned();
            }
        }
        let mut ctx = typing_context(
            extra_vars,
            &tds,
            constructor_to_type.clone(),
            constructor_defs.clone(),
        );
        if options.module_export_name.is_some() && !units.is_empty() {
            ctx = interfaces::extend_elaboration_context(&ctx, &file_imports, units)?;
        }
        let mut type_names: Vec<_> = BUILTIN_TYPES.iter().map(|n| Name::new(n, 0)).collect();
        let mut seen: HashSet<_> = BUILTIN_TYPES.iter().map(|n| (*n).to_owned()).collect();
        let imported_types = options.dependencies.values().flat_map(|u| {
            u.inductive_decls
                .iter()
                .map(|d| &d.name)
                .chain(u.type_decls.iter().map(|d| &d.name))
        });
        for n in imported_types
            .chain(tds.iter().map(|d| &d.name))
            .chain(combined.iter().map(|d| &d.name))
        {
            if seen.insert(n.pretty().to_owned()) {
                type_names.push(n.clone());
            }
        }
        defs = types::canonicalize_definitions(&defs, &type_names);
        term = helpers::update_program_and_context(term, &defs, &mut ctx.entries);
        (term, ctx) = types::replace_concrete_types(&term, &ctx, &type_names)?;
        (term, ctx) = types::canonicalize_imported(&term, &ctx, &type_names);
        let recs = recursors(&combined, &qualified);
        term = MatchLowering::new(&combined, &recs).term(&term);
        Ok(DesugaredProgram {
            program: term,
            elabcontext: ctx,
            metadata,
            constructor_to_type,
            constructor_defs,
            inductive_decls: combined,
            local_inductive_decls: local,
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        module_resolution::CompilationOptions,
        surface_ast::STermNode,
        surface_prepare::{bind_desugared, prepare_program},
        surface_transform::parse_program,
    };
    #[test]
    fn connected_preparation_preserves_spine_prelude_and_metadata() {
        let mut fresh = FreshCounter::default();
        let p = parse_program(
            "@doc(\"hello\")\n def f(x:Int):Int:=x; def main(x:Int):Int:=f x;",
            "Main.ae",
            &mut fresh,
        )
        .unwrap();
        let p = prepare_program(&p, &[], &mut fresh).unwrap();
        let mut source = SourceSession::new(
            std::env::current_dir().unwrap(),
            None,
            vec![],
            CompilationOptions::default(),
        );
        let mut constructors = ConstructorRegistry::default();
        let mut classes = Registry::default();
        let dependencies = DependencyInterfaces::default();
        let mut extra_vars = vec![(Name::new("+", 0), SType::builtin("Bool"))];
        let mut d = DesugarSession {
            source: &mut source,
            constructors: &mut constructors,
            classes: &mut classes,
            fresh: &mut fresh,
        }
        .desugar(
            &p,
            DesugarOptions {
                is_main_hole: true,
                module_export_name: None,
                dependencies: &dependencies,
            },
            &mut extra_vars,
            |_| unreachable!("no CSV in this program"),
        )
        .unwrap();
        assert_eq!(extra_vars.len(), 29);
        assert_eq!(extra_vars[0].0.pretty(), "+"); // overwrite without reordering
        assert!(matches!(
            &*extra_vars[0].1.node,
            crate::surface_ast::STypeNode::STypePolymorphism { .. }
        ));
        assert_eq!(d.elabcontext.entries.entries().len(), 29);
        assert_eq!(
            d.metadata
                .get(&p.definitions[0].name)
                .unwrap()
                .doc
                .as_deref(),
            Some("hello")
        );
        assert!(matches!(&*d.program.node,STermNode::SRec{var_name,..} if var_name.pretty()=="f"));
        let before = fresh.count().clone();
        bind_desugared(&mut d, &mut fresh).unwrap();
        assert!(fresh.count() > &before);
    }
    #[test]
    fn metadata_only_module_does_not_invent_imports() {
        let mut fresh = FreshCounter::default();
        let p = parse_program("import Missing; def f:Int:=1;", "Main.ae", &mut fresh).unwrap();
        let p = prepare_program(&p, &[], &mut fresh).unwrap();
        let mut source = SourceSession::new(
            std::env::current_dir().unwrap(),
            None,
            vec![],
            CompilationOptions::default(),
        );
        let mut constructors = ConstructorRegistry::default();
        let mut classes = Registry::default();
        let result = DesugarSession {
            source: &mut source,
            constructors: &mut constructors,
            classes: &mut classes,
            fresh: &mut fresh,
        }
        .desugar(
            &p,
            DesugarOptions {
                is_main_hole: false,
                module_export_name: Some("Local"),
                dependencies: &DependencyInterfaces::default(),
            },
            &mut vec![],
            |_| unreachable!(),
        );
        assert!(matches!(result, Err(DesugarError::MissingInterfaces)));
    }
}
