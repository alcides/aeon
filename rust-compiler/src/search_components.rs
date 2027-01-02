//! Indexed source grammar components and typed productions, shared with the
//! native authored tactic monomorphizer. This layer does not claim that a
//! production is an accepted synthesis candidate.
use crate::{
    ast::{Term, TermNode, Type, TypeNode},
    core_typing::TypingContext,
    core_value_substitute::substitution_in_type,
    inductives::ConstructorRegistry,
    literal_models::{LiteralHole, base_name},
    location::Location,
    name::{FreshCounter, Name},
    search_worklist::{TypedHole, candidate_feasible, obligations},
    theorem_completion::{
        search_bindings, search_components, search_goal_key, search_shapes_match,
    },
};
use serde::{Deserialize, Serialize};
use std::{
    collections::HashMap,
    rc::{Rc, Weak},
};
type Result<T> = std::result::Result<T, String>;
pub type Entry = (Term, Type);
pub type Bucket = Option<String>;

fn loc() -> Location {
    Location::Synthesized {
        reason: "tdsyn".into(),
    }
}
fn term(node: TermNode) -> Term {
    Term::new(node, loc())
}
fn base_key(ty: &Type) -> Bucket {
    base_name(ty)
}
fn return_type(mut ty: &Type) -> &Type {
    while let TypeNode::Abstraction { result, .. } = &*ty.node {
        ty = result;
    }
    ty
}
fn bucket_items<'a>(
    all: &'a [Entry],
    index: &HashMap<Bucket, Vec<usize>>,
    key: Bucket,
) -> Vec<&'a Entry> {
    if key.is_none() {
        return all.iter().collect();
    }
    index
        .get(&key)
        .into_iter()
        .flatten()
        .chain(index.get(&None).into_iter().flatten())
        .map(|i| &all[*i])
        .collect()
}
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct SkipPolicy {
    pub target: Name,
    #[serde(default)]
    pub recursion: bool,
    #[serde(default)]
    pub unavailable: Vec<Name>,
}
impl SkipPolicy {
    pub fn skip(&self, n: &Name) -> bool {
        if self.unavailable.contains(n) {
            return true;
        }
        if n == &self.target {
            return !self.recursion;
        }
        matches!(
            n.pretty(),
            "native" | "native_import" | "print" | "$" | "__index__"
        )
    }
}
#[derive(Clone, Debug, Serialize)]
pub struct ComponentLibrary {
    pub functions: Vec<Entry>,
    pub values: Vec<Entry>,
    #[serde(skip)]
    by_return: HashMap<Bucket, Vec<usize>>,
    #[serde(skip)]
    by_first_arg: HashMap<Bucket, Vec<usize>>,
    #[serde(skip)]
    by_value: HashMap<Bucket, Vec<usize>>,
}
impl ComponentLibrary {
    fn new(entries: Vec<Entry>) -> Self {
        let mut out = Self {
            functions: vec![],
            values: vec![],
            by_return: HashMap::new(),
            by_first_arg: HashMap::new(),
            by_value: HashMap::new(),
        };
        for (t, ty) in entries {
            if let TypeNode::Abstraction { var_type, .. } = &*ty.node {
                let idx = out.functions.len();
                out.by_return
                    .entry(base_key(return_type(&ty)))
                    .or_default()
                    .push(idx);
                out.by_first_arg
                    .entry(base_key(var_type))
                    .or_default()
                    .push(idx);
                out.functions.push((t, ty));
            } else {
                let idx = out.values.len();
                out.by_value.entry(base_key(&ty)).or_default().push(idx);
                out.values.push((t, ty));
            }
        }
        out
    }
    pub fn returning(&self, goal: &Type) -> Vec<&Entry> {
        bucket_items(&self.functions, &self.by_return, base_key(goal))
    }
    pub fn accepting(&self, arg: &Type) -> Vec<&Entry> {
        bucket_items(&self.functions, &self.by_first_arg, base_key(arg))
    }
    pub fn matching(&self, goal: &Type) -> Vec<&Entry> {
        bucket_items(&self.values, &self.by_value, base_key(goal))
    }
}
struct CachedLibrary {
    context: Weak<()>,
    goal: Option<Type>,
    logical: bool,
    skip: SkipPolicy,
    registry: ConstructorRegistry,
    library: Rc<ComponentLibrary>,
}
#[derive(Default)]
pub struct LibraryCache {
    entries: Vec<CachedLibrary>,
}
impl LibraryCache {
    pub fn get(
        &mut self,
        ctx: &TypingContext,
        goal: &Type,
        logical: bool,
        skip: &SkipPolicy,
        fresh: &mut FreshCounter,
        registry: &ConstructorRegistry,
    ) -> Result<Rc<ComponentLibrary>> {
        let key = search_goal_key(goal).map_err(|e| format!("{e:?}"))?;
        let identity = ctx.identity();
        self.entries.retain(|e| e.context.strong_count() > 0);
        if let Some(e) = self.entries.iter().find(|e| {
            e.context.ptr_eq(&identity)
                && e.goal == key
                && e.logical == logical
                && e.skip == *skip
                && e.registry == *registry
        }) {
            return Ok(e.library.clone());
        }
        if self.entries.len() >= 256 {
            return Err("search component cache resource limit".into());
        }
        // Canonical key is comparison-only. Instantiate using actual
        // goal arguments/relations, not canonical replacement binders.
        let actual = goal.base();
        let components = search_components(
            ctx,
            key.as_ref().map(|_| &actual),
            logical,
            &|n| skip.skip(n),
            fresh,
            registry,
        )
        .map_err(|e| format!("{e:?}"))?;
        let library = Rc::new(ComponentLibrary::new(components));
        self.entries.push(CachedLibrary {
            context: identity,
            goal: key,
            logical,
            skip: skip.clone(),
            registry: registry.clone(),
            library: library.clone(),
        });
        Ok(library)
    }
}
pub fn is_constructor(t: &Term, registry: &ConstructorRegistry) -> bool {
    let mut cur = t;
    for _ in 0..512 {
        match &*cur.node {
            TermNode::Var { name } => {
                return registry
                    .groups
                    .values()
                    .flatten()
                    .any(|n| n == name.pretty());
            }
            TermNode::Application { fun, .. } => cur = fun,
            TermNode::Annotation { expr, .. } => cur = expr,
            TermNode::TypeApplication { body, .. }
            | TermNode::RefinementApplication { body, .. } => cur = body,
            _ => return false,
        }
    }
    false
}
pub fn concrete_vars(ctx: &TypingContext, logical: bool, skip: &SkipPolicy) -> Vec<(Name, Type)> {
    search_bindings(ctx, logical)
        .into_iter()
        .filter(|(n, t)| {
            !skip.skip(n)
                && !matches!(
                    *t.node,
                    TypeNode::Abstraction { .. }
                        | TypeNode::Polymorphism { .. }
                        | TypeNode::RefinementPolymorphism { .. }
                )
        })
        .collect()
}
#[derive(Clone, Debug, Serialize)]
pub struct Production {
    pub replacement: Term,
    pub children: Vec<TypedHole>,
}
/// Peel one actual monomorphic function signature, freshen each
/// dependent parameter into the new child's exact identity, and
/// propagate the result contract/equality down to every child.
pub fn build_application(
    ctx: &TypingContext,
    fun: &Term,
    ty: &Type,
    hole: &TypedHole,
    fresh: &mut FreshCounter,
    registry: &ConstructorRegistry,
) -> Result<Production> {
    let mut replacement = fun.clone();
    let mut rest = ty.clone();
    let mut children = vec![];
    while let TypeNode::Abstraction {
        var_name,
        var_type,
        result,
        ..
    } = &*rest.node
    {
        if children.len() >= 512 {
            return Err("search application resource limit".into());
        }
        let name = Name::new("tdsyn_hole", fresh.fresh());
        let mut next = LiteralHole::new(name.clone(), var_type.clone());
        next.refinement_domain = hole.hole.refinement_domain;
        let arg = term(TermNode::Hole { name: name.clone() });
        replacement = term(TermNode::Application {
            fun: replacement,
            arg,
        });
        children.push(TypedHole {
            hole: next,
            path: vec![],
        });
        rest = substitution_in_type(
            result,
            &term(TermNode::Var { name }),
            var_name,
            fresh,
            registry,
        )
        .map_err(|e| format!("{e:?}"))?;
    }
    let o = obligations(
        ctx,
        hole,
        &replacement,
        &children,
        Some(&rest),
        fresh,
        registry,
    )?;
    for child in &mut children {
        child.hole.bindings = o.bindings.clone();
        child.hole.constraints = o.predicates.clone();
    }
    Ok(Production {
        replacement,
        children,
    })
}
/// Single lazy-ready production. The caller chooses/describes source
/// component order first, then calls these functions on demand.
#[allow(clippy::too_many_arguments)]
pub fn close_candidate(
    ctx: &TypingContext,
    entry: &Entry,
    hole: &TypedHole,
    constructors_only: bool,
    eager: bool,
    fresh: &mut FreshCounter,
    registry: &ConstructorRegistry,
    timeout_ms: u32,
) -> Result<Option<Production>> {
    let (t, ty) = entry;
    if (constructors_only && !is_constructor(t, registry))
        || !search_shapes_match(ty, &hole.hole.expected)
    {
        return Ok(None);
    }
    let o = obligations(ctx, hole, t, &[], Some(ty), fresh, registry)?;
    if !candidate_feasible(ctx, &o, eager, fresh, registry, timeout_ms)? {
        return Ok(None);
    }
    Ok(Some(Production {
        replacement: t.clone(),
        children: vec![],
    }))
}
#[allow(clippy::too_many_arguments)]
pub fn application_candidate(
    ctx: &TypingContext,
    entry: &Entry,
    hole: &TypedHole,
    constructors_only: bool,
    eager: bool,
    fresh: &mut FreshCounter,
    registry: &ConstructorRegistry,
    timeout_ms: u32,
) -> Result<Option<Production>> {
    let (t, ty) = entry;
    if (constructors_only && !is_constructor(t, registry))
        || !search_shapes_match(return_type(ty), &hole.hole.expected)
    {
        return Ok(None);
    }
    let p = build_application(ctx, t, ty, hole, fresh, registry)?;
    let o = obligations(
        ctx,
        hole,
        &p.replacement,
        &p.children,
        None,
        fresh,
        registry,
    )?;
    if !candidate_feasible(ctx, &o, eager, fresh, registry, timeout_ms)? {
        return Ok(None);
    }
    Ok(Some(p))
}

fn bases_match(a: &Type, b: &Type) -> bool {
    let a = a.base();
    let b = b.base();
    if matches!(*a.node, TypeNode::Var { .. }) || matches!(*b.node, TypeNode::Var { .. }) {
        return a.source_eq(&b);
    }
    matches!((&*a.node,&*b.node),(TypeNode::Constructor{name:a,..},TypeNode::Constructor{name:b,..}) if a.pretty()==b.pretty())
}
fn argument_subtype(
    ctx: &TypingContext,
    a: &Type,
    b: &Type,
    fresh: &mut FreshCounter,
    registry: &ConstructorRegistry,
    timeout_ms: u32,
) -> Result<bool> {
    if a.source_eq(b) || (matches!(*a.node, TypeNode::Refined { .. }) && a.base().source_eq(b)) {
        return Ok(true);
    }
    if let (Some(a), Some(b)) = (base_key(a), base_key(b))
        && a != b
    {
        return Ok(false);
    }
    let vc = crate::subtyping::Subtyping::new(fresh, registry)
        .sub(ctx, a, b, None)
        .map_err(|e| format!("{e:?}"))?;
    Ok(crate::entailment::entailment(ctx, vc, fresh, registry, timeout_ms).proved())
}
/// Apply one in-scope concrete argument first; preserve its dependent
/// substitution and follow the source's deferred/eager argument check.
#[allow(clippy::too_many_arguments)]
pub fn forward_candidate(
    ctx: &TypingContext,
    entry: &Entry,
    variable: &(Name, Type),
    hole: &TypedHole,
    eager: bool,
    fresh: &mut FreshCounter,
    registry: &ConstructorRegistry,
    timeout_ms: u32,
) -> Result<Option<Production>> {
    let (fun, ty) = entry;
    let TypeNode::Abstraction {
        var_name,
        var_type,
        result,
        ..
    } = &*ty.node
    else {
        return Ok(None);
    };
    let (name, v_type) = variable;
    if !bases_match(v_type, var_type) {
        return Ok(None);
    }
    if !(if eager {
        argument_subtype(ctx, v_type, var_type, fresh, registry, timeout_ms)?
    } else {
        search_shapes_match(v_type, var_type)
    }) {
        return Ok(None);
    }
    let arg = term(TermNode::Var { name: name.clone() });
    let applied = term(TermNode::Application {
        fun: fun.clone(),
        arg: arg.clone(),
    });
    let remaining = substitution_in_type(result, &arg, var_name, fresh, registry)
        .map_err(|e| format!("{e:?}"))?;
    if !search_shapes_match(return_type(&remaining), &hole.hole.expected) {
        return Ok(None);
    }
    let p = if matches!(*remaining.node, TypeNode::Abstraction { .. }) {
        build_application(ctx, &applied, &remaining, hole, fresh, registry)?
    } else {
        Production {
            replacement: applied,
            children: vec![],
        }
    };
    let o = obligations(
        ctx,
        hole,
        &p.replacement,
        &p.children,
        p.children.is_empty().then_some(&remaining),
        fresh,
        registry,
    )?;
    if !candidate_feasible(ctx, &o, eager, fresh, registry, timeout_ms)? {
        return Ok(None);
    }
    Ok(Some(p))
}

/// Concrete constructor-only expansions in the ordinary typed worklist.
/// This is the lazy walk's actual first production family, with selection
/// order left to the later seeded walk rather than a fake ADT sampler.
#[derive(Clone, Debug, Serialize)]
pub struct ConstructorExpansions {
    pub close: Vec<crate::search_worklist::Partial>,
    pub applications: Vec<crate::search_worklist::Partial>,
}
#[allow(clippy::too_many_arguments)]
pub fn constructor_expansions(
    ctx: &TypingContext,
    lib: &ComponentLibrary,
    root: &crate::search_worklist::Partial,
    hole: &TypedHole,
    eager: bool,
    fresh: &mut FreshCounter,
    registry: &ConstructorRegistry,
    timeout_ms: u32,
) -> Result<ConstructorExpansions> {
    let mut out = ConstructorExpansions {
        close: vec![],
        applications: vec![],
    };
    for entry in lib.matching(&hole.hole.expected) {
        if let Some(p) =
            close_candidate(ctx, entry, hole, true, eager, fresh, registry, timeout_ms)?
        {
            let next = crate::search_worklist::expand(
                ctx,
                root,
                hole,
                &p.replacement,
                &p.children,
                root.depth,
                fresh,
                registry,
            )?;
            if next.qtt_feasible(ctx)? {
                out.close.push(next);
            }
        }
    }
    for entry in lib.returning(&hole.hole.expected) {
        if let Some(p) =
            application_candidate(ctx, entry, hole, true, eager, fresh, registry, timeout_ms)?
        {
            let depth = root.depth + usize::from(!p.children.is_empty());
            let next = crate::search_worklist::expand(
                ctx,
                root,
                hole,
                &p.replacement,
                &p.children,
                depth,
                fresh,
                registry,
            )?;
            if next.qtt_feasible(ctx)? {
                out.applications.push(next);
            }
        }
    }
    Ok(out)
}

#[derive(Clone, Debug, Serialize)]
pub struct ConstructorSite {
    pub name: Name,
    pub function: Name,
    pub goal: Type,
    pub expansions: ConstructorExpansions,
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        ast::{DecimalInt, Liquid, Literal, default_location},
        core_typing::app,
        kind::Kind,
        multiplicity::Multiplicity,
    };
    fn arrow(name: Name, arg: Type, result: Type) -> Type {
        Type::new(
            TypeNode::Abstraction {
                var_name: name,
                var_type: arg,
                result,
                multiplicity: Multiplicity::Omega,
            },
            default_location(),
        )
    }
    fn refined(n: &Name, predicate: Liquid) -> Type {
        Type::new(
            TypeNode::Refined {
                name: n.clone(),
                base: Type::builtin("Int"),
                refinement: predicate,
            },
            default_location(),
        )
    }
    fn policy(target: Name) -> SkipPolicy {
        SkipPolicy {
            target,
            recursion: false,
            unavailable: vec![],
        }
    }
    #[test]
    fn component_cache_retains_context_domain_goal_and_policy() {
        let reg = ConstructorRegistry::default();
        let mut fresh = FreshCounter::default();
        let mut cache = LibraryCache::default();
        let target = Name::new("x", 77);
        let ctx = TypingContext::new(vec![]).with_var(target.clone(), Type::builtin("Int"));
        let i = Type::builtin("Int");
        let b = Type::builtin("Bool");
        let p = policy(target.clone());
        let a = cache.get(&ctx, &i, false, &p, &mut fresh, &reg).unwrap();
        let same = cache.get(&ctx, &b, false, &p, &mut fresh, &reg).unwrap();
        // Source scalar keys have no instantiated goal.
        assert!(Rc::ptr_eq(&a, &same));
        let logical = cache.get(&ctx, &i, true, &p, &mut fresh, &reg).unwrap();
        assert!(!Rc::ptr_eq(&a, &logical));
        let mut rec = p.clone();
        rec.recursion = true;
        let included = cache.get(&ctx, &i, false, &rec, &mut fresh, &reg).unwrap();
        assert_eq!(included.values.len(), 1);
        assert!(a.values.is_empty());
        let extended = ctx.with_var(Name::new("y", 78), i.clone());
        let modified = cache
            .get(&extended, &i, false, &p, &mut fresh, &reg)
            .unwrap();
        assert_eq!(modified.values.len(), 1);
        assert!(!Rc::ptr_eq(&a, &modified));
        let mut other_reg = reg.clone();
        other_reg.groups.insert("T".into(), vec!["T_nil".into()]);
        let distinct = cache
            .get(&ctx, &i, false, &p, &mut fresh, &other_reg)
            .unwrap();
        assert!(!Rc::ptr_eq(&a, &distinct));
        drop(extended);
        drop(ctx);
        let replacement = TypingContext::new(vec![]);
        cache
            .get(&replacement, &i, false, &p, &mut fresh, &reg)
            .unwrap();
        assert_eq!(cache.entries.len(), 1);
    }
    #[test]
    fn registered_constructor_head_through_type_instantiation_and_annotation() {
        let mut reg = ConstructorRegistry::default();
        reg.groups.insert("Box".into(), vec!["Box_mk".into()]);
        let name = Name::new("Box_mk", 99);
        let var = term(TermNode::Var { name: name.clone() });
        let ty = Type::builtin("Int");
        let applied = term(TermNode::TypeApplication {
            body: var,
            ty: ty.clone(),
        });
        let annotated = term(TermNode::Annotation { expr: applied, ty });
        assert!(is_constructor(&annotated, &reg));
        assert!(!is_constructor(
            &term(TermNode::Var {
                name: Name::new("Other_mk", 99)
            }),
            &reg
        ));
    }
    #[test]
    fn dependent_constructor_production_carries_exact_argument_witness() {
        let x = Name::new("x", 201);
        let y = Name::new("y", 202);
        let v = Name::new("v", 203);
        let f = Name::new("f", 204);
        let eq = |a: Liquid, b: Liquid| app(Name::new("==", 0), vec![a, b]);
        let ty = arrow(
            x.clone(),
            Type::builtin("Int"),
            arrow(
                y.clone(),
                refined(
                    &v,
                    eq(Liquid::variable(v.clone()), Liquid::variable(x.clone())),
                ),
                refined(&v, eq(Liquid::variable(v.clone()), Liquid::variable(y))),
            ),
        );
        let goal = refined(
            &v,
            eq(
                Liquid::variable(v.clone()),
                Liquid::literal(Literal::Int(DecimalInt(3.into()))),
            ),
        );
        let ctx = TypingContext::new(vec![]).with_var(f.clone(), ty.clone());
        let mut fresh = FreshCounter::default();
        let reg = ConstructorRegistry::default();
        let hole = TypedHole {
            hole: LiteralHole::new(Name::new("h", 300), goal),
            path: vec![],
        };
        let p = build_application(
            &ctx,
            &term(TermNode::Var { name: f }),
            &ty,
            &hole,
            &mut fresh,
            &reg,
        )
        .unwrap();
        assert_eq!(p.children.len(), 2);
        let first = &p.children[0].hole;
        let second = &p.children[1].hole;
        let TypeNode::Refined { refinement, .. } = &*second.expected.node else {
            panic!("expected refined parameter")
        };
        assert!(refinement.free_vars().contains(&first.name));
        assert!(!refinement.free_vars().contains(&x));
        assert_eq!(first.bindings, second.bindings);
        assert_eq!(first.constraints, second.constraints);
        assert!(second.bindings.iter().any(|(n, _)| n == &hole.hole.name));
        // Library monomorphic nullary type specialization is cached as
        // a value, not accidentally discarded by the authored tactic.
        let a = Name::new("a", 205);
        let generic = Type::new(
            TypeNode::Polymorphism {
                name: a.clone(),
                kind: Kind::Base,
                body: Type::new(TypeNode::Var { name: a }, default_location()),
            },
            default_location(),
        );
        let ctx = ctx.with_var(Name::new("nil", 206), generic);
        let mut cache = LibraryCache::default();
        let lib = cache
            .get(
                &ctx,
                &Type::builtin("Int"),
                false,
                &policy(Name::new("h", 300)),
                &mut fresh,
                &reg,
            )
            .unwrap();
        assert_eq!(lib.values.len(), 4);
    }
}
