//! Backend-independent dictionary evidence selection for synthesis.
//! No raw dictionary constructor is admissible evidence. A selected term
//! must independently pass the same core wellformedness/check/entailment seam
//! as source check_type, not just match the dictionary's erased head.
use crate::{
    ast::{Term, TermNode, Type, TypeNode, default_location},
    bindings::BinderData,
    core_check::{CheckError, Checker},
    core_typing::{TypingContext, TypingError, type_substitution},
    core_value_substitute::substitution_in_type,
    entailment::entailment,
    inductives::ConstructorRegistry,
    kind::Kind,
    location::Location,
    name::{FreshCounter, Name},
    smt_solver::Verdict,
    theorem_completion::core_types_equal,
    well_formed::wellformed,
};
use std::{
    collections::{HashMap, HashSet},
    time::Instant,
};
type Result<T> = std::result::Result<T, String>;
pub type Parameters = Vec<(Name, Kind)>;
pub type Arguments = Vec<(Name, Type)>;

fn constructor(name: Name, args: Vec<Type>) -> Type {
    Type::new(
        TypeNode::Constructor {
            name,
            args,
            refinements: vec![],
        },
        default_location(),
    )
}
fn variable(name: Name) -> Term {
    Term::new(TermNode::Var { name }, default_location())
}
pub fn shape(ty: &Type) -> Type {
    match &*ty.node {
        TypeNode::Refined { base, .. } => shape(base),
        TypeNode::Constructor { name, args, .. } => {
            constructor(name.clone(), args.iter().map(shape).collect())
        }
        TypeNode::Abstraction {
            var_name,
            var_type,
            result,
            multiplicity,
        } => Type::new(
            TypeNode::Abstraction {
                var_name: var_name.clone(),
                var_type: shape(var_type),
                result: shape(result),
                multiplicity: *multiplicity,
            },
            ty.loc.clone(),
        ),
        _ => ty.clone(),
    }
}
pub fn scoped_kind(ctx: &TypingContext, ty: &Type) -> Result<Option<Kind>> {
    match &*ty.node {
        TypeNode::Polymorphism { .. } | TypeNode::RefinementPolymorphism { .. } => return Ok(None),
        TypeNode::Abstraction {
            var_type, result, ..
        } if !matches!(scoped_kind(ctx, var_type)?, Some(Kind::Base | Kind::Star))
            || !matches!(scoped_kind(ctx, result)?, Some(Kind::Base | Kind::Star)) =>
        {
            return Ok(None);
        }
        _ => {}
    }
    match ctx.kind_of(ty) {
        Ok(kind) => Ok(Some(kind)),
        Err(TypingError::Assertion | TypingError::Value(_)) => Ok(None),
        Err(e) => Err(format!("dictionary kind: {e:?}")),
    }
}
// The source uses repr for universe/cache order. Constructor repr is a
// dataclass repr, unlike its str; abstraction and variables use display.
// Source display for variable, refined, and function types matches repr.
// The dataclass constructor repr retains the location and predicate fields.
fn repr_key(ty: &Type) -> String {
    match &*ty.node {
        TypeNode::Constructor {
            name,
            args,
            refinements,
        } => {
            let loc = location_repr(&ty.loc);
            let predicates = refinements.iter().map(|p| {
                let parameters = p.parameters.iter().map(ToString::to_string).collect::<Vec<_>>().join(", ");
                let comma = if p.parameters.len() == 1 { "," } else { "" };
                let implicit = if p.implicit { "True" } else { "False" };
                format!("LiquidPredicate(parameters=({parameters}{comma}), body={}, implicit={implicit})", p.body)
            }).collect::<Vec<_>>().join(", ");
            format!(
                "TypeConstructor(name={name}, args=[{}], loc={loc}, refinements=[{predicates}])",
                args.iter().map(repr_key).collect::<Vec<_>>().join(", ")
            )
        }
        TypeNode::Polymorphism { name, kind, body } => format!(
            "TypePolymorphism(name={name}, kind={}, body={}, loc={})",
            kind_repr(kind),
            repr_key(body),
            location_repr(&ty.loc)
        ),
        TypeNode::RefinementPolymorphism { name, sort, body } => format!(
            "RefinementPolymorphism(name={name}, sort={}, body={}, loc={})",
            repr_key(sort),
            repr_key(body),
            location_repr(&ty.loc)
        ),
        TypeNode::Existential { binders, body } => {
            let declarations = binders
                .iter()
                .map(|(n, t)| format!("({n}, {})", repr_key(t)))
                .collect::<Vec<_>>()
                .join(", ");
            let comma = if binders.len() == 1 { "," } else { "" };
            format!(
                "ExistentialType(binders=({declarations}{comma}), body={}, loc={})",
                repr_key(body),
                location_repr(&ty.loc)
            )
        }
        _ => ty.to_string(),
    }
}
fn kind_repr(kind: &Kind) -> String {
    match kind {
        Kind::Base => "Kind.BASE".into(),
        Kind::Star => "Kind.STAR".into(),
        Kind::Arrow(domain, codomain) => format!(
            "ArrowKind(domain={}, codomain={})",
            kind_repr(domain),
            kind_repr(codomain)
        ),
    }
}
fn location_repr(loc: &Location) -> String {
    use crate::vcs::python_string_repr as quote;
    match loc {
        Location::Synthesized { reason } => {
            format!("SynthesizedLocation(reason={})", quote(reason))
        }
        Location::File { file, start, end } => format!(
            "FileLocation(file={}, start=({}, {}), end=({}, {}))",
            quote(file),
            start.line,
            start.column,
            end.line,
            end.column
        ),
    }
}
pub fn type_universe(ctx: &TypingContext, goal: &Type) -> Result<Vec<Type>> {
    #[derive(Default)]
    struct Universe {
        seen: HashSet<String>,
        ordered: Vec<Type>,
    }
    impl Universe {
        fn add(&mut self, ctx: &TypingContext, ty: &Type) -> Result<()> {
            let ty = shape(ty);
            if scoped_kind(ctx, &ty)?.is_some() && self.seen.insert(repr_key(&ty)) {
                self.ordered.push(ty);
            }
            Ok(())
        }
        fn visit(&mut self, ctx: &TypingContext, ty: &Type) -> Result<()> {
            match &*ty.node {
                TypeNode::Refined { base, .. } => self.visit(ctx, base)?,
                TypeNode::Constructor { name, args, .. } => {
                    for i in 0..=args.len() {
                        self.add(ctx, &constructor(name.clone(), args[..i].to_vec()))?;
                    }
                    for arg in args {
                        self.visit(ctx, arg)?;
                    }
                }
                TypeNode::Abstraction {
                    var_type, result, ..
                } => {
                    self.add(ctx, ty)?;
                    self.visit(ctx, var_type)?;
                    self.visit(ctx, result)?;
                }
                TypeNode::Polymorphism { body, .. }
                | TypeNode::RefinementPolymorphism { body, .. } => self.visit(ctx, body)?,
                TypeNode::Var { .. } => self.add(ctx, ty)?,
                _ => {}
            }
            Ok(())
        }
    }
    let mut universe = Universe::default();
    for (name, _) in ctx.typevars() {
        universe.add(ctx, &Type::new(TypeNode::Var { name }, default_location()))?;
    }
    universe.visit(ctx, goal)?;
    for (_, ty) in ctx.concrete_vars().iter().rev() {
        universe.visit(ctx, ty)?;
    }
    for name in ["Int", "Bool", "Float", "String"] {
        universe.add(ctx, &Type::builtin(name))?;
    }
    for entry in ctx.scope.entries() {
        if matches!(entry.data(), BinderData::TypeConstructor { .. }) {
            universe.add(ctx, &constructor(entry.name().value(), vec![]))?;
        }
    }
    Ok(universe.ordered)
}
pub fn match_types(
    ctx: &TypingContext,
    pattern: &Type,
    actual: &Type,
    parameters: &Parameters,
    substitutions: &mut Arguments,
) -> Result<bool> {
    fn bind(
        ctx: &TypingContext,
        name: &Name,
        value: &Type,
        kind: &Kind,
        subs: &mut Arguments,
    ) -> Result<bool> {
        if !scoped_kind(ctx, value)?.is_some_and(|k| k.compatible_with(kind)) {
            return Ok(false);
        }
        if let Some((_, old)) = subs.iter().find(|(n, _)| n == name) {
            return Ok(core_types_equal(old, value));
        }
        subs.push((name.clone(), value.clone()));
        Ok(true)
    }
    let (pattern, actual) = (shape(pattern), shape(actual));
    match (&*pattern.node, &*actual.node) {
        (TypeNode::Var { name }, _) if parameters.iter().any(|(n, _)| n == name) => {
            let k = &parameters
                .iter()
                .find(|(n, _)| n == name)
                .expect("guarded")
                .1;
            bind(ctx, name, &actual, k, substitutions)
        }
        (TypeNode::Constructor { name, args, .. }, _)
            if parameters.iter().any(|(n, _)| n == name) =>
        {
            let k = &parameters
                .iter()
                .find(|(n, _)| n == name)
                .expect("guarded")
                .1;
            if args.is_empty() {
                return bind(ctx, name, &actual, k, substitutions);
            }
            let TypeNode::Constructor {
                name: an, args: aa, ..
            } = &*actual.node
            else {
                return Ok(false);
            };
            let Some(boundary) = aa.len().checked_sub(args.len()) else {
                return Ok(false);
            };
            if !bind(
                ctx,
                name,
                &constructor(an.clone(), aa[..boundary].to_vec()),
                k,
                substitutions,
            )? {
                return Ok(false);
            }
            for (p, a) in args.iter().zip(&aa[boundary..]) {
                if !match_types(ctx, p, a, parameters, substitutions)? {
                    return Ok(false);
                }
            }
            Ok(true)
        }
        (
            TypeNode::Constructor {
                name: pn, args: pa, ..
            },
            TypeNode::Constructor {
                name: an, args: aa, ..
            },
        ) => {
            if pn != an || pa.len() != aa.len() {
                return Ok(false);
            }
            for (p, a) in pa.iter().zip(aa) {
                if !match_types(ctx, p, a, parameters, substitutions)? {
                    return Ok(false);
                }
            }
            Ok(true)
        }
        (
            TypeNode::Abstraction {
                var_type: p,
                result: pr,
                ..
            },
            TypeNode::Abstraction {
                var_type: a,
                result: ar,
                ..
            },
        ) => Ok(match_types(ctx, p, a, parameters, substitutions)?
            && match_types(ctx, pr, ar, parameters, substitutions)?),
        _ => Ok(core_types_equal(&pattern, &actual)),
    }
}
fn schema(mut ty: &Type) -> (Parameters, &Type) {
    let mut parameters = vec![];
    while let TypeNode::Polymorphism { name, kind, body } = &*ty.node {
        if let Some((_, k)) = parameters.iter_mut().find(|(n, _)| n == name) {
            *k = kind.clone();
        } else {
            parameters.push((name.clone(), kind.clone()));
        }
        ty = body;
    }
    (parameters, ty)
}
fn type_size(ty: &Type) -> usize {
    match &*ty.node {
        TypeNode::Refined { base, .. } => type_size(base),
        TypeNode::Constructor { args, .. } => 1 + args.iter().map(type_size).sum::<usize>(),
        TypeNode::Abstraction {
            var_type, result, ..
        } => 1 + type_size(var_type) + type_size(result),
        _ => 1,
    }
}
fn apply_types(mut term: Term, mut ty: Type, args: &Arguments) -> Result<(Term, Type)> {
    while let TypeNode::Polymorphism { name, body, .. } = &*ty.node {
        let Some((_, a)) = args.iter().find(|(n, _)| n == name) else {
            break;
        };
        term = Term::new(
            TermNode::TypeApplication {
                body: term,
                ty: a.clone(),
            },
            default_location(),
        );
        ty = type_substitution(body, name, a)
            .map_err(|e| format!("dictionary type application: {e:?}"))?;
    }
    Ok((term, ty))
}

pub struct DictionaryResolver<'a> {
    ctx: &'a TypingContext,
    universe: &'a [Type],
    registry: &'a ConstructorRegistry,
    deadline: Option<Instant>,
    timeout_ms: u32,
    given: HashSet<Name>,
    classes: HashSet<Name>,
    values: Vec<(Name, Type)>,
    providers: Vec<(Name, Type)>,
    cache: HashMap<(String, bool), Term>,
    work: usize,
}
impl<'a> DictionaryResolver<'a> {
    pub fn new(
        ctx: &'a TypingContext,
        universe: &'a [Type],
        registry: &'a ConstructorRegistry,
        given: HashSet<Name>,
        exclude: &HashSet<Name>,
        deadline: Option<Instant>,
        timeout_ms: u32,
    ) -> Self {
        let classes: HashSet<_> = ctx
            .scope
            .entries()
            .iter()
            .filter(|e| {
                matches!(
                    e.data(),
                    BinderData::TypeConstructor {
                        is_typeclass: true,
                        ..
                    }
                )
            })
            .map(|e| e.name().value())
            .collect();
        let constructors = classes
            .iter()
            .filter_map(|n| registry.constructor_order(n.pretty()))
            .flatten()
            .map(String::as_str)
            .collect::<HashSet<_>>();
        let mut result = Self {
            ctx,
            universe,
            registry,
            deadline,
            timeout_ms,
            given,
            classes,
            values: vec![],
            providers: vec![],
            cache: HashMap::new(),
            work: 0,
        };
        for (name, ty) in ctx.concrete_vars() {
            if constructors.contains(name.pretty()) || exclude.contains(&name) {
                continue;
            }
            if result.is_dictionary(&ty) {
                result.values.push((name, ty));
                continue;
            }
            let (_, mut body) = schema(&ty);
            while let TypeNode::Abstraction {
                var_type,
                result: r,
                ..
            } = &*body.node
            {
                if !result.is_dictionary(var_type) {
                    break;
                }
                body = r;
            }
            if result.is_dictionary(body) {
                result.providers.push((name, ty));
            }
        }
        result
    }
    pub fn is_dictionary(&self, ty: &Type) -> bool {
        let base = ty.base();
        matches!(&*base.node, TypeNode::Constructor { name, .. } if self.classes.contains(name))
    }
    fn tick(&mut self) -> Result<bool> {
        if self.deadline.is_some_and(|d| Instant::now() >= d) {
            return Ok(false);
        }
        self.work += 1;
        if self.work > 100_000 {
            return Err("dictionary resolution resource limit".into());
        }
        Ok(true)
    }
    pub fn checked(&self, term: &Term, goal: &Type, fresh: &mut FreshCounter) -> Result<bool> {
        match wellformed(self.ctx, goal, &Kind::Star, fresh) {
            Ok(true) => {}
            Ok(false) | Err(TypingError::Assertion | TypingError::Value(_)) => return Ok(false),
            Err(e) => return Err(format!("dictionary wellformedness: {e:?}")),
        }
        let mut checker =
            Checker::new(fresh, self.registry).with_native_entailment(self.timeout_ms);
        let checked = checker.check(self.ctx, term, goal);
        if let Some(v) = checker
            .auxiliary_results()
            .iter()
            .find(|v| matches!(v, Verdict::Unknown { .. } | Verdict::Unsupported { .. }))
        {
            return Err(format!("dictionary auxiliary entailment: {v:?}"));
        }
        let goal = match checked {
            Ok(c) => c,
            Err(CheckError::Typing(TypingError::ResourceLimit)) => {
                return Err("dictionary checker resource limit".into());
            }
            Err(CheckError::Deferred(reason)) => {
                return Err(format!("dictionary checker deferred: {reason}"));
            }
            Err(_) => return Ok(false),
        };
        match entailment(self.ctx, goal, fresh, self.registry, self.timeout_ms) {
            Verdict::Valid => Ok(true),
            Verdict::Invalid { .. } => Ok(false),
            v => Err(format!("dictionary entailment: {v:?}")),
        }
    }
    pub fn resolve(&mut self, goal: &Type, fresh: &mut FreshCounter) -> Result<Option<Term>> {
        if !self.given.is_empty()
            && let Some(local) = self.resolve_inner(goal, &[], &[], true, fresh)?
        {
            return Ok(Some(local));
        }
        self.resolve_inner(goal, &[], &[], false, fresh)
    }
    fn resolve_inner(
        &mut self,
        goal: &Type,
        trail: &[String],
        providers: &[(Name, usize)],
        only_given: bool,
        fresh: &mut FreshCounter,
    ) -> Result<Option<Term>> {
        if !self.tick()? {
            return Ok(None);
        }
        if trail.len() > 256 {
            return Err("dictionary resolution depth limit".into());
        }
        let key = repr_key(goal);
        if let Some(term) = self.cache.get(&(key.clone(), only_given)) {
            return Ok(Some(term.clone()));
        }
        if trail.contains(&key) || !self.is_dictionary(goal) {
            return Ok(None);
        }
        for (name, ty) in self.values.iter().rev() {
            if only_given && !self.given.contains(name) {
                continue;
            }
            let term = variable(name.clone());
            if core_types_equal(&shape(ty), &shape(goal)) && self.checked(&term, goal, fresh)? {
                self.cache.insert((key, only_given), term.clone());
                return Ok(Some(term));
            }
        }
        let size = type_size(goal);
        let mut next_trail = trail.to_vec();
        next_trail.push(key.clone());
        for i in 0..self.providers.len() {
            let (name, ty) = self.providers[i].clone();
            if providers.iter().any(|(n, old)| n == &name && size >= *old) {
                continue;
            }
            let (parameters, mut result) = schema(&ty);
            if only_given
                && !matches!(&*result.node, TypeNode::Abstraction { .. })
                && !self.given.contains(&name)
            {
                continue;
            }
            while let TypeNode::Abstraction { result: r, .. } = &*result.node {
                result = r;
            }
            let mut bindings = vec![];
            if !match_types(self.ctx, result, goal, &parameters, &mut bindings)? {
                continue;
            }
            let remaining: Vec<_> = parameters
                .into_iter()
                .filter(|(n, _)| !bindings.iter().any(|(a, _)| a == n))
                .collect();
            let mut path = providers.to_vec();
            path.push((name.clone(), size));
            let selection = ProviderSelection {
                name: &name,
                ty: &ty,
                goal,
                trail: &next_trail,
                providers: &path,
                only_given,
            };
            if let Some(term) =
                self.choose_arguments(&selection, &remaining, &mut bindings, fresh)?
            {
                self.cache.insert((key, only_given), term.clone());
                return Ok(Some(term));
            }
        }
        Ok(None)
    }
    fn choose_arguments(
        &mut self,
        selection: &ProviderSelection<'_>,
        remaining: &[(Name, Kind)],
        bindings: &mut Arguments,
        fresh: &mut FreshCounter,
    ) -> Result<Option<Term>> {
        if !self.tick()? {
            return Ok(None);
        }
        if let Some(((name, expected), rest)) = remaining.split_first() {
            for ty in self.universe {
                if scoped_kind(self.ctx, ty)?.is_some_and(|actual| actual.compatible_with(expected))
                {
                    bindings.push((name.clone(), ty.clone()));
                    let term = self.choose_arguments(selection, rest, bindings, fresh)?;
                    bindings.pop();
                    if term.is_some() {
                        return Ok(term);
                    }
                }
            }
            return Ok(None);
        }
        let (mut term, mut current) = apply_types(
            variable(selection.name.clone()),
            selection.ty.clone(),
            bindings,
        )?;
        while let TypeNode::Abstraction {
            var_type,
            var_name,
            result,
            ..
        } = &*current.node
        {
            let Some(evidence) = self.resolve_inner(
                var_type,
                selection.trail,
                selection.providers,
                selection.only_given,
                fresh,
            )?
            else {
                return Ok(None);
            };
            current = substitution_in_type(result, &evidence, var_name, fresh, self.registry)
                .map_err(|e| format!("dictionary prerequisite substitution: {e:?}"))?;
            term = Term::new(
                TermNode::Application {
                    fun: term,
                    arg: evidence,
                },
                default_location(),
            );
        }
        Ok(self.checked(&term, selection.goal, fresh)?.then_some(term))
    }
}
struct ProviderSelection<'a> {
    name: &'a Name,
    ty: &'a Type,
    goal: &'a Type,
    trail: &'a [String],
    providers: &'a [(Name, usize)],
    only_given: bool,
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        bindings::{Binder, SharedName},
        core_typing::{abstraction, var},
        multiplicity::Multiplicity,
    };
    fn declaration(name: &Name, arg: &Name, is_typeclass: bool) -> Binder<Type> {
        Binder::new(
            SharedName::new(name.clone()),
            BinderData::TypeConstructor {
                args: vec![SharedName::new(arg.clone())],
                arg_kinds: vec![Kind::Base],
                rforalls: vec![],
                linear: false,
                is_typeclass,
            },
        )
    }
    #[test]
    fn universe_and_matching_preserve_order_and_multiplicity() {
        let a = Name::new("a", 19);
        let f = Name::new("f", 20);
        let list = Name::new("List", 21);
        let i = Type::builtin("Int");
        let ctx = TypingContext::new(vec![declaration(&list, &a, false)])
            .with_binding(a.clone(), BinderData::TypeVariable(Kind::Base))
            .with_binding(
                f.clone(),
                BinderData::TypeVariable(Kind::arrow(Kind::Base, Kind::Base)),
            );
        let goal = constructor(list.clone(), vec![i.clone()]);
        let universe = type_universe(&ctx, &goal).unwrap();
        assert_eq!(
            &universe[..5],
            &[
                var(a.clone()),
                var(f.clone()),
                constructor(list.clone(), vec![]),
                goal.clone(),
                i.clone()
            ]
        );
        let mut substitutions = vec![];
        assert!(
            match_types(
                &ctx,
                &constructor(f.clone(), vec![var(a.clone())]),
                &goal,
                &vec![
                    (f.clone(), Kind::arrow(Kind::Base, Kind::Base)),
                    (a.clone(), Kind::Base)
                ],
                &mut substitutions
            )
            .unwrap()
        );
        assert_eq!(
            substitutions,
            vec![(f, constructor(list, vec![])), (a, i.clone())]
        );
        let linear = Type::new(
            TypeNode::Abstraction {
                var_name: Name::new("x", 1),
                var_type: i.clone(),
                result: i,
                multiplicity: Multiplicity::One,
            },
            default_location(),
        );
        assert_eq!(shape(&linear), linear);
    }
    #[test]
    fn given_projection_beats_global_and_constructor_is_excluded() {
        let a = Name::new("a", 20);
        let c = Name::new("C", 21);
        let d = Name::new("D", 22);
        let i = Type::builtin("Int");
        let goal = constructor(c.clone(), vec![i.clone()]);
        let given_ty = constructor(d.clone(), vec![i]);
        let global = Name::new("global", 23);
        let given = Name::new("given", 24);
        let projection = Name::new("project", 25);
        let raw = Name::new("C_make", 26);
        let ctx = TypingContext::new(vec![declaration(&c, &a, true), declaration(&d, &a, true)])
            .with_var(global.clone(), goal.clone())
            .with_var(raw.clone(), goal.clone())
            .with_var(
                projection.clone(),
                abstraction(Name::new("arg", 27), given_ty.clone(), goal.clone()),
            )
            .with_var(given.clone(), given_ty);
        let mut registry = ConstructorRegistry::default();
        registry.register_constructors("C", vec!["C_make".into()], 1, Default::default());
        let universe = type_universe(&ctx, &goal).unwrap();
        let mut fresh = FreshCounter::default();
        let mut resolver = DictionaryResolver::new(
            &ctx,
            &universe,
            &registry,
            HashSet::from([given.clone()]),
            &HashSet::new(),
            None,
            1000,
        );
        let evidence = resolver.resolve(&goal, &mut fresh).unwrap().unwrap();
        let expected = Term::new(
            TermNode::Application {
                fun: variable(projection),
                arg: variable(given),
            },
            default_location(),
        );
        assert!(evidence.source_eq(&expected));
        let before = fresh.count().clone();
        assert!(
            resolver
                .resolve(&goal, &mut fresh)
                .unwrap()
                .unwrap()
                .source_eq(&expected)
        );
        assert_eq!(fresh.count(), &before);
        let mut resolver = DictionaryResolver::new(
            &ctx,
            &universe,
            &registry,
            HashSet::new(),
            &HashSet::from([global, Name::new("project", 25)]),
            None,
            1000,
        );
        assert!(resolver.resolve(&goal, &mut fresh).unwrap().is_none());
    }
}
