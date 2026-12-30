//! Finite Synquid qualifier vocabulary and executable Boolean guards.
//! These are only grammar descriptions. Logical inference/abduction must
//! still establish that a guard is sufficient and inhabits its scope.
use crate::{
    ast::{
        CoreValue, DecimalInt, Liquid, LiquidNode, Literal, Term, TermNode, Type, TypeNode,
        default_location,
    },
    core_liquid::liquefy,
    core_typing::{TypingContext, type_substitution},
    inductives::ConstructorRegistry,
    liquid_typing::{LiquidContext, check, lower_context},
    name::Name,
    qualifiers::{Key, candidate_key, extract_qualifier_atoms},
    search_walk::WalkError,
    theorem_completion::{search_bindings, search_shapes_match},
    well_formed::predicate_domains,
};
use std::collections::{HashMap, HashSet};
type Result<T> = std::result::Result<T, WalkError>;
fn term(node: TermNode) -> Term {
    Term::new(node, default_location())
}
fn var(n: Name) -> Term {
    term(TermNode::Var { name: n })
}
fn apply(fun: Term, arg: Term) -> Term {
    term(TermNode::Application { fun, arg })
}
fn ann(t: Term) -> Term {
    term(TermNode::Annotation {
        expr: t,
        ty: Type::builtin("Bool"),
    })
}
fn strip_ann(t: &Term) -> Term {
    if let TermNode::Annotation { expr, .. } = &*t.node {
        expr.clone()
    } else {
        t.clone()
    }
}
fn binary(op: Name, left: Term, right: Term) -> Term {
    apply(
        apply(
            term(TermNode::TypeApplication {
                body: var(op),
                ty: Type::builtin("Int"),
            }),
            left,
        ),
        right,
    )
}
fn relation(n: &Name) -> bool {
    n.id() == &0.into() && matches!(n.pretty(), "<" | "<=" | ">" | ">=" | "==" | "!=")
}
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
enum Operand {
    Int(DecimalInt),
    Var(Name),
}
impl Operand {
    fn from_liquid(t: &Liquid) -> Option<Self> {
        match &*t.node {
            LiquidNode::Literal {
                literal: Literal::Int(i),
            } => Some(Self::Int(i.clone())),
            LiquidNode::Var { name } => Some(Self::Var(name.clone())),
            _ => None,
        }
    }
    fn term(&self) -> Term {
        match self {
            Self::Int(i) => term(TermNode::Literal {
                literal: CoreValue::Int(i.clone()),
                ty: Type::builtin("Int"),
            }),
            Self::Var(n) => var(n.clone()),
        }
    }
}
fn scalar_int(ty: &Type) -> bool {
    matches!(&*ty.base().node,TypeNode::Constructor{name,..} if name.pretty()=="Int")
}
fn distinct(atoms: impl IntoIterator<Item = Liquid>) -> Result<Vec<Liquid>> {
    let mut keys = HashSet::new();
    let mut result = vec![];
    for atom in atoms {
        if keys.insert(candidate_key(&atom).map_err(|e| format!("{e:?}"))?) {
            result.push(atom);
        }
    }
    Ok(result)
}
fn relational_ops(atoms: &[Liquid]) -> Result<Vec<Name>> {
    let mut stack: Vec<_> = atoms.iter().collect();
    let mut ops = HashSet::new();
    let mut work = 100_000;
    while let Some(t) = stack.pop() {
        if work == 0 {
            return Err(WalkError::ResourceLimit);
        }
        work -= 1;
        if let LiquidNode::App { fun, args } = &*t.node {
            if relation(fun) {
                ops.insert(fun.clone());
            }
            stack.extend(args);
        }
    }
    let mut ops: Vec<_> = ops.into_iter().collect();
    ops.sort_by(|a, b| a.pretty().cmp(b.pretty()).then_with(|| a.id().cmp(b.id())));
    Ok(ops)
}
/// Actual sorted harvested relational atoms followed by ordered relational
/// templates instantiated over visible integer variables and 0/1.
pub fn bool_terms(
    ctx: &TypingContext,
    atoms: &[Liquid],
    max_terms: Option<usize>,
) -> Result<Vec<Term>> {
    let bindings = search_bindings(ctx, false);
    let in_ctx: HashSet<_> = bindings.iter().map(|(n, _)| n.clone()).collect();
    let mut out = vec![];
    let mut seen = HashSet::new();
    let mut sorted = distinct(atoms.iter().cloned())?;
    sorted.sort_by_cached_key(|a| a.to_string());
    let emit = |out: &mut Vec<Term>,
                seen: &mut HashSet<(Name, Operand, Operand)>,
                op: &Name,
                l: &Operand,
                r: &Operand| {
        if seen.insert((op.clone(), l.clone(), r.clone())) {
            out.push(ann(binary(op.clone(), l.term(), r.term())));
        }
    };
    for atom in &sorted {
        if max_terms.is_some_and(|n| out.len() >= n) {
            return Ok(out);
        }
        let LiquidNode::App { fun, args } = &*atom.node else {
            continue;
        };
        if !relation(fun) || args.len() != 2 {
            continue;
        }
        let (Some(l), Some(r)) = (
            Operand::from_liquid(&args[0]),
            Operand::from_liquid(&args[1]),
        ) else {
            continue;
        };
        if [&l, &r]
            .into_iter()
            .any(|v| matches!(v,Operand::Var(n)if !in_ctx.contains(n)))
        {
            continue;
        }
        emit(&mut out, &mut seen, fun, &l, &r);
    }
    let ops = relational_ops(&sorted)?;
    let mut operands: Vec<_> = bindings
        .into_iter()
        .filter(|(_, ty)| scalar_int(ty))
        .map(|(n, _)| Operand::Var(n))
        .collect();
    if ops.is_empty() || operands.is_empty() {
        return Ok(out);
    }
    operands.extend([
        Operand::Int(DecimalInt(0.into())),
        Operand::Int(DecimalInt(1.into())),
    ]);
    let mut work = 100_000;
    for op in ops {
        for l in &operands {
            for r in &operands {
                if max_terms.is_some_and(|n| out.len() >= n) {
                    return Ok(out);
                }
                if work == 0 {
                    return Err(WalkError::ResourceLimit);
                }
                work -= 1;
                if l == r || matches!((l, r), (Operand::Int(_), Operand::Int(_))) {
                    continue;
                }
                emit(&mut out, &mut seen, &op, l, r);
            }
        }
    }
    Ok(out)
}
pub fn conjunctions(
    ctx: &TypingContext,
    atoms: &[Liquid],
    max_singles: usize,
    width: usize,
    max_results: usize,
) -> Result<Vec<Term>> {
    let singles = bool_terms(ctx, atoms, Some(max_singles))?;
    let n = singles.len().min(match width {
        2 => 8,
        3 => 6,
        4 => 5,
        _ => {
            return Err(WalkError::Unsupported {
                reason: "unsupported conjunction width".into(),
            });
        }
    });
    if n < width {
        return Ok(vec![]);
    }
    let mut ix: Vec<_> = (0..width).collect();
    let mut out = vec![];
    while out.len() < max_results {
        let expr = ix
            .iter()
            .map(|&i| strip_ann(&singles[i]))
            .reduce(|a, b| apply(apply(var(Name::new("&&", 0)), a), b))
            .expect("nonempty width");
        out.push(ann(expr));
        let Some(p) = (0..width).rev().find(|&p| ix[p] < n - width + p) else {
            break;
        };
        ix[p] += 1;
        for j in p + 1..width {
            ix[j] = ix[j - 1] + 1;
        }
    }
    Ok(out)
}
/// Source qualifier realization does not invent a guard; it only turns a
/// specific liquid atom into an existing executable grammar description.
pub fn realize(
    ctx: &TypingContext,
    guard: &Liquid,
    registry: &ConstructorRegistry,
) -> Result<Option<Term>> {
    realize_at(ctx, guard, registry, 0)
}
fn realize_at(
    ctx: &TypingContext,
    guard: &Liquid,
    registry: &ConstructorRegistry,
    depth: usize,
) -> Result<Option<Term>> {
    if depth > 512 {
        return Err(WalkError::ResourceLimit);
    }
    if let LiquidNode::Literal {
        literal: Literal::Bool(b),
    } = &*guard.node
    {
        return Ok(Some(term(TermNode::Literal {
            literal: CoreValue::Bool(*b),
            ty: Type::builtin("Bool"),
        })));
    }
    if let LiquidNode::Var { name } = &*guard.node
        && search_bindings(ctx, false)
            .iter()
            .any(|(n, t)| n == name && t.base().source_eq(&Type::builtin("Bool")))
    {
        return Ok(Some(var(name.clone())));
    }
    for candidate in bool_terms(ctx, std::slice::from_ref(guard), None)? {
        if liquefy(&candidate, registry)
            .map_err(|e| format!("{e:?}"))?
            .is_some_and(|atom| atom.source_eq(guard))
        {
            return Ok(Some(strip_ann(&candidate)));
        }
    }
    if let LiquidNode::App { fun, args } = &*guard.node
        && fun.id() == &0.into()
        && matches!(fun.pretty(), "&&" | "||" | "!")
    {
        let mut result = var(fun.clone());
        for arg in args {
            let Some(t) = realize_at(ctx, arg, registry, depth + 1)? else {
                return Ok(None);
            };
            result = apply(result, t);
        }
        return Ok(Some(result));
    }
    Ok(None)
}
fn type_argument(
    pattern: &Type,
    actual: &Type,
    variable: &Name,
    depth: usize,
) -> Result<Option<Type>> {
    if depth > 512 {
        return Err(WalkError::ResourceLimit);
    }
    if matches!(&*pattern.node,TypeNode::Var{name}if name==variable) {
        return Ok(Some(actual.clone()));
    }
    match (&*pattern.node, &*actual.node) {
        (TypeNode::Refined { base, .. }, _) => type_argument(base, actual, variable, depth + 1),
        (_, TypeNode::Refined { base, .. }) => type_argument(pattern, base, variable, depth + 1),
        (
            TypeNode::Constructor {
                name: a,
                args: a_args,
                ..
            },
            TypeNode::Constructor {
                name: b,
                args: b_args,
                ..
            },
        ) if a == b && a_args.len() == b_args.len() => {
            for (a, b) in a_args.iter().zip(b_args) {
                if let Some(t) = type_argument(a, b, variable, depth + 1)? {
                    return Ok(Some(t));
                }
            }
            Ok(None)
        }
        _ => Ok(None),
    }
}
fn int_measure(
    ctx: &TypingContext,
    fun: &Name,
    arg: Term,
    arg_type: &Type,
) -> Result<Option<Term>> {
    let Some(mut current) = ctx.scope.type_of(fun) else {
        return Ok(None);
    };
    let mut head = var(fun.clone());
    let mut work = 512;
    while let TypeNode::Polymorphism { name, body, .. } = &*current.node {
        if work == 0 {
            return Err(WalkError::ResourceLimit);
        }
        work -= 1;
        let mut inner = body;
        while let TypeNode::Polymorphism { body, .. }
        | TypeNode::RefinementPolymorphism { body, .. } = &*inner.node
        {
            inner = body;
        }
        let TypeNode::Abstraction { var_type, .. } = &*inner.node else {
            return Ok(None);
        };
        let Some(instance) = type_argument(var_type, arg_type, name, 0)? else {
            return Ok(None);
        };
        head = term(TermNode::TypeApplication {
            body: head,
            ty: instance.clone(),
        });
        current = type_substitution(body, name, &instance).map_err(|e| format!("{e:?}"))?;
    }
    let TypeNode::Abstraction {
        var_type, result, ..
    } = &*current.node
    else {
        return Ok(None);
    };
    Ok(
        (search_shapes_match(arg_type, var_type) && result.base().source_eq(&Type::builtin("Int")))
            .then(|| apply(head, arg)),
    )
}
fn int_operand(ctx: &TypingContext, t: &Liquid, depth: usize) -> Result<Option<Term>> {
    if depth > 512 {
        return Err(WalkError::ResourceLimit);
    }
    match &*t.node {
        LiquidNode::Literal {
            literal: Literal::Int(i),
        } => Ok(Some(Operand::Int(i.clone()).term())),
        LiquidNode::Var { name } => Ok(ctx
            .scope
            .type_of(name)
            .filter(|ty| ty.base().source_eq(&Type::builtin("Int")))
            .map(|_| var(name.clone()))),
        LiquidNode::App { fun, args } if *fun == Name::new("+", 0) && args.len() == 2 => {
            let (Some(a), Some(b)) = (
                int_operand(ctx, &args[0], depth + 1)?,
                int_operand(ctx, &args[1], depth + 1)?,
            ) else {
                return Ok(None);
            };
            Ok(Some(binary(fun.clone(), a, b)))
        }
        LiquidNode::App { fun, args } if args.len() == 1 => {
            let LiquidNode::Var { name } = &*args[0].node else {
                return Ok(None);
            };
            let Some(ty) = ctx.scope.type_of(name) else {
                return Ok(None);
            };
            int_measure(ctx, fun, var(name.clone()), &ty)
        }
        _ => Ok(None),
    }
}
/// Source TDSyn's secondary realization for an already-inferred guard
/// involving an actual typed measure or integer addition.
pub fn compile_guard(
    ctx: &TypingContext,
    guard: &Liquid,
    registry: &ConstructorRegistry,
) -> Result<Option<Term>> {
    compile_at(ctx, guard, registry, 0)
}
fn compile_at(
    ctx: &TypingContext,
    guard: &Liquid,
    registry: &ConstructorRegistry,
    depth: usize,
) -> Result<Option<Term>> {
    if depth > 512 {
        return Err(WalkError::ResourceLimit);
    }
    if let Some(t) = realize(ctx, guard, registry)? {
        return Ok(Some(t));
    }
    let LiquidNode::App { fun, args } = &*guard.node else {
        return Ok(None);
    };
    if relation(fun) && args.len() == 2 {
        let (Some(a), Some(b)) = (
            int_operand(ctx, &args[0], 0)?,
            int_operand(ctx, &args[1], 0)?,
        ) else {
            return Ok(None);
        };
        return Ok(Some(binary(fun.clone(), a, b)));
    }
    if fun.id() == &0.into() && matches!(fun.pretty(), "&&" | "||") && args.len() == 2 {
        let (Some(a), Some(b)) = (
            compile_at(ctx, &args[0], registry, depth + 1)?,
            compile_at(ctx, &args[1], registry, depth + 1)?,
        ) else {
            return Ok(None);
        };
        return Ok(Some(apply(apply(var(fun.clone()), a), b)));
    }
    if *fun == Name::new("!", 0) && !args.is_empty() {
        return Ok(
            compile_at(ctx, &args[0], registry, depth + 1)?.map(|t| apply(var(fun.clone()), t))
        );
    }
    Ok(None)
}
fn collect_sorts(
    ctx: &TypingContext,
    ty: &Type,
    sorts: &mut HashMap<Name, Type>,
    depth: usize,
) -> Result<()> {
    if depth > 512 {
        return Err(WalkError::ResourceLimit);
    }
    match &*ty.node {
        TypeNode::Refined { name, base, .. } => {
            sorts.insert(name.clone(), ty.base());
            collect_sorts(ctx, base, sorts, depth + 1)?;
        }
        TypeNode::Abstraction {
            var_name,
            var_type,
            result,
            ..
        } => {
            sorts.insert(var_name.clone(), var_type.base());
            collect_sorts(ctx, var_type, sorts, depth + 1)?;
            collect_sorts(ctx, result, sorts, depth + 1)?;
        }
        TypeNode::Polymorphism { body, .. } | TypeNode::RefinementPolymorphism { body, .. } => {
            collect_sorts(ctx, body, sorts, depth + 1)?
        }
        TypeNode::Constructor {
            args, refinements, ..
        } => {
            for a in args {
                collect_sorts(ctx, a, sorts, depth + 1)?;
            }
            for (p, sort) in refinements.iter().zip(
                ctx.datatype_predicate_sorts(ty)
                    .map_err(|e| format!("{e:?}"))?,
            ) {
                for (n, d) in p.parameters.iter().zip(predicate_domains(&sort)) {
                    sorts.insert(n.clone(), d.base());
                }
            }
        }
        _ => {}
    }
    Ok(())
}
fn variable_names(t: &Liquid, vars: &mut HashSet<Name>, depth: usize) -> Result<()> {
    if depth > 512 {
        return Err(WalkError::ResourceLimit);
    }
    match &*t.node {
        LiquidNode::Var { name } => {
            vars.insert(name.clone());
        }
        LiquidNode::App { args, .. } => {
            for a in args {
                variable_names(a, vars, depth + 1)?;
            }
        }
        _ => {}
    }
    Ok(())
}
struct Vocabulary<'a> {
    visible: Vec<(Name, Type)>,
    sorts: HashMap<Name, Type>,
    logical: LiquidContext,
    seen: HashSet<Key>,
    out: Vec<Liquid>,
    work: usize,
    registry: &'a ConstructorRegistry,
}
impl Vocabulary<'_> {
    fn insert(&mut self, atom: Liquid, exclude_constants: bool) -> Result<()> {
        if self.work == 0 {
            return Err(WalkError::ResourceLimit);
        }
        self.work -= 1;
        if exclude_constants
            && matches!(
                *atom.node,
                LiquidNode::Literal {
                    literal: Literal::Bool(_)
                }
            )
        {
            return Ok(());
        }
        let valid = match check(&self.logical, &atom, &Type::builtin("Bool")) {
            Ok(valid) => valid,
            Err(crate::core_typing::TypingError::ResourceLimit) => {
                return Err(WalkError::ResourceLimit);
            }
            Err(_) => false,
        };
        if valid
            && self
                .seen
                .insert(candidate_key(&atom).map_err(|e| format!("{e:?}"))?)
        {
            self.out.push(atom);
        }
        Ok(())
    }
    fn instantiate(&mut self, template: &Liquid, names: &[Name], index: usize) -> Result<()> {
        if self.work == 0 || index > 512 {
            return Err(WalkError::ResourceLimit);
        }
        self.work -= 1;
        if index == names.len() {
            return self.insert(template.clone(), true);
        }
        let name = &names[index];
        let choices = if self.visible.iter().any(|(n, _)| n == name) {
            vec![name.clone()]
        } else if let Some(sort) = self.sorts.get(name) {
            self.visible
                .iter()
                .filter(|(_, t)| t.source_eq(sort) || matches!(*sort.node, TypeNode::Var { .. }))
                .map(|(n, _)| n.clone())
                .collect()
        } else {
            vec![]
        };
        for n in choices {
            let sub = template
                .substitute(&Liquid::variable(n), name)
                .map_err(|e| format!("{e:?}"))?;
            self.instantiate(&sub, names, index + 1)?;
        }
        Ok(())
    }
}
/// Actual Synquid qualifier vocabulary: type-scoped placeholders and
/// Boolean subformulas, plus source relational templates. Condition
/// vocabulary excludes any atom mentioning a registered datatype value.
pub fn vocabulary(
    ctx: &TypingContext,
    goal: &Type,
    registry: &ConstructorRegistry,
    condition_only: bool,
) -> Result<Vec<Liquid>> {
    let atoms =
        extract_qualifier_atoms(ctx, Some(goal), None, None).map_err(|e| format!("{e:?}"))?;
    let mut sorts = HashMap::new();
    for (n, t) in ctx.vars() {
        sorts.insert(n, t.base());
        collect_sorts(ctx, &t, &mut sorts, 0)?;
    }
    collect_sorts(ctx, goal, &mut sorts, 0)?;
    let visible: Vec<_> = search_bindings(ctx, false)
        .into_iter()
        .filter(|(n, t)| {
            !n.pretty().starts_with("_sq_path")
                && matches!(
                    *t.base().node,
                    TypeNode::Constructor { .. } | TypeNode::Var { .. }
                )
        })
        .map(|(n, t)| (n, t.base()))
        .collect();
    let mut logical = lower_context(ctx, None, None).map_err(|e| format!("{e:?}"))?;
    logical.variables.extend(visible.iter().cloned());
    let mut stack: Vec<_> = atoms.to_vec();
    let mut templates = vec![];
    let mut keys = HashSet::new();
    let mut work = 100_000;
    while let Some(t) = stack.pop() {
        if work == 0 {
            return Err(WalkError::ResourceLimit);
        }
        work -= 1;
        if keys.insert(candidate_key(&t).map_err(|e| format!("{e:?}"))?) {
            if let LiquidNode::App { args, .. } = &*t.node {
                stack.extend(args.iter().cloned());
            }
            templates.push(t);
        }
    }
    let mut v = Vocabulary {
        visible,
        sorts,
        logical,
        seen: HashSet::new(),
        out: vec![],
        work: 100_000,
        registry,
    };
    for template in &templates {
        let mut names = HashSet::new();
        variable_names(template, &mut names, 0)?;
        let mut names: Vec<_> = names.into_iter().collect();
        names.sort_by_cached_key(|n| n.to_string());
        v.instantiate(template, &names, 0)?;
    }
    for term in bool_terms(ctx, &atoms, None)? {
        if let Some(atom) = liquefy(&term, v.registry).map_err(|e| format!("{e:?}"))? {
            v.insert(atom, false)?;
        }
    }
    let mut out = v.out;
    if condition_only {
        out.retain(|a|a.free_vars().iter().all(|n|!ctx.scope.type_of(n).is_some_and(|t|
            matches!(&*t.base().node,TypeNode::Constructor{name,..} if registry.groups.contains_key(name.pretty())))));
    }
    out.sort_by_cached_key(|a| a.to_string());
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::core_typing::app;
    #[test]
    fn relational_templates_use_only_visible_integer_operands() {
        let x = Name::new("x", 900);
        let old = Name::new("hidden", 901);
        let newer = Name::new("hidden", 902);
        let ctx = TypingContext::new(vec![])
            .with_var(x.clone(), Type::builtin("Int"))
            .with_var(old, Type::builtin("Int"))
            .with_var(newer, Type::builtin("Bool"));
        let atom = app(
            Name::new("<", 0),
            vec![
                Liquid::variable(Name::new("outside", 903)),
                Liquid::literal(Literal::Int(DecimalInt(0.into()))),
            ],
        );
        let guards = bool_terms(&ctx, &[atom], None).unwrap();
        assert_eq!(guards.len(), 4);
        assert!(
            guards.iter().all(
                |t| t.to_string().contains(&x.to_string()) && !t.to_string().contains("hidden")
            )
        );
    }
}
