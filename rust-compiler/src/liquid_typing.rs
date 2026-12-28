//! Sort inference for first-order refinements. Sort inference is not SMT
//! entailment: a Bool predicate may be unprovable, including literal false.
use crate::{
    ast::{Liquid, LiquidNode, Literal, Type, TypeNode},
    bindings::BinderData,
    core_typing::{Result, TypingContext, TypingError},
    name::Name,
};
use std::collections::{HashMap, HashSet};

#[derive(Default)]
pub struct LiquidContext {
    pub known_types: Vec<Type>,
    pub variables: HashMap<Name, Type>,
    pub functions: HashMap<Name, Vec<Type>>,
    pub implicit_evidence: HashSet<Name>,
}
pub fn liquid_admissible(t: &Type) -> Option<Type> {
    match &*t.node {
        TypeNode::Constructor { .. } | TypeNode::Var { .. } => Some(t.clone()),
        TypeNode::Refined { base, .. } if matches!(*base.node, TypeNode::Var { .. }) => {
            Some(base.clone())
        }
        _ => None,
    }
}
pub fn lower_abstraction_type(t: &Type) -> Result<Vec<Type>> {
    let mut args = vec![];
    let mut ty = t;
    loop {
        match &*ty.node {
            TypeNode::Top => {
                args.push(Type::builtin("Unit"));
                return Ok(args);
            }
            TypeNode::Var { .. } if args.is_empty() => return Err(TypingError::Assertion),
            TypeNode::Var { .. } | TypeNode::Constructor { .. } => {
                args.push(ty.clone());
                return Ok(args);
            }
            TypeNode::Refined { base, .. } => {
                args.push(if matches!(*base.node, TypeNode::Top) {
                    Type::builtin("Unit")
                } else {
                    base.clone()
                });
                return Ok(args);
            }
            TypeNode::Abstraction {
                var_type, result, ..
            } => {
                let domain = if let TypeNode::Refined { base, .. } = &*var_type.node {
                    base
                } else {
                    var_type
                };
                args.push(match &*domain.node {
                    TypeNode::Var { .. } | TypeNode::Constructor { .. } => domain.clone(),
                    TypeNode::Top => Type::builtin("Unit"),
                    _ => Type::builtin("Int"),
                });
                ty = if matches!(*var_type.node, TypeNode::Refined { .. }) {
                    if let TypeNode::Refined { base, .. } = &*result.node {
                        base
                    } else {
                        result
                    }
                } else {
                    result
                };
            }
            TypeNode::Polymorphism { body, .. } | TypeNode::RefinementPolymorphism { body, .. } => {
                // Source drops previously accumulated arguments at a nested forall.
                args.clear();
                ty = body;
            }
            _ => return Err(TypingError::Assertion),
        }
    }
}
fn constructor_named(t: &Type, name: &str) -> bool {
    matches!(&*t.node,TypeNode::Constructor{name:n,..} if n.pretty()==name)
}
impl LiquidContext {
    fn add_var(
        &mut self,
        name: Name,
        t: &Type,
        needed: Option<&HashSet<Name>>,
        depth: usize,
    ) -> Result<()> {
        if depth > 512 {
            return Err(TypingError::ResourceLimit);
        }
        if needed.is_some_and(|n| !n.contains(&name))
            && !matches!(*t.node, TypeNode::Existential { .. })
        {
            return Ok(());
        }
        match &*t.node {
            TypeNode::Existential { binders, body } => {
                for (n, t) in binders {
                    self.add_var(n.clone(), t, needed, depth + 1)?;
                }
                self.add_var(name, body, needed, depth + 1)?;
            }
            TypeNode::Constructor { .. } | TypeNode::Var { .. } => {
                if let TypeNode::Var { name } = &*t.node {
                    self.known_types.push(name_constructor(name));
                }
                self.variables.insert(name, t.clone());
            }
            TypeNode::Refined { base, .. } if base.is_base() => {
                self.add_var(name, base, needed, depth + 1)?
            }
            TypeNode::Abstraction { .. }
            | TypeNode::Polymorphism { .. }
            | TypeNode::RefinementPolymorphism { .. } => {
                let signature = lower_abstraction_type(t)?;
                if name.pretty() == "Array_get"
                    && signature.len() == 4
                    && (constructor_named(&signature[0], "Copy")
                        || constructor_named(&signature[0], "Copy_Copy"))
                    && constructor_named(&signature[1], "Array")
                    && signature[2].source_eq(&Type::builtin("Int"))
                {
                    self.implicit_evidence.insert(name.clone());
                }
                self.functions.insert(name, signature);
            }
            _ => return Err(TypingError::Assertion),
        }
        Ok(())
    }
}
fn name_constructor(name: &Name) -> Type {
    Type::new(
        TypeNode::Constructor {
            name: name.clone(),
            args: vec![],
            refinements: vec![],
        },
        crate::ast::default_location(),
    )
}
pub fn lower_context(
    ctx: &TypingContext,
    needed: Option<&HashSet<Name>>,
    bound: Option<(&Name, &Type)>,
) -> Result<LiquidContext> {
    let mut out = LiquidContext {
        known_types: ["Unit", "Bool", "Int", "Float", "String", "Set", "Tensor"]
            .into_iter()
            .map(Type::builtin)
            .collect(),
        ..Default::default()
    };
    if let Some(needed) = needed {
        let mut resolved = vec![];
        for name in needed {
            let ty = if let Some((n, t)) = bound
                && n == name
            {
                Some(t.clone())
            } else {
                ctx.scope.type_of(name)
            };
            if let Some(ty) = ty
                && !matches!(*ty.node, TypeNode::Existential { .. })
            {
                resolved.push((name, ty));
            } else {
                break;
            }
        }
        if resolved.len() == needed.len() {
            for (name, ty) in resolved {
                out.add_var(name.clone(), &ty, Some(needed), 0)?;
            }
            return Ok(out);
        }
    }
    for entry in ctx.scope.entries().iter().rev() {
        let name = entry.name().value();
        let wanted = needed.is_none_or(|n| n.contains(&name));
        match entry.data() {
            BinderData::Refinement(ty) => {
                if wanted {
                    out.functions.insert(name, lower_abstraction_type(&ty)?);
                }
            }
            BinderData::Variable(ty) | BinderData::Reflected { ty, .. } => {
                if wanted || matches!(*ty.node, TypeNode::Existential { .. }) {
                    out.add_var(name, &ty, needed, 0)?;
                }
            }
            BinderData::TypeVariable(_) => out.known_types.push(name_constructor(&name)),
            BinderData::Uninterpreted(ty)
                if matches!(
                    *ty.node,
                    TypeNode::Abstraction { .. }
                        | TypeNode::Polymorphism { .. }
                        | TypeNode::RefinementPolymorphism { .. }
                ) =>
            {
                if wanted {
                    out.functions.insert(name, lower_abstraction_type(&ty)?);
                }
            }
            BinderData::TypeConstructor { .. } => {}
            _ => return Err(TypingError::Assertion),
        }
    }
    if let Some((name, ty)) = bound {
        out.add_var(name.clone(), ty, needed, 0)?;
    }
    Ok(out)
}
fn liquid_error(message: impl Into<String>) -> TypingError {
    TypingError::Liquid(message.into())
}
fn resolve(t: &Type, eq: &HashMap<Name, Type>, depth: usize) -> Result<Type> {
    if depth > 512 {
        return Err(TypingError::ResourceLimit);
    }
    match &*t.node {
        TypeNode::Refined { base, .. } => resolve(base, eq, depth + 1),
        TypeNode::Constructor {
            name,
            args,
            refinements,
        } => Ok(Type::new(
            TypeNode::Constructor {
                name: name.clone(),
                args: args
                    .iter()
                    .map(|t| resolve(t, eq, depth + 1))
                    .collect::<Result<_>>()?,
                refinements: refinements.clone(),
            },
            t.loc.clone(),
        )),
        TypeNode::Var { name } => {
            if let Some(t) = eq.get(name) {
                resolve(t, eq, depth + 1)
            } else {
                Ok(t.clone())
            }
        }
        _ => Err(TypingError::Assertion),
    }
}
fn occurs(t: &Type, name: &Name) -> bool {
    match &*t.node {
        TypeNode::Var { name: n } => n == name,
        TypeNode::Constructor { args, .. } => args.iter().any(|a| occurs(a, name)),
        _ => false,
    }
}
fn numeric(t: &Type) -> bool {
    constructor_named(t, "Int") || constructor_named(t, "Float")
}
fn peel(t: &Type) -> &Type {
    if let TypeNode::Refined { base, .. } = &*t.node {
        peel(base)
    } else {
        t
    }
}
fn unify(actual: &Type, expected: &Type, eq: &mut HashMap<Name, Type>, depth: usize) -> Result<()> {
    if depth > 512 {
        return Err(TypingError::ResourceLimit);
    }
    let (actual, expected) = (peel(actual), peel(expected));
    match (&*actual.node, &*expected.node) {
        (_, TypeNode::Var { name }) => {
            let r = if actual.is_base() {
                resolve(actual, eq, 0)?
            } else {
                actual.clone()
            };
            if eq.contains_key(name) {
                let bound = resolve(expected, eq, 0)?;
                if !bound.source_eq(&r) {
                    if numeric(&bound) && numeric(&r) {
                        eq.insert(name.clone(), Type::builtin("Float"));
                    } else {
                        return Err(liquid_error("inconsistent polymorphic argument sort"));
                    }
                }
            } else {
                if !r.is_base() {
                    return Err(TypingError::Assertion);
                }
                if !matches!(&*r.node,TypeNode::Var{name:n} if n==name) {
                    if occurs(&r, name) {
                        return Err(liquid_error("recursive sort equation"));
                    }
                    eq.insert(name.clone(), r);
                }
            }
        }
        (
            TypeNode::Constructor {
                name: a, args: aa, ..
            },
            TypeNode::Constructor {
                name: b, args: ba, ..
            },
        ) if a.pretty() == "Set" && b.pretty() == "Set" => {
            let default = [Type::builtin("Int")];
            let aa = if aa.is_empty() { &default[..] } else { aa };
            let ba = if ba.is_empty() { &default[..] } else { ba };
            if aa.len() != ba.len() {
                return Err(liquid_error("Set arity mismatch"));
            }
            for (a, b) in aa.iter().zip(ba) {
                unify(a, b, eq, depth + 1)?;
            }
        }
        (
            TypeNode::Constructor {
                name: a, args: aa, ..
            },
            TypeNode::Constructor {
                name: b, args: ba, ..
            },
        ) if a == b && aa.len() == ba.len() => {
            for (a, b) in aa.iter().zip(ba) {
                unify(a, b, eq, depth + 1)?;
            }
        }
        _ if numeric(actual) && numeric(expected) => {}
        _ => return Err(liquid_error("argument sort mismatch")),
    }
    Ok(())
}
fn instantiate(schema: &Type, expected: &Type) -> Type {
    match (&*schema.node, &*expected.node) {
        (TypeNode::Var { .. }, _) => expected.clone(),
        (
            TypeNode::Constructor { name, args, .. },
            TypeNode::Constructor {
                name: n, args: es, ..
            },
        ) if name == n && args.len() == es.len() => Type::new(
            TypeNode::Constructor {
                name: name.clone(),
                args: args
                    .iter()
                    .zip(es)
                    .map(|(a, b)| instantiate(a, b))
                    .collect(),
                refinements: vec![],
            },
            schema.loc.clone(),
        ),
        _ => schema.clone(),
    }
}
fn nullary_schema(ctx: &LiquidContext, t: &Liquid) -> bool {
    matches!(&*t.node,LiquidNode::Var{name} if !ctx.variables.contains_key(name)&&ctx.functions.get(name).is_some_and(|f| f.len()==1))
}
pub fn infer(ctx: &LiquidContext, liq: &Liquid) -> Result<Type> {
    infer_inner(ctx, liq, 0)
}
fn infer_inner(ctx: &LiquidContext, liq: &Liquid, depth: usize) -> Result<Type> {
    if depth > 512 {
        return Err(TypingError::ResourceLimit);
    }
    let rec = |l: &Liquid| infer_inner(ctx, l, depth + 1);
    match &*liq.node {
        LiquidNode::Literal { literal } => Ok(Type::builtin(match literal {
            Literal::Bool(_) => "Bool",
            Literal::Int(_) => "Int",
            Literal::Float(_) => "Float",
            Literal::String(_) => "String",
            Literal::Unit => "Unit",
        })),
        LiquidNode::Var { name } => {
            if let Some(t) = ctx.variables.get(name) {
                if t.is_base() {
                    Ok(t.clone())
                } else {
                    Err(liquid_error("invalid variable sort"))
                }
            } else if let Some(t) = ctx.functions.get(name).filter(|f| f.len() == 1) {
                Ok(t[0].clone())
            } else {
                Err(liquid_error(format!("Variable {name} not in context")))
            }
        }
        LiquidNode::App { fun, args } if fun.pretty() == "ite" && args.len() == 3 => {
            let cond = rec(&args[0])?;
            if !constructor_named(&cond, "Bool") {
                return Err(liquid_error("ite condition must be Bool"));
            }
            let t = rec(&args[1])?;
            let e = rec(&args[2])?;
            if !t.source_eq(&e)
                && !matches!(*t.node, TypeNode::Var { .. })
                && !matches!(*e.node, TypeNode::Var { .. })
            {
                return Err(liquid_error("ite branch mismatch"));
            }
            Ok(if matches!(*t.node, TypeNode::Var { .. }) {
                e
            } else {
                t
            })
        }
        LiquidNode::App { fun, args } => {
            let f = ctx
                .functions
                .get(fun)
                .ok_or_else(|| liquid_error(format!("Function {fun} not in context")))?;
            let f = if ctx.implicit_evidence.contains(fun) && args.len() == 2 {
                f.get(1..).ok_or(TypingError::Index)?
            } else {
                f
            };
            if f.len() != args.len() + 1 {
                return Err(liquid_error("function arity mismatch"));
            }
            let mut eq = HashMap::new();
            let mut types = vec![];
            let mut pairs = args.iter().zip(f).collect::<Vec<_>>();
            if matches!(fun.pretty(), "==" | "!=") {
                if args.len() < 2 {
                    return Err(TypingError::Index);
                }
                if nullary_schema(ctx, &args[0]) && !nullary_schema(ctx, &args[1]) {
                    pairs.reverse();
                }
            }
            for (a, e) in pairs {
                let mut k = rec(a)?;
                if nullary_schema(ctx, a) {
                    k = instantiate(&k, &resolve(e, &eq, 0)?);
                    if !k.is_base() {
                        return Err(TypingError::Assertion);
                    }
                }
                unify(&k, e, &mut eq, 0)?;
                types.push(k);
            }
            let first = types.first().ok_or(TypingError::Index)?;
            if matches!(
                fun.pretty(),
                "<" | "<=" | ">" | ">=" | "+" | "-" | "*" | "/"
            ) && !matches!(*first.node, TypeNode::Var { .. })
                && !numeric(first)
            {
                return Err(liquid_error(
                    "ordered/arithmetic operator requires Int or Float",
                ));
            }
            if matches!(fun.pretty(), "==" | "!=") && !first.is_base() {
                return Err(liquid_error("equality requires a base sort"));
            }
            resolve(f.last().ok_or(TypingError::Index)?, &eq, 0)
        }
        LiquidNode::Horn { .. } => Ok(Type::builtin("Bool")),
        _ => Err(TypingError::Assertion),
    }
}
pub fn check(ctx: &LiquidContext, liq: &Liquid, expected: &Type) -> Result<bool> {
    match infer(ctx, liq) {
        Ok(t) => Ok(t.source_eq(expected)),
        Err(TypingError::Liquid(_)) => Ok(false),
        Err(e) => Err(e),
    }
}
pub fn typecheck_liquid(
    ctx: &TypingContext,
    liq: &Liquid,
    bound: Option<(&Name, &Type)>,
) -> Result<Type> {
    let needed = liq.free_vars().into_iter().collect::<HashSet<_>>();
    let lctx = if needed.is_empty() {
        LiquidContext::default()
    } else {
        lower_context(ctx, Some(&needed), bound)?
    };
    infer(&lctx, liq)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        core_typing::{abstraction, app, var},
        name::FreshCounter,
    };
    #[test]
    fn numeric_unification_widens_shared_type_variable() {
        let mut ctx = LiquidContext::default();
        let a = var(Name::new("a", 4));
        let plus = Name::new("+", 0);
        ctx.functions
            .insert(plus.clone(), vec![a.clone(), a.clone(), a]);
        let l = app(
            plus,
            vec![
                Liquid::literal(Literal::Int(crate::ast::DecimalInt(0.into()))),
                Liquid::literal(Literal::from_float(2.5)),
            ],
        );
        assert_eq!(infer(&ctx, &l).unwrap(), Type::builtin("Float"));
    }
    #[test]
    fn existential_lookup_reaches_nested_witness() {
        let name = Name::new("hidden", 42);
        let ty = Type::new(
            TypeNode::Existential {
                binders: vec![(name.clone(), Type::builtin("Int"))],
                body: Type::builtin("Bool"),
            },
            crate::ast::default_location(),
        );
        let ctx = TypingContext::new(vec![]).with_var(Name::new("outer", 1), ty);
        assert_eq!(
            typecheck_liquid(&ctx, &Liquid::variable(name), None).unwrap(),
            Type::builtin("Int")
        );
    }
    #[test]
    fn arbitrary_refinement_binder_can_be_called_but_not_executed() {
        let n = Name::new("relation", 70);
        let r = abstraction(
            Name::new("x", 1),
            Type::builtin("Int"),
            Type::builtin("Bool"),
        );
        let ctx = TypingContext::new(vec![]).with_binding(n.clone(), BinderData::Refinement(r));
        assert!(ctx.scope.type_of(&n).is_none());
        let l = app(
            n,
            vec![Liquid::literal(Literal::Int(crate::ast::DecimalInt(
                4.into(),
            )))],
        );
        assert_eq!(
            typecheck_liquid(&ctx, &l, None).unwrap(),
            Type::builtin("Bool")
        );
    }
    #[test]
    fn nullary_schema_instantiates_from_other_operand() {
        let a = var(Name::new("a", 1));
        let box_type = |ty: Type| {
            Type::new(
                TypeNode::Constructor {
                    name: Name::new("Box", 0),
                    args: vec![ty],
                    refinements: vec![],
                },
                crate::ast::default_location(),
            )
        };
        let mut ctx = LiquidContext::default();
        ctx.functions
            .insert(Name::new("nil", 0), vec![box_type(a.clone())]);
        ctx.functions.insert(
            Name::new("==", 0),
            vec![a.clone(), a, Type::builtin("Bool")],
        );
        ctx.variables
            .insert(Name::new("xs", 0), box_type(Type::builtin("Int")));
        let l = app(
            Name::new("==", 0),
            vec![
                Liquid::variable(Name::new("nil", 0)),
                Liquid::variable(Name::new("xs", 0)),
            ],
        );
        assert_eq!(infer(&ctx, &l).unwrap(), Type::builtin("Bool"));
    }
    #[test]
    fn wellformed_false_is_not_a_proof_of_false() {
        let mut f = FreshCounter::default();
        let t = Type::new(
            TypeNode::Refined {
                name: Name::new("v", 1),
                base: Type::builtin("Int"),
                refinement: Liquid::literal(Literal::Bool(false)),
            },
            crate::ast::default_location(),
        );
        let ctx = TypingContext::new(vec![]);
        assert!(
            crate::well_formed::wellformed(&ctx, &t, &crate::kind::Kind::Star, &mut f).unwrap()
        );
    }
}
