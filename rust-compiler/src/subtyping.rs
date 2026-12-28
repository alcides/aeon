//! Generate core subtyping obligations; this module does not discharge them.
//! In particular first-order declarations do not establish postconditions
//! while checking their own bodies.
use crate::{
    ast::{Liquid, Literal, Term, TermNode, Type, TypeNode, default_location},
    bindings::BinderData,
    core_liquid::substitute_vartype,
    core_typing::{Result, TypingContext, TypingError, abstraction, var},
    core_value_substitute::{substitution_in_type, substitution_liquid_in_type},
    inductives::ConstructorRegistry,
    liquid_typing::typecheck_liquid,
    location::Location,
    multiplicity::Multiplicity,
    name::{FreshCounter, Name},
    vcs::{Constraint, ConstraintNode, conjoin},
    well_formed::predicate_domains,
};

pub fn ensure_refined(t: &Type, fresh: &mut FreshCounter) -> Type {
    match &*t.node {
        TypeNode::Var { name } | TypeNode::Constructor { name, .. } => Type::new(
            TypeNode::Refined {
                name: Name::new(&format!("singleton_{}", name.pretty()), fresh.fresh()),
                base: t.clone(),
                refinement: Liquid::literal(Literal::Bool(true)),
            },
            default_location(),
        ),
        _ => t.clone(),
    }
}
pub fn as_predicate_type(t: &Type, fresh: &mut FreshCounter) -> Type {
    if matches!(*t.node, TypeNode::Abstraction { .. }) {
        t.clone()
    } else {
        abstraction(
            Name::new("_", fresh.fresh()),
            t.clone(),
            Type::builtin("Bool"),
        )
    }
}
pub fn is_first_order_function(mut t: &Type) -> Result<bool> {
    while let TypeNode::Polymorphism { body, .. } | TypeNode::RefinementPolymorphism { body, .. } =
        &*t.node
    {
        t = body;
    }
    while let TypeNode::Abstraction {
        var_type, result, ..
    } = &*t.node
    {
        match &*var_type.node {
            TypeNode::Abstraction { .. } => return Ok(false),
            TypeNode::Existential { .. } => return Err(TypingError::Assertion),
            _ => {}
        }
        t = result;
    }
    Ok(true)
}
fn named(name: Name, args: Vec<Type>) -> Type {
    Type::new(
        TypeNode::Constructor {
            name,
            args,
            refinements: vec![],
        },
        default_location(),
    )
}
pub fn lower_constraint_type(t: &Type, keep_refinements: bool) -> Result<Type> {
    lower(t, keep_refinements, 0)
}
fn lower(t: &Type, keep: bool, depth: usize) -> Result<Type> {
    if depth > 512 {
        return Err(TypingError::ResourceLimit);
    }
    let rec = |t: &Type| lower(t, keep, depth + 1);
    Ok(match &*t.node {
        TypeNode::Var { name } => named(name.clone(), vec![]),
        TypeNode::Top => Type::builtin("Unit"),
        TypeNode::Abstraction {
            var_name,
            var_type,
            result,
            ..
        } => abstraction(var_name.clone(), rec(var_type)?, rec(result)?),
        TypeNode::Polymorphism { body, .. } | TypeNode::RefinementPolymorphism { body, .. } => {
            rec(body)?
        }
        TypeNode::Refined {
            name,
            base,
            refinement,
        } => {
            let base = rec(base)?;
            if keep {
                if !base.is_base() {
                    return Err(TypingError::Assertion);
                }
                Type::new(
                    TypeNode::Refined {
                        name: name.clone(),
                        base,
                        refinement: refinement.clone(),
                    },
                    default_location(),
                )
            } else {
                base
            }
        }
        TypeNode::Constructor {
            name,
            args,
            refinements,
        } => Type::new(
            TypeNode::Constructor {
                name: name.clone(),
                args: args.iter().map(rec).collect::<Result<_>>()?,
                refinements: if keep { refinements.clone() } else { vec![] },
            },
            default_location(),
        ),
        TypeNode::Existential { .. } => return Err(TypingError::Assertion),
    })
}
pub fn has_concrete_base_result(mut t: &Type) -> bool {
    while let TypeNode::Polymorphism { body, .. } | TypeNode::RefinementPolymorphism { body, .. } =
        &*t.node
    {
        t = body;
    }
    while let TypeNode::Abstraction { result, .. } = &*t.node {
        t = result;
    }
    if let TypeNode::Refined { base, .. } = &*t.node {
        t = base;
    }
    matches!(*t.node, TypeNode::Constructor { .. })
}
pub fn reflection_signature(t: &Type) -> Result<Type> {
    reflection_inner(t, 0)
}
fn reflection_inner(mut t: &Type, depth: usize) -> Result<Type> {
    if depth > 512 {
        return Err(TypingError::ResourceLimit);
    }
    while let TypeNode::Polymorphism { body, .. } | TypeNode::RefinementPolymorphism { body, .. } =
        &*t.node
    {
        t = body;
    }
    if let TypeNode::Abstraction {
        var_name,
        var_type,
        result,
        ..
    } = &*t.node
    {
        Ok(abstraction(
            var_name.clone(),
            lower_constraint_type(var_type, true)?,
            reflection_inner(result, depth + 1)?,
        ))
    } else {
        lower_constraint_type(t, false)
    }
}
fn implication(
    name: Name,
    base: Type,
    pred: Liquid,
    seq: Constraint,
    loc: Option<Location>,
) -> Constraint {
    Constraint::new(ConstraintNode::Implication {
        name,
        base,
        pred,
        seq,
        loc,
    })
}
fn uninterpreted(name: Name, ty: Type, seq: Constraint, is_refinement: bool) -> Constraint {
    Constraint::new(ConstraintNode::Uninterpreted {
        name,
        ty,
        seq,
        is_refinement,
    })
}
/// `keep_refinements` and reflected implementation are explicit caller
/// inputs, not inferred trust from a declaration. The eventual checking
/// driver must supply them only at the reference's validated boundaries.
pub fn implication_constraint(
    name: Name,
    ty: &Type,
    seq: Constraint,
    loc: Option<Location>,
    reflected: Option<(&[Name], &Liquid)>,
    keep_refinements: bool,
    registry: &ConstructorRegistry,
) -> Result<Constraint> {
    if matches!(
        *ty.node,
        TypeNode::Top
            | TypeNode::Var { .. }
            | TypeNode::Constructor { .. }
            | TypeNode::Refined { .. }
    ) && seq.is_literal_true()
    {
        return Ok(seq);
    }
    // Use original ty for reflection-domain preservation, rather than the
    // erased declaration already passed to the solver.
    let declare = |lowered: Type, seq: Constraint| -> Result<Constraint> {
        if let Some((params, body)) = reflected {
            let signature = if keep_refinements {
                lowered
            } else {
                reflection_signature(ty)?
            };
            if !matches!(*signature.node, TypeNode::Abstraction { .. }) {
                return Err(TypingError::Assertion);
            }
            Ok(Constraint::new(ConstraintNode::Reflected {
                name: name.clone(),
                ty: signature,
                params: params.to_vec(),
                body: body.clone(),
                seq,
            }))
        } else {
            Ok(uninterpreted(name.clone(), lowered, seq, false))
        }
    };
    match &*ty.node {
        TypeNode::Top | TypeNode::Var { .. } | TypeNode::Constructor { .. } => {
            let base = lower_constraint_type(ty, false)?;
            if !matches!(*base.node, TypeNode::Constructor { .. }) {
                return Err(TypingError::Assertion);
            }
            Ok(implication(
                name,
                base,
                Liquid::literal(Literal::Bool(true)),
                seq,
                loc,
            ))
        }
        TypeNode::Refined {
            name: tn,
            base,
            refinement,
        } => {
            let pred = refinement.substitute(&Liquid::variable(name.clone()), tn)?;
            let base = lower_constraint_type(base, false)?;
            if !base.is_base() {
                return Err(TypingError::Assertion);
            }
            Ok(implication(name, base, pred, seq, loc))
        }
        TypeNode::Abstraction { .. } => {
            if !is_first_order_function(ty)? {
                return Ok(seq);
            }
            let lowered = lower_constraint_type(ty, keep_refinements)?;
            if !matches!(*lowered.node, TypeNode::Abstraction { .. }) {
                return Err(TypingError::Assertion);
            }
            declare(lowered, seq)
        }
        TypeNode::Polymorphism { .. } | TypeNode::RefinementPolymorphism { .. } => {
            let lowered = lower_constraint_type(ty, keep_refinements)?;
            if !matches!(*lowered.node, TypeNode::Abstraction { .. }) {
                return Ok(seq);
            }
            if reflected.is_some()
                || (is_first_order_function(&lowered)?
                    && (has_concrete_base_result(ty)
                        || registry.is_registered_measure(name.pretty())))
            {
                declare(lowered, seq)
            } else {
                Ok(seq)
            }
        }
        TypeNode::Existential { .. } => Err(TypingError::Assertion),
    }
}
pub struct Subtyping<'a> {
    pub fresh: &'a mut FreshCounter,
    pub registry: &'a ConstructorRegistry,
    work: usize,
}
impl<'a> Subtyping<'a> {
    pub fn new(fresh: &'a mut FreshCounter, registry: &'a ConstructorRegistry) -> Self {
        Self {
            fresh,
            registry,
            work: 100_000,
        }
    }
    fn tick(&mut self, depth: usize) -> Result<()> {
        if depth > 512 || self.work == 0 {
            return Err(TypingError::ResourceLimit);
        }
        self.work -= 1;
        Ok(())
    }
    pub fn sub(
        &mut self,
        ctx: &TypingContext,
        a: &Type,
        b: &Type,
        loc: Option<Location>,
    ) -> Result<Constraint> {
        self.sub_inner(ctx, a, b, &loc, 0)
    }
    pub fn base_subtype_constraint(
        &mut self,
        ctx: &TypingContext,
        a: &Type,
        b: &Type,
        loc: Option<Location>,
    ) -> Result<Option<Constraint>> {
        self.base_inner(ctx, a, b, &loc, 0)
    }
    fn base_inner(
        &mut self,
        ctx: &TypingContext,
        a: &Type,
        b: &Type,
        loc: &Option<Location>,
        depth: usize,
    ) -> Result<Option<Constraint>> {
        self.tick(depth)?;
        let (
            TypeNode::Constructor {
                name: an,
                args: aa,
                refinements: ap,
            },
            TypeNode::Constructor {
                name: bn,
                args: ba,
                refinements: bp,
            },
        ) = (&*a.node, &*b.node)
        else {
            return Ok(a.source_eq(b).then(|| Constraint::truth(true)));
        };
        if an != bn || aa.len() != ba.len() {
            return Ok(None);
        }
        let mut c = Constraint::truth(true);
        for (x, y) in aa.iter().zip(ba) {
            c = conjoin(c, self.sub_inner(ctx, x, y, loc, depth + 1)?);
        }
        if !bp.is_empty() {
            let sorts = ctx.datatype_predicate_sorts(a)?;
            if ap.len() != bp.len() || sorts.len() != ap.len() {
                return Ok(Some(Constraint::truth(false)));
            }
            for ((left, right), sort) in ap.iter().zip(bp).zip(sorts) {
                let bindings: Vec<_> = predicate_domains(&sort)
                    .into_iter()
                    .map(|domain| (Name::new("relation_arg", self.fresh.fresh()), domain))
                    .collect();
                let args: Vec<_> = bindings
                    .iter()
                    .map(|(n, _)| Liquid::variable(n.clone()))
                    .collect();
                let predicates = (|| -> Result<Option<(Liquid, Liquid)>> {
                    let lp = left.apply(&args, self.fresh)?;
                    let rp = right.apply(&args, self.fresh)?;
                    let mut ext = None;
                    for (n, t) in &bindings {
                        ext = Some(ext.as_ref().unwrap_or(ctx).with_var(n.clone(), t.clone()));
                    }
                    let local = ext.as_ref().unwrap_or(ctx);
                    let bool_type = Type::builtin("Bool");
                    if !typecheck_liquid(local, &lp, None)?.source_eq(&bool_type)
                        || !typecheck_liquid(local, &rp, None)?.source_eq(&bool_type)
                    {
                        return Ok(None);
                    }
                    Ok(Some((lp, rp)))
                })();
                let (lp, rp) = match predicates {
                    Ok(Some(p)) => p,
                    Ok(None)
                    | Err(
                        TypingError::Value(_) | TypingError::Liquid(_) | TypingError::Assertion,
                    ) => return Ok(Some(Constraint::truth(false))),
                    Err(e) => return Err(e),
                };
                let l = implication(
                    Name::new("relation", self.fresh.fresh()),
                    Type::builtin("Bool"),
                    lp.clone(),
                    Constraint::liquid(rp.clone(), loc.clone()),
                    loc.clone(),
                );
                let r = implication(
                    Name::new("relation", self.fresh.fresh()),
                    Type::builtin("Bool"),
                    rp,
                    Constraint::liquid(lp, loc.clone()),
                    loc.clone(),
                );
                let mut relation = conjoin(l, r);
                for (n, domain) in bindings.into_iter().rev() {
                    relation = implication_constraint(
                        n,
                        &domain,
                        relation,
                        loc.clone(),
                        None,
                        false,
                        self.registry,
                    )?;
                }
                c = conjoin(c, relation);
            }
        }
        Ok(Some(c))
    }
    fn sub_inner(
        &mut self,
        ctx: &TypingContext,
        a: &Type,
        b: &Type,
        loc: &Option<Location>,
        depth: usize,
    ) -> Result<Constraint> {
        self.tick(depth)?;
        if matches!(*b.node, TypeNode::Top) {
            return Ok(Constraint::truth(true));
        }
        if let TypeNode::Existential { binders, body } = &*a.node {
            let mut c = self.sub_inner(ctx, body, b, loc, depth + 1)?;
            for (n, t) in binders.iter().rev() {
                c = implication_constraint(
                    n.clone(),
                    t,
                    c,
                    loc.clone(),
                    None,
                    false,
                    self.registry,
                )?;
            }
            return Ok(c);
        }
        if let TypeNode::Existential { body, .. } = &*b.node {
            // Source opaque-supertype behavior, not a witness introduction.
            return self.sub_inner(ctx, a, body, loc, depth + 1);
        }
        let a = ensure_refined(a, self.fresh);
        let b = ensure_refined(b, self.fresh);
        match (&*a.node, &*b.node) {
            (
                TypeNode::Refined {
                    name: n1,
                    base: t1,
                    refinement: r1,
                },
                TypeNode::Refined {
                    name: n2,
                    base: t2,
                    refinement: r2,
                },
            ) => {
                if matches!(*t2.node, TypeNode::Top) {
                    return Ok(Constraint::truth(true));
                }
                let Some(args) = self.base_inner(ctx, t1, t2, loc, depth + 1)? else {
                    return Ok(Constraint::truth(false));
                };
                if matches!(
                    &*r2.node,
                    crate::ast::LiquidNode::Literal {
                        literal: Literal::Bool(true)
                    }
                ) {
                    return Ok(args);
                }
                let n = Name::new(
                    &format!("{}{}", n1.pretty(), n2.pretty()),
                    self.fresh.fresh(),
                );
                let v = Liquid::variable(n.clone());
                let r2 = r2.substitute(&v, n2)?;
                let r1 = r1.substitute(&v, n1)?;
                let base = lower_constraint_type(t1, false)?;
                if !matches!(*base.node, TypeNode::Constructor { .. }) {
                    return Err(TypingError::Assertion);
                }
                Ok(conjoin(
                    args,
                    implication(
                        n,
                        base,
                        r1,
                        Constraint::liquid(r2, loc.clone()),
                        loc.clone(),
                    ),
                ))
            }
            (
                TypeNode::Polymorphism {
                    name: a,
                    kind: ka,
                    body: ba,
                },
                TypeNode::Polymorphism {
                    name: b,
                    kind: kb,
                    body: bb,
                },
            ) => {
                if ka != kb {
                    return Ok(Constraint::truth(false));
                }
                let n = Name::new("sub_type", self.fresh.fresh());
                let rigid = var(n.clone());
                let ctx = ctx.with_binding(n, BinderData::TypeVariable(ka.clone()));
                let a = substitute_vartype(ba, &rigid, a)?;
                let b = substitute_vartype(bb, &rigid, b)?;
                self.sub_inner(&ctx, &a, &b, loc, depth + 1)
            }
            (
                TypeNode::RefinementPolymorphism {
                    name: a,
                    sort: sa,
                    body: ba,
                },
                TypeNode::RefinementPolymorphism {
                    name: b,
                    sort: sb,
                    body: bb,
                },
            ) => {
                let pa = as_predicate_type(sa, self.fresh);
                let pb = as_predicate_type(sb, self.fresh);
                let ab = self.sub_inner(ctx, &pa, &pb, loc, depth + 1)?;
                let bc = self.sub_inner(ctx, &pb, &pa, loc, depth + 1)?;
                let sorts = conjoin(ab, bc);
                if sorts.source_eq(&Constraint::truth(false)) {
                    return Ok(Constraint::truth(false));
                }
                let n = Name::new("sub_predicate", self.fresh.fresh());
                let v = Liquid::variable(n.clone());
                let a = substitution_liquid_in_type(ba, &v, a, self.fresh)?;
                let b = substitution_liquid_in_type(bb, &v, b, self.fresh)?;
                let local = ctx.with_var(n.clone(), pa.clone());
                let body = self.sub_inner(&local, &a, &b, loc, depth + 1)?;
                Ok(conjoin(sorts, uninterpreted(n, pa, body, true)))
            }
            (TypeNode::Polymorphism { .. } | TypeNode::RefinementPolymorphism { .. }, _) => {
                Ok(Constraint::truth(false))
            }
            (
                TypeNode::Abstraction {
                    var_name: a,
                    var_type: ta,
                    result: ra,
                    multiplicity: ma,
                },
                TypeNode::Abstraction {
                    var_name: b,
                    var_type: tb,
                    result: rb,
                    multiplicity: mb,
                },
            ) => {
                if (*ma == Multiplicity::Borrow) != (*mb == Multiplicity::Borrow) {
                    return Ok(Constraint::truth(false));
                }
                let n = Name::new(&format!("{}{}", a.pretty(), b.pretty()), self.fresh.fresh());
                let c0 = self.sub_inner(ctx, tb, ta, loc, depth + 1)?;
                let v = Term::new(TermNode::Var { name: n.clone() }, default_location());
                let ra = substitution_in_type(ra, &v, a, self.fresh, self.registry)?;
                let rb = substitution_in_type(rb, &v, b, self.fresh, self.registry)?;
                let c1 = self.sub_inner(
                    &ctx.with_var(n.clone(), tb.clone()),
                    &ra,
                    &rb,
                    loc,
                    depth + 1,
                )?;
                Ok(conjoin(
                    c0,
                    implication_constraint(n, tb, c1, loc.clone(), None, false, self.registry)?,
                ))
            }
            (TypeNode::Constructor { .. }, TypeNode::Constructor { .. }) => Ok(self
                .base_inner(ctx, &a, &b, loc, depth + 1)?
                .unwrap_or_else(|| Constraint::truth(false))),
            _ => Ok(Constraint::truth(false)),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        ast::{LiquidNode, Predicate},
        core_typing::{app, prim_op},
    };
    fn refined(n: &Name, base: Type, pred: Liquid) -> Type {
        Type::new(
            TypeNode::Refined {
                name: n.clone(),
                base,
                refinement: pred,
            },
            default_location(),
        )
    }
    #[test]
    fn reflection_keeps_domain_but_not_own_postcondition() {
        let x = Name::new("x", 8);
        let z = Name::new("z", 9);
        let int = Type::builtin("Int");
        let domain = refined(
            &x,
            int.clone(),
            app(
                Name::new(">", 0),
                vec![
                    Liquid::variable(x.clone()),
                    Liquid::literal(Literal::Int(crate::ast::DecimalInt(0.into()))),
                ],
            ),
        );
        let result = refined(&z, int.clone(), Liquid::literal(Literal::Bool(false)));
        let f = abstraction(x.clone(), domain, result);
        let reg = ConstructorRegistry::default();
        let body = Liquid::variable(x.clone());
        let c = implication_constraint(
            Name::new("f", 3),
            &f,
            Constraint::truth(false),
            None,
            Some((&[x], &body)),
            false,
            &reg,
        )
        .unwrap();
        let ConstraintNode::Reflected { ty, .. } = &*c.0 else {
            panic!("expected reflection declaration")
        };
        let TypeNode::Abstraction {
            var_type, result, ..
        } = &*ty.node
        else {
            panic!("expected function")
        };
        assert!(matches!(*var_type.node, TypeNode::Refined { .. }));
        assert_eq!(*result, int);
    }
    #[test]
    fn polymorphism_is_not_implicit_subtyping() {
        let a = Name::new("a", 30);
        let int = Type::builtin("Int");
        let t = Type::new(
            TypeNode::Polymorphism {
                name: a.clone(),
                kind: crate::kind::Kind::Base,
                body: abstraction(Name::new("x", 31), var(a.clone()), var(a)),
            },
            default_location(),
        );
        let reg = ConstructorRegistry::default();
        let ctx = TypingContext::new(vec![]);
        let mut fresh = FreshCounter::default();
        let c = Subtyping::new(&mut fresh, &reg)
            .sub(
                &ctx,
                &t,
                &abstraction(Name::new("x", 31), int.clone(), int),
                None,
            )
            .unwrap();
        assert_eq!(c, Constraint::truth(false));
    }
    #[test]
    fn borrowing_mismatch_cannot_be_subtyped() {
        let i = Type::builtin("Int");
        let a = abstraction(Name::new("x", 1), i.clone(), i.clone());
        let b = Type::new(
            TypeNode::Abstraction {
                var_name: Name::new("y", 2),
                var_type: i.clone(),
                result: i,
                multiplicity: Multiplicity::Borrow,
            },
            default_location(),
        );
        let reg = ConstructorRegistry::default();
        let ctx = TypingContext::new(vec![]);
        let mut fresh = FreshCounter::default();
        assert_eq!(
            Subtyping::new(&mut fresh, &reg)
                .sub(&ctx, &a, &b, None)
                .unwrap(),
            Constraint::truth(false)
        );
        assert_eq!(
            Subtyping::new(&mut fresh, &reg)
                .sub(&ctx, &b, &a, None)
                .unwrap(),
            Constraint::truth(false)
        );
    }
    #[test]
    fn reconstructing_datatype_relation_is_rejected_and_invariance_keeps_both_directions() {
        use crate::bindings::SharedName;
        let mut fresh = FreshCounter::default();
        let i = Type::builtin("Int");
        let a = Name::new("a", 20);
        let p = Name::new("p", 22);
        let x = Name::new("x", 23);
        let box_name = Name::new("Box", 10);
        let ctx = TypingContext::new(vec![]).with_binding(
            box_name.clone(),
            BinderData::TypeConstructor {
                args: vec![SharedName::new(a.clone())],
                rforalls: vec![(
                    SharedName::new(p),
                    abstraction(x.clone(), var(a), Type::builtin("Bool")),
                )],
                linear: false,
                arg_kinds: vec![crate::kind::Kind::Base],
                is_typeclass: false,
            },
        );
        let ctx = ctx.with_var(
            Name::new(">", 0),
            prim_op(Name::new(">", 0), &mut fresh).unwrap(),
        );
        let box_ty = |preds| {
            Type::new(
                TypeNode::Constructor {
                    name: box_name.clone(),
                    args: vec![i.clone()],
                    refinements: preds,
                },
                default_location(),
            )
        };
        let plain = box_ty(vec![]);
        let pred = |value| Predicate {
            parameters: vec![x.clone()],
            body: app(
                Name::new(">", 0),
                vec![
                    Liquid::variable(x.clone()),
                    Liquid::literal(Literal::Int(crate::ast::DecimalInt(value))),
                ],
            ),
            implicit: false,
        };
        let lhs = box_ty(vec![pred(0.into())]);
        let rhs = box_ty(vec![pred(1.into())]);
        let registry = ConstructorRegistry::default();
        assert_eq!(
            Subtyping::new(&mut fresh, &registry)
                .sub(&ctx, &plain, &rhs, None)
                .unwrap(),
            Constraint::truth(false)
        );
        assert_eq!(
            Subtyping::new(&mut fresh, &registry)
                .sub(&ctx, &lhs, &plain, None)
                .unwrap(),
            Constraint::truth(true)
        );
        let both = Subtyping::new(&mut fresh, &registry)
            .sub(&ctx, &lhs, &rhs, None)
            .unwrap();
        let ConstraintNode::Implication { seq, .. } = &*both.0 else {
            panic!("relation domain binding")
        };
        let ConstraintNode::Conjunction { left, right, .. } = &*seq.0 else {
            panic!("both directions required")
        };
        for dir in [left, right] {
            let ConstraintNode::Implication { pred, seq, .. } = &*dir.0 else {
                panic!("expected relation implication")
            };
            assert!(matches!(*pred.node, LiquidNode::App { .. }));
            assert!(matches!(*seq.0, ConstraintNode::Liquid { .. }));
        }
    }
}
