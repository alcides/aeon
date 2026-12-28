//! Structural kinding and refinement sort well-formedness. No SMT calls or
//! acceptance of the truth of a refinement are implied.
use crate::{
    ast::{Liquid, LiquidNode, Literal, Type, TypeNode},
    bindings::BinderData,
    core_typing::{Result, TypingContext, TypingError},
    kind::Kind,
    liquid_typing::typecheck_liquid,
    name::{FreshCounter, Name},
};
pub fn predicate_domains(t: &Type) -> Vec<Type> {
    let mut res = vec![];
    let mut cur = t;
    while let TypeNode::Abstraction {
        var_type, result, ..
    } = &*cur.node
    {
        res.push(var_type.clone());
        cur = result;
    }
    if res.is_empty() {
        res.push(t.clone());
    }
    res
}
pub fn wellformed(
    ctx: &TypingContext,
    t: &Type,
    k: &Kind,
    fresh: &mut FreshCounter,
) -> Result<bool> {
    wf(ctx, t, k, fresh, 0)
}
fn wf(
    ctx: &TypingContext,
    t: &Type,
    k: &Kind,
    fresh: &mut FreshCounter,
    depth: usize,
) -> Result<bool> {
    if depth > 512 {
        return Err(TypingError::ResourceLimit);
    }
    let r = (|| {
        if inner(ctx, t, k, fresh, depth + 1)? {
            return Ok(true);
        }
        if *k == Kind::Star {
            inner(ctx, t, &Kind::Base, fresh, depth + 1)
        } else {
            Ok(false)
        }
    })();
    match r {
        Err(TypingError::Liquid(_) | TypingError::Value(_)) => Ok(false),
        _ => r,
    }
}
fn inner(
    ctx: &TypingContext,
    t: &Type,
    k: &Kind,
    fresh: &mut FreshCounter,
    depth: usize,
) -> Result<bool> {
    if depth > 512 {
        return Err(TypingError::ResourceLimit);
    }
    let bool_ty = Type::builtin("Bool");
    match &*t.node {
        TypeNode::Top => Ok(Kind::Base.compatible_with(k)),
        TypeNode::Var { name } => Ok(ctx
            .typevars()
            .iter()
            .any(|(n, kind)| n == name && kind.compatible_with(k))),
        TypeNode::Refined {
            name,
            base,
            refinement,
        } => match &*base.node {
            TypeNode::Constructor { .. } => {
                if matches!(
                    *refinement.node,
                    LiquidNode::Literal {
                        literal: Literal::Bool(_)
                    }
                ) {
                    return inner(ctx, base, k, fresh, depth + 1);
                }
                let inferred = typecheck_liquid(ctx, refinement, Some((name, base)))?;
                Ok(inner(ctx, base, k, fresh, depth + 1)? && inferred.source_eq(&bool_ty))
            }
            TypeNode::Var { name: tvname } => {
                if matches!(
                    *refinement.node,
                    LiquidNode::Literal {
                        literal: Literal::Bool(true)
                    }
                ) {
                    Ok(matches!(k, Kind::Base | Kind::Star)
                        && ctx.typevars().contains(&(tvname.clone(), k.clone())))
                } else {
                    Ok(*k == Kind::Base
                        && ctx.typevars().contains(&(tvname.clone(), Kind::Base))
                        && typecheck_liquid(ctx, refinement, Some((name, base)))?
                            .source_eq(&bool_ty))
                }
            }
            _ => Ok(false),
        },
        TypeNode::Abstraction {
            var_name,
            var_type,
            result,
            ..
        } => Ok(*k == Kind::Star
            && wf(ctx, var_type, &Kind::Star, fresh, depth + 1)?
            && wf(
                &ctx.with_var(var_name.clone(), var_type.clone()),
                result,
                &Kind::Star,
                fresh,
                depth + 1,
            )?),
        TypeNode::Polymorphism { name, kind, body } => Ok(*k == Kind::Star
            && wf(
                &ctx.with_binding(name.clone(), BinderData::TypeVariable(kind.clone())),
                body,
                &Kind::Star,
                fresh,
                depth + 1,
            )?),
        TypeNode::RefinementPolymorphism { name, sort, body } => Ok(*k == Kind::Star
            && wf(ctx, sort, &Kind::Star, fresh, depth + 1)?
            && wf(
                &ctx.with_binding(name.clone(), BinderData::Refinement(sort.clone())),
                body,
                &Kind::Star,
                fresh,
                depth + 1,
            )?),
        TypeNode::Constructor {
            args, refinements, ..
        } => {
            if !refinements.is_empty() {
                let sorts = ctx.datatype_predicate_sorts(t)?;
                if sorts.len() != refinements.len() {
                    return Ok(false);
                }
                for (pred, sort) in refinements.iter().zip(sorts) {
                    let mut ext = None;
                    let mut args = vec![];
                    for domain in predicate_domains(&sort) {
                        let name = Name::new("relation_arg", fresh.fresh());
                        ext = Some(ext.as_ref().unwrap_or(ctx).with_var(name.clone(), domain));
                        args.push(Liquid::variable(name));
                    }
                    match pred
                        .apply(&args, fresh)
                        .map_err(TypingError::from)
                        .and_then(|l| typecheck_liquid(ext.as_ref().unwrap_or(ctx), &l, None))
                    {
                        Ok(t) if t.source_eq(&bool_ty) => {}
                        Ok(_)
                        | Err(
                            TypingError::Assertion | TypingError::Value(_) | TypingError::Liquid(_),
                        ) => return Ok(false),
                        Err(e) => return Err(e),
                    }
                }
            }
            if !ctx.kind_of(t)?.compatible_with(k) {
                return Ok(false);
            }
            for arg in args {
                if !wf(ctx, arg, &ctx.kind_of(arg)?, fresh, depth + 1)? {
                    return Ok(false);
                }
            }
            Ok(true)
        }
        TypeNode::Existential { binders, body } => {
            let mut ext = None;
            for (name, ty) in binders {
                let local = ext.as_ref().unwrap_or(ctx);
                if !wf(local, ty, &Kind::Star, fresh, depth + 1)? {
                    return Ok(false);
                }
                ext = Some(local.with_var(name.clone(), ty.clone()));
            }
            wf(ext.as_ref().unwrap_or(ctx), body, k, fresh, depth + 1)
        }
    }
}
