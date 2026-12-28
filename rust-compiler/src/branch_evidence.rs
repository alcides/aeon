//! Shared evidence for generated constructor handlers. Termination and the
//! future motive-directed checking rule must agree on these exact facts.
use crate::{
    ast::{Liquid, Predicate, Term, TermNode, Type, TypeNode, default_location},
    core_liquid,
    core_typing::{Result, TypingContext, TypingError, app, liquid_and},
    core_value_substitute::substitution_in_type,
    inductives::ConstructorRegistry,
    name::{FreshCounter, Name},
    subtyping::{Subtyping, ensure_refined, implication_constraint},
    vcs::{Constraint, conjoin},
    well_formed::predicate_domains,
};
pub struct MatchBranchEvidence {
    pub body: Term,
    pub body_type: Type,
    pub fields: Vec<(Name, Type)>,
    pub fact: Liquid,
}
pub fn unconstrained_predicate(sort: &Type) -> Result<Term> {
    let mut params = vec![];
    let mut cur = sort;
    while let TypeNode::Abstraction {
        var_name, result, ..
    } = &*cur.node
    {
        params.push(var_name.clone());
        cur = result;
    }
    if params.is_empty() {
        return Err(TypingError::Assertion);
    }
    let mut body = Term::new(
        TermNode::Literal {
            literal: crate::ast::CoreValue::Bool(true),
            ty: Type::builtin("Bool"),
        },
        default_location(),
    );
    for name in params.into_iter().rev() {
        body = Term::new(
            TermNode::Abstraction {
                var_name: name,
                body,
            },
            default_location(),
        );
    }
    Ok(body)
}
pub fn stored_match_predicate(
    actual: &Type,
    index: usize,
    sort: &Type,
    fresh: &mut FreshCounter,
    registry: &ConstructorRegistry,
) -> Result<Predicate> {
    let mut actual = actual;
    while let TypeNode::Refined { base: body, .. } | TypeNode::Existential { body, .. } =
        &*actual.node
    {
        actual = body;
    }
    if let TypeNode::Constructor { refinements, .. } = &*actual.node
        && let Some(p) = refinements.get(index)
    {
        let parameters: Vec<_> = predicate_domains(sort)
            .iter()
            .map(|_| Name::new("relation_arg", fresh.fresh()))
            .collect();
        let body = p.apply(
            &parameters
                .iter()
                .cloned()
                .map(Liquid::variable)
                .collect::<Vec<_>>(),
            fresh,
        )?;
        Ok(Predicate {
            parameters,
            body,
            implicit: false,
        })
    } else {
        Ok(core_liquid::predicate_from_term(
            &unconstrained_predicate(sort)?,
            registry,
        )?)
    }
}
#[derive(Clone, Copy)]
pub struct MatchTarget<'a> {
    pub tyname: &'a str,
    pub case_name: &'a Name,
    pub scrut: &'a Name,
}
pub fn match_branch_evidence(
    ctx: &TypingContext,
    handler: &Term,
    case: &Type,
    target: MatchTarget<'_>,
    fresh: &mut FreshCounter,
    registry: &ConstructorRegistry,
) -> Result<Option<MatchBranchEvidence>> {
    let MatchTarget {
        tyname,
        case_name,
        scrut,
    } = target;
    let Some(suffix) = case_name.pretty().strip_prefix("case_") else {
        return Ok(None);
    };
    let Some((ctor_name, ctor_type)) = ctx
        .vars()
        .into_iter()
        .find(|(n, _)| n.pretty() == format!("{tyname}_{suffix}"))
    else {
        return Ok(None);
    };
    let mut cur = &ctor_type;
    while let TypeNode::Polymorphism { body, .. } | TypeNode::RefinementPolymorphism { body, .. } =
        &*cur.node
    {
        cur = body;
    }
    let mut ctor_args = vec![];
    while let TypeNode::Abstraction {
        var_name, result, ..
    } = &*cur.node
    {
        ctor_args.push(var_name.clone());
        cur = result;
    }
    let result = ensure_refined(cur, fresh);
    let TypeNode::Refined {
        name, refinement, ..
    } = &*result.node
    else {
        return Ok(None);
    };
    let mut fields = vec![];
    let mut mapping: Vec<(Name, Liquid)> = vec![];
    let mut body = handler;
    let mut expected = case.clone();
    while let (
        TypeNode::Abstraction {
            var_name,
            var_type,
            result,
            ..
        },
        TermNode::Abstraction {
            var_name: field,
            body: inner,
        },
    ) = (&*expected.node, &*body.node)
    {
        fields.push((field.clone(), var_type.clone()));
        if let Some(n) = ctor_args.get(fields.len() - 1) {
            let v = Liquid::variable(field.clone());
            if let Some((_, old)) = mapping.iter_mut().find(|(k, _)| k == n) {
                *old = v;
            } else {
                mapping.push((n.clone(), v));
            }
        }
        expected = substitution_in_type(
            result,
            &Term::new(
                TermNode::Var {
                    name: field.clone(),
                },
                default_location(),
            ),
            var_name,
            fresh,
            registry,
        )?;
        body = inner;
    }
    if matches!(*expected.node, TypeNode::Abstraction { .. }) {
        return Ok(None);
    }
    let mut fact = refinement.substitute(&Liquid::variable(scrut.clone()), name)?;
    for (n, v) in mapping {
        fact = fact.substitute(&v, &n)?;
    }
    let constructor = if fields.is_empty() {
        Liquid::variable(ctor_name)
    } else {
        app(
            ctor_name,
            fields
                .iter()
                .map(|(n, _)| Liquid::variable(n.clone()))
                .collect(),
        )
    };
    let fact = app(
        Name::new("&&", 0),
        vec![
            fact,
            app(
                Name::new("==", 0),
                vec![Liquid::variable(scrut.clone()), constructor],
            ),
        ],
    );
    Ok(Some(MatchBranchEvidence {
        body: body.clone(),
        body_type: expected,
        fields,
        fact,
    }))
}
/// Check that strengthened field types follow from the safe constructor
/// representation rather than assuming an arbitrary inferred relation.
pub fn match_refinement_obligation(
    ctx: &TypingContext,
    handler: &Term,
    safe_case: &Type,
    case: &Type,
    target: MatchTarget<'_>,
    fresh: &mut FreshCounter,
    registry: &ConstructorRegistry,
) -> Result<Constraint> {
    let safe = match_branch_evidence(ctx, handler, safe_case, target, fresh, registry)?;
    let wanted = match_branch_evidence(ctx, handler, case, target, fresh, registry)?;
    let (Some(safe), Some(wanted)) = (safe, wanted) else {
        return Ok(Constraint::truth(false));
    };
    if safe.fields.len() != wanted.fields.len() {
        return Ok(Constraint::truth(false));
    }
    let mut field_ctx = None;
    for (n, t) in &safe.fields {
        field_ctx = Some(
            field_ctx
                .as_ref()
                .unwrap_or(ctx)
                .with_var(n.clone(), t.clone()),
        );
    }
    let mut c = Constraint::truth(true);
    for ((n, actual), (_, expected)) in safe.fields.iter().zip(&wanted.fields) {
        let actual = if matches!(*actual.node, TypeNode::Abstraction { .. }) {
            actual.clone()
        } else {
            let (binder, base, p) = actual.extract_parts(fresh)?;
            let equality = app(
                Name::new("==", 0),
                vec![
                    Liquid::variable(binder.clone()),
                    Liquid::variable(n.clone()),
                ],
            );
            Type::new(
                TypeNode::Refined {
                    name: binder,
                    base,
                    refinement: liquid_and(p, equality),
                },
                default_location(),
            )
        };
        c = conjoin(
            c,
            Subtyping::new(fresh, registry).sub(
                field_ctx.as_ref().unwrap_or(ctx),
                &actual,
                expected,
                None,
            )?,
        );
    }
    let witness = Name::new("match_fact", fresh.fresh());
    let ty = Type::new(
        TypeNode::Refined {
            name: witness.clone(),
            base: Type::builtin("Bool"),
            refinement: safe.fact,
        },
        default_location(),
    );
    c = implication_constraint(witness, &ty, c, None, None, false, registry)?;
    for (n, t) in safe.fields.into_iter().rev() {
        c = implication_constraint(n, &t, c, None, None, false, registry)?;
    }
    Ok(c)
}
