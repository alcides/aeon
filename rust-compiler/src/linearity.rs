//! The native, separate ownership/QTT check over linked core terms. A clean
//! result here is not a type/refinement proof; callers must also discharge
//! core constraints, and must treat analysis failures as errors.
use crate::{
    ast::{Term, TermNode, Type, TypeNode},
    core_typing::TypingContext,
    location::Location,
    multiplicity::Multiplicity as M,
    name::Name,
    ownership::can_retain,
    ownership_facts::{
        Analysis, AnalysisError, Budget, Walker, application_spine, linear_head, peel,
        strip_annotations,
    },
    qtt_usage::{Moves, Tally, Violation, binder_violation},
};
use serde::Serialize;
type Result<T> = std::result::Result<T, AnalysisError>;

#[derive(Clone, Debug, Eq, PartialEq, Serialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum DiagnosticKind {
    Borrowing {
        reason: String,
    },
    ClosureOwnership {
        reason: String,
    },
    Unused {
        declared: M,
    },
    Duplicated {
        declared: M,
        actual_uses: usize,
        cause: String,
        use_locations: Vec<Location>,
    },
    Erased {
        use_locations: Vec<Location>,
    },
    LinearType {
        type_name: Name,
        declared: M,
    },
    Branch {
        then_uses: usize,
        else_uses: usize,
    },
}
#[derive(Clone, Debug, Eq, PartialEq, Serialize)]
pub struct Diagnostic {
    pub name: Name,
    pub term_loc: Location,
    pub position: Location,
    pub detail: DiagnosticKind,
}
impl Diagnostic {
    fn new(name: &Name, term: &Term, detail: DiagnosticKind) -> Self {
        let position = match &detail {
            DiagnosticKind::Duplicated { use_locations, .. }
            | DiagnosticKind::Erased { use_locations } => {
                use_locations.first().unwrap_or(&term.loc).clone()
            }
            _ => term.loc.clone(),
        };
        Self {
            name: name.clone(),
            term_loc: term.loc.clone(),
            position,
            detail,
        }
    }
}
fn borrowing(errors: &mut Vec<Diagnostic>, name: &Name, term: &Term, reason: &str) {
    errors.push(Diagnostic::new(
        name,
        term,
        DiagnosticKind::Borrowing {
            reason: reason.into(),
        },
    ));
}
fn ownership(errors: &mut Vec<Diagnostic>, name: &Name, term: &Term, reason: &str) {
    errors.push(Diagnostic::new(
        name,
        term,
        DiagnosticKind::ClosureOwnership {
            reason: reason.into(),
        },
    ));
}
fn find_uses(
    term: &Term,
    name: &Name,
    out: &mut Vec<Location>,
    budget: &Budget,
    depth: usize,
) -> Result<()> {
    budget.tick(depth)?;
    use TermNode::*;
    match &*term.node {
        Var { name: n } if n == name => out.push(term.loc.clone()),
        Annotation { expr, .. } => find_uses(expr, name, out, budget, depth + 1)?,
        Application { fun, arg } => {
            find_uses(fun, name, out, budget, depth + 1)?;
            find_uses(arg, name, out, budget, depth + 1)?;
        }
        Abstraction { var_name, body } if var_name != name => {
            find_uses(body, name, out, budget, depth + 1)?
        }
        Let {
            var_name,
            var_value,
            body,
            ..
        } => {
            find_uses(var_value, name, out, budget, depth + 1)?;
            if var_name != name {
                find_uses(body, name, out, budget, depth + 1)?;
            }
        }
        Rec {
            var_name,
            var_value,
            body,
            ..
        } if var_name != name => {
            find_uses(var_value, name, out, budget, depth + 1)?;
            find_uses(body, name, out, budget, depth + 1)?;
        }
        If {
            cond,
            then,
            otherwise,
        } => {
            find_uses(cond, name, out, budget, depth + 1)?;
            find_uses(then, name, out, budget, depth + 1)?;
            find_uses(otherwise, name, out, budget, depth + 1)?;
        }
        TypeApplication { body, .. }
        | RefinementApplication { body, .. }
        | TypeAbstraction { body, .. }
        | RefinementAbstraction { body, .. } => find_uses(body, name, out, budget, depth + 1)?,
        _ => {}
    }
    Ok(())
}
fn check_binder(
    name: &Name,
    mult: M,
    tally: &Tally,
    term: &Term,
    walker: &Walker,
    errors: &mut Vec<Diagnostic>,
) -> Result<()> {
    let Some(violation) = binder_violation(mult, tally.usage(name), tally.count(name)) else {
        return Ok(());
    };
    let locations = || -> Result<Vec<Location>> {
        let mut out = vec![];
        if let TermNode::Let { body, .. }
        | TermNode::Abstraction { body, .. }
        | TermNode::Rec { body, .. } = &*term.node
        {
            find_uses(body, name, &mut out, walker.budget, 0)?;
        }
        Ok(out)
    };
    let detail = match violation {
        Violation::BorrowAfterMove => DiagnosticKind::Borrowing {
            reason: "the owner has already been consumed".into(),
        },
        Violation::BorrowCapture => DiagnosticKind::Borrowing {
            reason: "a closure capture must be read-only or consumed exactly once".into(),
        },
        Violation::BorrowTransfer => DiagnosticKind::Borrowing {
            reason: "a borrowed parameter cannot be consumed or transferred as an owned value"
                .into(),
        },
        Violation::Erased { use_locations } => DiagnosticKind::Erased {
            use_locations: if use_locations { locations()? } else { vec![] },
        },
        Violation::Unused => DiagnosticKind::Unused { declared: mult },
        Violation::Branch {
            then_uses,
            else_uses,
        } => DiagnosticKind::Branch {
            then_uses,
            else_uses,
        },
        Violation::Duplicated {
            actual_uses,
            scaled,
        } => DiagnosticKind::Duplicated {
            declared: mult,
            actual_uses,
            cause: if scaled {
                "scaled-to-omega"
            } else {
                "syntactic"
            }
            .into(),
            use_locations: locations()?,
        },
    };
    errors.push(Diagnostic::new(name, term, detail));
    Ok(())
}
fn check_linear_type(
    name: &Name,
    ty: Option<&Type>,
    mult: M,
    term: &Term,
    walker: &Walker,
    errors: &mut Vec<Diagnostic>,
) {
    if matches!(mult, M::One | M::Borrow) {
        return;
    }
    if let Some(head) = linear_head(ty, &walker.facts.linear_types) {
        errors.push(Diagnostic::new(
            name,
            term,
            DiagnosticKind::LinearType {
                type_name: head.clone(),
                declared: mult,
            },
        ));
    }
}
fn has_curried_parameters(mut body: &Term, mut expected: Option<&Type>) -> bool {
    while let Some(TypeNode::Abstraction { result, .. }) = peel(expected).map(|t| &*t.node) {
        body = strip_prefix(body);
        let TermNode::Abstraction { body: inner, .. } = &*body.node else {
            return false;
        };
        body = inner;
        expected = Some(result);
    }
    true
}
fn strip_prefix(mut body: &Term) -> &Term {
    loop {
        body = match &*body.node {
            TermNode::Annotation { expr, .. } => expr,
            TermNode::TypeAbstraction { body, .. }
            | TermNode::RefinementAbstraction { body, .. } => body,
            _ => return body,
        }
    }
}
fn may_be_resource(ty: Option<&Type>, walker: &Walker) -> bool {
    let Some(mut t) = peel(ty) else { return false };
    while let TypeNode::Refined { base, .. } = &*t.node {
        t = base;
    }
    match &*t.node {
        TypeNode::Var { .. } | TypeNode::Top => true,
        TypeNode::Constructor { name, .. } => !walker.facts.unrestricted_types.contains(name),
        _ => false,
    }
}
fn check_owned_binding(
    name: &Name,
    value: &Term,
    mult: M,
    node: &Term,
    walker: &Walker,
    errors: &mut Vec<Diagnostic>,
) -> Result<()> {
    let fact = walker
        .facts
        .fact(value)
        .ok_or(AnalysisError::MissingOccurrence)?;
    if fact.value.owned
        && can_retain(fact.ty.as_ref())
        && !matches!(mult, M::Zero | M::One | M::Polymorphic)
        && linear_head(fact.ty.as_ref(), &walker.facts.linear_types).is_none()
    {
        ownership(
            errors,
            name,
            node,
            "a value retaining ownership requires a 1 binding",
        );
    }
    Ok(())
}
fn check_loan_scope(
    name: &Name,
    value: &Term,
    body: &Term,
    mult: M,
    node: &Term,
    walker: &Walker,
    errors: &mut Vec<Diagnostic>,
) -> Result<()> {
    if mult == M::Zero {
        return Ok(());
    }
    let loans = &walker
        .facts
        .fact(value)
        .ok_or(AnalysisError::MissingOccurrence)?
        .value
        .borrows;
    let result_loans = &walker
        .facts
        .fact(body)
        .ok_or(AnalysisError::MissingOccurrence)?
        .value
        .borrows;
    if result_loans.contains(&walker.facts.origin(name)) || !result_loans.is_disjoint(loans) {
        borrowing(
            errors,
            name,
            node,
            "a borrowed value cannot escape its lexical scope",
        );
    }
    if loans.is_empty() {
        return Ok(());
    }
    let tally = walker.tally(body, 0)?;
    // Python constructs branch and loan-root sets in hash order. Use stable
    // source name order here for otherwise unordered simultaneous violations.
    let mut uses: Vec<_> = tally.uses.into_iter().collect();
    uses.sort_by(|(a, _), (b, _)| a.pretty().cmp(b.pretty()).then_with(|| a.compare_id(b)));
    for (used, use_) in uses {
        let moves = use_.moves.minimum();
        if loans.contains(&walker.facts.origin(&used))
            && !matches!(moves, Moves::ZERO | Moves::Bottom)
        {
            borrowing(
                errors,
                &used,
                node,
                "cannot move or mutate an owner while a borrowed closure is in scope",
            );
        }
    }
    Ok(())
}
fn visit(
    node: &Term,
    walker: &Walker,
    expected: Option<&Type>,
    errors: &mut Vec<Diagnostic>,
    depth: usize,
) -> Result<()> {
    walker.budget.tick(depth)?;
    use TermNode::*;
    match &*node.node {
        Literal { .. } | Var { .. } | Hole { .. } | ImplicitRefinementHole { .. } => {}
        Annotation { expr, ty } => visit(expr, walker, Some(ty), errors, depth + 1)?,
        Application { .. } => {
            let (head, apps) = application_spine(node);
            visit(head, walker, None, errors, depth + 1)?;
            for (fun, arg) in apps {
                let fty = walker.term_type(fun, depth + 1)?;
                if let Some(TypeNode::Abstraction {
                    var_name,
                    var_type,
                    multiplicity,
                    ..
                }) = peel(fty.as_ref()).map(|t| &*t.node)
                {
                    let actual = &walker
                        .facts
                        .fact(arg)
                        .ok_or(AnalysisError::MissingOccurrence)?
                        .value;
                    if *multiplicity == M::Borrow
                        && actual.owned
                        && !matches!(&*strip_annotations(arg).node, Var { .. })
                        && matches!(
                            peel(walker.term_type(node, depth + 1)?.as_ref()).map(|t| &*t.node),
                            Some(TypeNode::Abstraction { .. })
                        )
                    {
                        borrowing(
                            errors,
                            var_name,
                            arg,
                            "bind the owner before retaining a partial borrowed call",
                        );
                    }
                    if !actual.borrows.is_empty() && !matches!(multiplicity, M::Zero | M::Borrow) {
                        borrowing(
                            errors,
                            var_name,
                            arg,
                            "a borrowed closure requires a borrow callback parameter",
                        );
                    }
                    if *multiplicity == M::Borrow
                        && matches!(
                            peel(Some(var_type)).map(|t| &*t.node),
                            Some(TypeNode::Abstraction { .. })
                        )
                        && !walker.facts.shape().fits(actual, Some(var_type), M::Omega)
                    {
                        borrowing(
                            errors,
                            var_name,
                            arg,
                            "an owning closure or a factory returning one requires a 1 callback parameter",
                        );
                    }
                    if *multiplicity != M::Borrow
                        && !walker
                            .facts
                            .shape()
                            .fits(actual, Some(var_type), *multiplicity)
                    {
                        ownership(
                            errors,
                            var_name,
                            arg,
                            "this argument retains ownership, or returns owning closures; use a 1 parameter",
                        );
                    }
                    if !matches!(&*arg.node, Var { .. }) {
                        check_linear_type(
                            var_name,
                            walker.term_type(arg, depth + 1)?.as_ref(),
                            *multiplicity,
                            node,
                            walker,
                            errors,
                        );
                    }
                    visit(arg, walker, Some(var_type), errors, depth + 1)?;
                } else {
                    visit(arg, walker, None, errors, depth + 1)?;
                }
            }
        }
        Abstraction { var_name, body } => {
            let (inner_ty, body_ty, mult) = match peel(expected).map(|t| &*t.node) {
                Some(TypeNode::Abstraction {
                    var_type,
                    result,
                    multiplicity,
                    ..
                }) => (Some(var_type), Some(result), *multiplicity),
                _ => (None, None, M::Omega),
            };
            let inner = walker.with_var(var_name, inner_ty);
            if !walker
                .facts
                .fact(body)
                .ok_or(AnalysisError::MissingOccurrence)?
                .value
                .borrows
                .is_empty()
                && !(matches!(&*strip_prefix(body).node, Abstraction { .. })
                    && matches!(
                        peel(body_ty).map(|t| &*t.node),
                        Some(TypeNode::Abstraction { .. })
                    ))
            {
                borrowing(
                    errors,
                    var_name,
                    body,
                    "a function cannot return a borrowed value from its call scope",
                );
            }
            if (mult == M::Borrow || (mult == M::One && may_be_resource(inner_ty, walker)))
                && !has_curried_parameters(body, body_ty)
            {
                borrowing(
                    errors,
                    var_name,
                    node,
                    "bind all remaining parameters before executing a resource-taking function body",
                );
            }
            if matches!(mult, M::Zero | M::One | M::Borrow) {
                check_binder(
                    var_name,
                    mult,
                    &inner.function_body_tally(body, body_ty, depth + 1)?,
                    node,
                    walker,
                    errors,
                )?;
            }
            check_linear_type(var_name, inner_ty, mult, node, walker, errors);
            visit(body, &inner, body_ty, errors, depth + 1)?;
        }
        Let {
            var_name,
            var_value,
            body,
            multiplicity,
        }
        | Rec {
            var_name,
            var_value,
            body,
            multiplicity,
            ..
        } => {
            check_owned_binding(var_name, var_value, *multiplicity, node, walker, errors)?;
            let declared = if let Rec {
                var_type,
                companions,
                ..
            } = &*node.node
            {
                let fact = walker
                    .facts
                    .fact(var_value)
                    .ok_or(AnalysisError::MissingOccurrence)?;
                if (fact.value.owned || !fact.value.borrows.is_empty())
                    && (fact.references.contains(var_name)
                        || companions.iter().any(|c| fact.references.contains(&c.name)))
                {
                    ownership(
                        errors,
                        var_name,
                        node,
                        "recursive closures cannot retain owners or loans; pass resources as arguments",
                    );
                }
                Some(var_type)
            } else {
                None
            };
            if *multiplicity == M::Borrow {
                borrowing(
                    errors,
                    var_name,
                    node,
                    "borrow is only supported on function parameters",
                );
            }
            let ty = match declared {
                Some(t) => Some(t.clone()),
                None => walker.term_type(var_value, depth + 1)?,
            };
            let inner = walker.with_var(var_name, ty.as_ref());
            check_loan_scope(
                var_name,
                var_value,
                body,
                *multiplicity,
                node,
                &inner,
                errors,
            )?;
            if matches!(multiplicity, M::Zero | M::One) {
                check_binder(
                    var_name,
                    *multiplicity,
                    &inner.tally(body, depth + 1)?,
                    node,
                    walker,
                    errors,
                )?;
            }
            check_linear_type(var_name, ty.as_ref(), *multiplicity, node, walker, errors);
            visit(
                var_value,
                if declared.is_some() { &inner } else { walker },
                declared,
                errors,
                depth + 1,
            )?;
            visit(body, &inner, None, errors, depth + 1)?;
        }
        If {
            cond,
            then,
            otherwise,
        } => {
            visit(cond, walker, None, errors, depth + 1)?;
            visit(then, walker, expected, errors, depth + 1)?;
            visit(otherwise, walker, expected, errors, depth + 1)?;
        }
        TypeApplication { body, .. }
        | RefinementApplication { body, .. }
        | TypeAbstraction { body, .. }
        | RefinementAbstraction { body, .. } => visit(body, walker, expected, errors, depth + 1)?,
    }
    Ok(())
}
impl Analysis {
    pub fn diagnostics(&self) -> Result<Vec<Diagnostic>> {
        let mut errors = vec![];
        visit(self.term(), &self.walker(), None, &mut errors, 0)?;
        Ok(errors)
    }
}
pub fn check_linearity(term: &Term, context: Option<&TypingContext>) -> Result<Vec<Diagnostic>> {
    Analysis::infer(term, context)?.diagnostics()
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        ast::default_location,
        bindings::{Binder, BinderData, SharedName},
        core_typing::TypingContext,
    };
    fn name(s: &str) -> Name {
        Name::new(s, 1)
    }
    fn term(node: TermNode) -> Term {
        Term::new(node, default_location())
    }
    fn var(n: &Name) -> Term {
        term(TermNode::Var { name: n.clone() })
    }
    fn integer() -> Term {
        term(TermNode::Literal {
            literal: crate::ast::CoreValue::Int(crate::ast::DecimalInt(0.into())),
            ty: Type::builtin("Int"),
        })
    }
    fn app(fun: Term, arg: Term) -> Term {
        term(TermNode::Application { fun, arg })
    }
    fn let_(n: &Name, value: Term, body: Term, m: M) -> Term {
        term(TermNode::Let {
            var_name: n.clone(),
            var_value: value,
            body,
            multiplicity: m,
        })
    }
    fn arrow(n: &Name, domain: Type, result: Type, m: M) -> Type {
        Type::new(
            TypeNode::Abstraction {
                var_name: n.clone(),
                var_type: domain,
                result,
                multiplicity: m,
            },
            default_location(),
        )
    }
    fn lambda(n: &Name, body: Term, ty: Type) -> Term {
        term(TermNode::Annotation {
            expr: term(TermNode::Abstraction {
                var_name: n.clone(),
                body,
            }),
            ty,
        })
    }
    #[test]
    fn shared_arc_occurrences_do_not_overwrite_lexical_facts() {
        let x = name("x");
        let shared = var(&x);
        let yes = let_(&x, integer(), shared.clone(), M::One);
        let no = let_(
            &x,
            term(TermNode::Literal {
                literal: crate::ast::CoreValue::Bool(true),
                ty: Type::builtin("Bool"),
            }),
            shared,
            M::Omega,
        );
        let root = term(TermNode::If {
            cond: integer(),
            then: yes,
            otherwise: no,
        });
        let a = Analysis::infer(&root, None).unwrap();
        let TermNode::If {
            then, otherwise, ..
        } = &*a.term().node
        else {
            panic!()
        };
        let TermNode::Let { body: l, .. } = &*then.node else {
            panic!()
        };
        let TermNode::Let { body: r, .. } = &*otherwise.node else {
            panic!()
        };
        assert_eq!(
            a.facts.fact(l).unwrap().ty.as_ref(),
            Some(&Type::builtin("Int"))
        );
        assert_eq!(
            a.facts.fact(r).unwrap().ty.as_ref(),
            Some(&Type::builtin("Bool"))
        );
    }
    #[test]
    fn opaque_recursive_results_reach_a_finite_shape() {
        let f = name("self");
        let x = name("x");
        let t = term(TermNode::Rec {
            var_name: f.clone(),
            var_type: arrow(
                &x,
                Type::builtin("Int"),
                Type::new(TypeNode::Top, default_location()),
                M::Omega,
            ),
            var_value: term(TermNode::Abstraction {
                var_name: x,
                body: var(&f),
            }),
            body: integer(),
            decreasing_by: vec![],
            multiplicity: M::Omega,
            mutual_group_id: None,
            companions: vec![],
        });
        assert!(check_linearity(&t, None).unwrap().is_empty());
    }
    #[test]
    fn retained_loan_requires_lexical_scope_not_just_last_read() {
        let x = name("owner");
        let y = name("i");
        let f = name("read");
        let r = name("resource");
        let move_ = name("move");
        let inspect = name("inspect");
        let tmp = name("n");
        let resource = Type::new(
            TypeNode::Constructor {
                name: r.clone(),
                args: vec![],
                refinements: vec![],
            },
            default_location(),
        );
        let int = Type::builtin("Int");
        let ctx = TypingContext::new(vec![Binder::new(
            SharedName::new(r),
            BinderData::TypeConstructor {
                args: vec![],
                arg_kinds: vec![],
                rforalls: vec![],
                linear: true,
                is_typeclass: false,
            },
        )])
        .with_var(
            inspect.clone(),
            arrow(&x, resource.clone(), int.clone(), M::Borrow),
        )
        .with_var(
            move_.clone(),
            arrow(&x, resource.clone(), int.clone(), M::One),
        );
        let read = lambda(
            &y,
            app(var(&inspect), var(&x)),
            arrow(&y, int.clone(), int.clone(), M::Omega),
        );
        let read_call = app(var(&f), integer());
        let consume = app(var(&move_), var(&x));
        let bad = lambda(
            &x,
            let_(
                &f,
                read.clone(),
                let_(&tmp, read_call.clone(), consume.clone(), M::Omega),
                M::Omega,
            ),
            arrow(&x, resource.clone(), int.clone(), M::One),
        );
        let good = lambda(
            &x,
            let_(&tmp, let_(&f, read, read_call, M::Omega), consume, M::Omega),
            arrow(&x, resource, int, M::One),
        );
        assert!(check_linearity(&bad,Some(&ctx)).unwrap().iter().any(|e|matches!(&e.detail,DiagnosticKind::Borrowing{reason} if reason.contains("while a borrowed closure is in scope"))));
        assert!(check_linearity(&good, Some(&ctx)).unwrap().is_empty());
    }
    #[test]
    fn complete_resource_call_reserves_owner_until_later_arguments_finish() {
        let x = name("owner");
        let y = name("i");
        let r = name("Resource");
        let finish = name("finish");
        let observe = name("observe");
        let resource = Type::new(
            TypeNode::Constructor {
                name: r.clone(),
                args: vec![],
                refinements: vec![],
            },
            default_location(),
        );
        let int = Type::builtin("Int");
        let ctx = TypingContext::new(vec![Binder::new(
            SharedName::new(r),
            BinderData::TypeConstructor {
                args: vec![],
                arg_kinds: vec![],
                rforalls: vec![],
                linear: true,
                is_typeclass: false,
            },
        )])
        .with_var(
            finish.clone(),
            arrow(
                &x,
                resource.clone(),
                arrow(&y, int.clone(), int.clone(), M::Omega),
                M::One,
            ),
        )
        .with_var(
            observe.clone(),
            arrow(&x, resource.clone(), int.clone(), M::Borrow),
        );
        let body = app(app(var(&finish), var(&x)), app(var(&observe), var(&x)));
        let t = lambda(&x, body, arrow(&x, resource, int, M::One));
        assert!(check_linearity(&t, Some(&ctx)).unwrap().is_empty());
    }
}
