//! Whole core checking, as used after elaboration, refinement execution and
//! binding. Diagnostic decomposition must not decide program validity:
//! an invalid or inconclusive whole query always rejects.
use crate::{
    ast::{LiquidNode, Literal, Term, Type},
    core_check::{CheckError, Checker},
    core_typing::{TypingContext, TypingError},
    entailment::entailment_context,
    horn::contains_horn_constraint,
    horn_solver,
    inductives::ConstructorRegistry,
    kind::Kind,
    linearity::{self, Diagnostic as OwnershipDiagnostic},
    location::Location,
    name::{FreshCounter, Name},
    qualifiers::extract_qualifier_atoms,
    smt_prepare::Scope,
    smt_solver::{Verdict, verify_diagnostic},
    vcs::{Constraint, ConstraintNode},
    well_formed::wellformed,
};
use serde::Serialize;

#[derive(Clone, Debug, Serialize)]
#[serde(tag = "category", rename_all = "snake_case")]
pub enum Diagnostic {
    Core {
        error: String,
        location: Location,
    },
    Refinement {
        location: Location,
        // Keep the entire unsimplified scoped obligation and solver outcome.
        // Display simplification is a separate, non-authoritative stage.
        constraint: Constraint,
        verdict: Verdict,
    },
    Unverified {
        location: Location,
        reason: String,
    },
    Undecidable {
        warning: crate::refinement_warnings::Warning,
    },
    Ownership {
        diagnostic: OwnershipDiagnostic,
    },
}

fn file(loc: &Option<Location>) -> bool {
    matches!(loc, Some(Location::File { .. }))
}
fn loc(c: &Constraint) -> Option<Location> {
    match &*c.0 {
        ConstraintNode::Liquid { loc, .. }
        | ConstraintNode::Implication { loc, .. }
        | ConstraintNode::Conjunction { loc, .. } => loc.clone(),
        _ => None,
    }
}
/// Source goal_location: prefer the goal's real span, then the
/// innermost enclosing authored obligation, over unrelated context.
pub fn goal_location(c: &Constraint) -> Option<Location> {
    match &*c.0 {
        ConstraintNode::Implication { seq, .. }
        | ConstraintNode::Uninterpreted { seq, .. }
        | ConstraintNode::Reflected { seq, .. }
        | ConstraintNode::TypeVariable { seq, .. } => {
            let inner = goal_location(seq);
            let outer = loc(c);
            if file(&inner) {
                inner
            } else if file(&outer) {
                outer
            } else {
                inner.or(outer)
            }
        }
        ConstraintNode::Conjunction { left, right, .. } => {
            let l = goal_location(left);
            if file(&l) {
                return l;
            }
            let r = goal_location(right);
            if file(&r) { r } else { l.or(r) }
        }
        ConstraintNode::Liquid { .. } => loc(c),
    }
}
fn constraint_location(c: &Constraint) -> Option<Location> {
    loc(c).or_else(|| match &*c.0 {
        ConstraintNode::Implication { seq, .. }
        | ConstraintNode::Uninterpreted { seq, .. }
        | ConstraintNode::Reflected { seq, .. } => constraint_location(seq),
        ConstraintNode::Conjunction { left, right, .. } => {
            constraint_location(left).or_else(|| constraint_location(right))
        }
        _ => None,
    })
}
fn rewrap(c: &Constraint, seq: Constraint) -> Result<Constraint, TypingError> {
    Ok(Constraint::new(match &*c.0 {
        ConstraintNode::Implication {
            name,
            base,
            pred,
            loc,
            ..
        } => ConstraintNode::Implication {
            name: name.clone(),
            base: base.clone(),
            pred: pred.clone(),
            loc: loc.clone(),
            seq,
        },
        ConstraintNode::Uninterpreted {
            name,
            ty,
            is_refinement,
            ..
        } => ConstraintNode::Uninterpreted {
            name: name.clone(),
            ty: ty.clone(),
            is_refinement: *is_refinement,
            seq,
        },
        ConstraintNode::Reflected {
            name,
            ty,
            params,
            body,
            ..
        } => ConstraintNode::Reflected {
            name: name.clone(),
            ty: ty.clone(),
            params: params.clone(),
            body: body.clone(),
            seq,
        },
        _ => return Err(TypingError::Assertion),
    }))
}
const MAX_DIAGNOSTIC_WORK: usize = 1_000_000;
fn spend(budget: &mut usize) -> Result<(), TypingError> {
    *budget = budget.checked_sub(1).ok_or(TypingError::ResourceLimit)?;
    Ok(())
}
/// Source CNF, followed by the optional split of AND in the innermost
/// conclusion. Keep all lexical declarations and source locations. Never
/// replace a disjunction with multiple required obligations.
fn split(
    c: &Constraint,
    split_goal: bool,
    budget: &mut usize,
) -> Result<Vec<Constraint>, TypingError> {
    let mut result = vec![];
    let mut work = vec![(c, Vec::<&Constraint>::new())];
    while let Some((c, mut path)) = work.pop() {
        spend(budget)?;
        match &*c.0 {
            ConstraintNode::Conjunction { left, right, .. } if !split_goal => {
                // Charge the duplicated lexical spine before allocating it.
                *budget = budget
                    .checked_sub(path.len())
                    .ok_or(TypingError::ResourceLimit)?;
                work.push((right, path.clone()));
                work.push((left, path));
            }
            ConstraintNode::Implication { seq, .. }
            | ConstraintNode::Uninterpreted { seq, .. }
            | ConstraintNode::Reflected { seq, .. } => {
                path.push(c);
                if path.len() > 2048 {
                    return Err(TypingError::ResourceLimit);
                }
                work.push((seq, path));
            }
            ConstraintNode::Liquid { expr, loc } => {
                let mut leaves = vec![];
                if split_goal {
                    let mut todo = vec![expr];
                    while let Some(e) = todo.pop() {
                        spend(budget)?;
                        match &*e.node {
                            LiquidNode::App { fun, args }
                                if fun == &Name::new("&&", 0) && args.len() == 2 =>
                            {
                                todo.push(&args[1]);
                                todo.push(&args[0]);
                            }
                            LiquidNode::Literal {
                                literal: Literal::Bool(true),
                            } => {}
                            _ => leaves.push(e),
                        }
                    }
                }
                // Source deliberately returns the original clause if the
                // flattened conclusion has zero or one required conjunct.
                let goals = if leaves.len() > 1 {
                    leaves
                        .into_iter()
                        .map(|l| Constraint::liquid(l.clone(), loc.clone()))
                        .collect()
                } else {
                    vec![c.clone()]
                };
                for mut goal in goals {
                    for wrapper in path.iter().rev() {
                        spend(budget)?;
                        goal = rewrap(wrapper, goal)?;
                    }
                    result.push(goal);
                }
            }
            _ => return Err(TypingError::Assertion),
        }
    }
    Ok(result)
}
fn trivial(c: &Constraint) -> bool {
    let mut current = c;
    loop {
        match &*current.0 {
            ConstraintNode::Implication { seq, .. }
            | ConstraintNode::Uninterpreted { seq, .. }
            | ConstraintNode::Reflected { seq, .. } => current = seq,
            _ => return current.is_literal_true(),
        }
    }
}
fn failure(c: Constraint, verdict: Verdict, term_loc: &Location, fallback: bool) -> Diagnostic {
    let goal = goal_location(&c);
    let pos = if fallback || !file(&goal) {
        constraint_location(&c)
    } else {
        goal
    };
    Diagnostic::Refinement {
        location: pos.unwrap_or_else(|| term_loc.clone()),
        constraint: c,
        verdict,
    }
}
fn core(error: CheckError, location: Location) -> Diagnostic {
    let kind = match error {
        CheckError::VariableNotInContext => "CoreVariableNotInContext",
        CheckError::InvalidApplication => "CoreInvalidApplicationError",
        CheckError::Wellformedness => "CoreWellformnessError",
        CheckError::WrongKind => "CoreWrongKindInTypeApplicationError",
        CheckError::RequiresBareTypes => "CoreTypeApplicationRequiresBareTypesError",
        CheckError::Subtyping => "CoreSubtypingError",
        CheckError::UnreachablePattern(location) => {
            return Diagnostic::Core {
                error: "UnreachablePatternError".into(),
                location,
            };
        }
        other => {
            return Diagnostic::Unverified {
                location,
                reason: format!("{other:?}"),
            };
        }
    };
    Diagnostic::Core {
        error: kind.into(),
        location,
    }
}

struct Proof<'a> {
    ctx: &'a TypingContext,
    fresh: &'a mut FreshCounter,
    registry: &'a ConstructorRegistry,
    timeout_ms: u32,
}
impl Proof<'_> {
    fn whole(&mut self, c: &Constraint) -> (horn_solver::Assignment, Verdict) {
        let atoms = match extract_qualifier_atoms(self.ctx, None, None, Some(512)) {
            Ok(a) => a,
            Err(e) => {
                return (
                    vec![],
                    Verdict::Unsupported {
                        reason: format!("{e:?}"),
                    },
                );
            }
        };
        horn_solver::solve(
            c,
            Some(self.ctx),
            Some(&atoms),
            self.fresh,
            self.registry,
            self.timeout_ms,
        )
    }
    fn plain(&mut self, c: &Constraint) -> Verdict {
        verify_diagnostic(
            c,
            Scope::default(),
            self.fresh,
            self.registry,
            self.timeout_ms,
        )
    }
    fn explain(
        &mut self,
        full: &Constraint,
        term_loc: &Location,
        whole: Verdict,
    ) -> Vec<Diagnostic> {
        // This full VC was projected again. The original model may name
        // earlier fresh binders; do not attach it to the reprojected VC.
        let fallback = || {
            let verdict = match &whole {
                Verdict::Invalid { .. } => Verdict::Invalid {
                    model: None,
                    bindings: vec![],
                },
                other => other.clone(),
            };
            vec![failure(full.clone(), verdict, term_loc, true)]
        };
        // If a valid proof is unavailable because of resource exhaustion or
        // unsupported operations, don't turn that into a fabricated model.
        if !matches!(whole, Verdict::Invalid { .. }) {
            return fallback();
        }
        let assigned = match contains_horn_constraint(full) {
            Ok(false) => full.clone(),
            Ok(true) => {
                let (a, status) = self.whole(full);
                if matches!(
                    status,
                    Verdict::Unknown { .. } | Verdict::Unsupported { .. }
                ) {
                    return fallback();
                }
                match horn_solver::apply_assignment(&a, full) {
                    Ok(c) => c,
                    Err(_) => return fallback(),
                }
            }
            Err(_) => return fallback(),
        };
        let mut budget = MAX_DIAGNOSTIC_WORK;
        let Ok(clauses) = split(&assigned, false, &mut budget) else {
            return fallback();
        };
        let mut diagnostics = vec![];
        let mut queries = 4096usize;
        for clause in clauses {
            if trivial(&clause) {
                continue;
            }
            // Limit *actual* query counts along with transformation work.
            if spend(&mut queries).is_err() {
                return fallback();
            }
            let verdict = self.plain(&clause);
            if verdict.proved() {
                continue;
            }
            let Ok(parts) = split(&clause, true, &mut budget) else {
                return fallback();
            };
            let mut failed = false;
            for part in parts {
                if spend(&mut queries).is_err() {
                    return fallback();
                }
                let v = self.plain(&part);
                if !v.proved() {
                    diagnostics.push(failure(part, v, term_loc, false));
                    failed = true;
                }
            }
            if !failed {
                diagnostics.push(failure(clause, verdict, term_loc, false))
            }
        }
        if diagnostics.is_empty() {
            fallback()
        } else {
            diagnostics
        }
    }
}
/// Whole source check_type_errors: well-formedness, actual core construction,
/// one global entailment, then independent ownership diagnostics. A thrown
/// core error stops before ownership (the source recovery change is separate).
/// A clean result means this core check passed, not that proofs, linking,
/// synthesis or runtime preparation were performed.
pub fn check_type_errors(
    ctx: &TypingContext,
    term: &Term,
    expected: &Type,
    fresh: &mut FreshCounter,
    registry: &ConstructorRegistry,
    timeout_ms: u32,
) -> Vec<Diagnostic> {
    let unverified = |reason: String| Diagnostic::Unverified {
        location: term.loc.clone(),
        reason,
    };
    match wellformed(ctx, expected, &Kind::Star, fresh) {
        Ok(true) => {}
        Ok(false) => return vec![core(CheckError::Wellformedness, expected.loc.clone())],
        Err(e) => return vec![unverified(format!("{e:?}"))],
    }
    let mut checker = Checker::new(fresh, registry).with_native_entailment(timeout_ms);
    let goal = match checker.check(ctx, term, expected) {
        Ok(c) => c,
        Err(e) => {
            return vec![core(
                e,
                checker
                    .failure_location()
                    .cloned()
                    .unwrap_or_else(|| term.loc.clone()),
            )];
        }
    };
    let mut proof = Proof {
        ctx,
        fresh,
        registry,
        timeout_ms,
    };
    let mut diagnostics = match entailment_context(ctx, goal.clone(), proof.fresh, registry) {
        Ok(full) => {
            let (_, verdict) = proof.whole(&full);
            if verdict.proved() {
                vec![]
            } else {
                // Source re-projects before explaining failure, using the
                // same fresh-name supply. Do not solve each Horn client in
                // isolation: infer against that second full projected VC.
                match entailment_context(ctx, goal, proof.fresh, registry) {
                    Ok(second) => proof.explain(&second, &term.loc, verdict),
                    Err(_) => vec![failure(full, verdict, &term.loc, true)],
                }
            }
        }
        Err(e) => vec![unverified(format!("{e:?}"))],
    };
    match linearity::check_linearity(term, Some(ctx)) {
        Ok(ds) => diagnostics.extend(
            ds.into_iter()
                .map(|diagnostic| Diagnostic::Ownership { diagnostic }),
        ),
        Err(e) => diagnostics.push(unverified(format!("{e:?}"))),
    }
    diagnostics
}

/// The source driver runs warnings only after a fully checked core. Strict
/// mode rejects every undecidable construct, but still reports false
/// parameters as warnings. No evaluator, synthesis or LLVM preparation here.
#[derive(Debug, Serialize)]
pub struct CheckedCore {
    pub diagnostics: Vec<Diagnostic>,
    pub false_parameter_warnings: Vec<crate::refinement_warnings::Warning>,
    pub decidability_warnings: Vec<crate::refinement_warnings::Warning>,
}
pub struct CheckOptions<'a> {
    pub timeout_ms: u32,
    pub source_path: Option<&'a str>,
    pub strict_decidable: bool,
}
impl CheckedCore {
    pub fn accepted(&self) -> bool {
        self.diagnostics.is_empty()
    }
    pub fn check(
        ctx: &TypingContext,
        term: &Term,
        expected: &Type,
        fresh: &mut FreshCounter,
        registry: &ConstructorRegistry,
        options: CheckOptions<'_>,
    ) -> Self {
        let CheckOptions {
            timeout_ms,
            source_path,
            strict_decidable,
        } = options;
        let diagnostics = check_type_errors(ctx, term, expected, fresh, registry, timeout_ms);
        let mut result = Self {
            diagnostics,
            false_parameter_warnings: vec![],
            decidability_warnings: vec![],
        };
        if !result.accepted() {
            return result;
        }
        use crate::refinement_warnings::{
            collect_decidability_warnings, collect_false_parameter_warnings,
        };
        let failed = |e| Diagnostic::Unverified {
            location: term.loc.clone(),
            reason: format!("{e:?}"),
        };
        match collect_false_parameter_warnings(term, source_path) {
            Ok(w) => result.false_parameter_warnings = w,
            Err(e) => {
                result.diagnostics.push(failed(e));
                return result;
            }
        }
        match collect_decidability_warnings(term, source_path) {
            Ok(w) => result.decidability_warnings = w,
            Err(e) => {
                result.diagnostics.push(failed(e));
                return result;
            }
        }
        if strict_decidable {
            result.diagnostics.extend(
                result
                    .decidability_warnings
                    .iter()
                    .cloned()
                    .map(|warning| Diagnostic::Undecidable { warning }),
            );
        }
        result
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        ast::{Liquid, TypeNode, default_location},
        core_typing::app,
    };
    #[test]
    fn splits_only_required_conjuncts_and_preserves_lexical_spans() {
        let span = Location::File {
            file: "test.ae".into(),
            start: crate::location::Position { line: 2, column: 3 },
            end: crate::location::Position { line: 2, column: 8 },
        };
        let a = Liquid::variable(Name::new("a", 1));
        let b = Liquid::variable(Name::new("b", 2));
        let either = app(Name::new("||", 0), vec![a.clone(), b]);
        let both = app(Name::new("&&", 0), vec![a.clone(), either.clone()]);
        let unwrap = |seq| {
            Constraint::new(ConstraintNode::Implication {
                name: Name::new("a", 1),
                base: Type::builtin("Bool"),
                pred: Liquid::literal(Literal::Bool(true)),
                seq,
                loc: Some(span.clone()),
            })
        };
        let c = unwrap(Constraint::liquid(both, None));
        let mut budget = MAX_DIAGNOSTIC_WORK;
        let parts = split(&c, true, &mut budget).unwrap();
        assert_eq!(
            parts,
            vec![
                unwrap(Constraint::liquid(a, None)),
                unwrap(Constraint::liquid(either, None))
            ]
        );
        assert_eq!(goal_location(&parts[0]), Some(span));
    }
    #[test]
    fn projection_or_unknown_cannot_clear_a_failed_check() {
        let registry = ConstructorRegistry::default();
        let ctx = TypingContext::new(vec![]);
        let mut fresh = FreshCounter::default();
        let mut p = Proof {
            ctx: &ctx,
            fresh: &mut fresh,
            registry: &registry,
            timeout_ms: 1000,
        };
        let loc = default_location();
        let c = Constraint::truth(true);
        assert!(matches!(
            &p.explain(
                &c,
                &loc,
                Verdict::Unknown {
                    reason: "timeout".into()
                }
            )[..],
            [Diagnostic::Refinement {
                verdict: Verdict::Unknown { .. },
                ..
            }]
        ));
        assert!(matches!(
            &p.explain(
                &c,
                &loc,
                Verdict::Invalid {
                    model: None,
                    bindings: vec![]
                }
            )[..],
            [Diagnostic::Refinement {
                verdict: Verdict::Invalid { .. },
                ..
            }]
        ));
        // An ill-formed expected type takes precedence even if the body
        // contains a separate error.
        let ty = Type::new(
            TypeNode::Var {
                name: Name::new("missing", 7),
            },
            loc.clone(),
        );
        let term = Term::new(
            crate::ast::TermNode::Var {
                name: Name::new("absent", 8),
            },
            loc,
        );
        assert!(
            matches!(&check_type_errors(&ctx,&term,&ty,&mut fresh,&registry,1000)[..],[Diagnostic::Core{error,..}] if error=="CoreWellformnessError")
        );
    }
}
