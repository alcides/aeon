//! Partial explicit tactic sketches. This deliberately uses the distinct
//! source tactics/holes.py judgment rather than identification.get_holes_info.
use super::*;
use crate::ast::Literal;
use crate::core_typing::type_substitution;
#[path = "tactic_components.rs"]
mod tactic_components;
use serde::Serialize;
pub(super) use tactic_components::ComponentCache;
pub(crate) use tactic_components::core_types_equal;

#[derive(Clone, Debug, Serialize)]
pub struct TacticSketch {
    pub term: Term,
    pub goal: Type,
}
fn tactic_loc() -> Location {
    Location::Synthesized {
        reason: "tactics".into(),
    }
}
fn tactic_term(node: TermNode) -> Term {
    Term::new(node, tactic_loc())
}
fn tactic_var(name: Name) -> Term {
    tactic_term(TermNode::Var { name })
}
fn annotated_hole(name: Name, ty: Type, hole_loc: Location) -> Term {
    tactic_term(TermNode::Annotation {
        expr: Term::new(TermNode::Hole { name }, hole_loc),
        ty,
    })
}
fn norm(ty: &Type, refined: bool) -> Type {
    if refined {
        ty.clone()
    } else {
        ty.refined_to_unrefined()
    }
}

/// Rewriting a focal hole differs from general term substitution:
/// inst drops the immediately enclosing annotation, split replaces or
/// inserts it and preserves both the authored hole and annotation locations.
#[derive(Clone, Copy)]
enum FocalEdit<'a> {
    Replace(&'a Term),
    Expected(&'a Type),
}
fn rewrite(
    term: &Term,
    target: &Name,
    edit: FocalEdit<'_>,
    depth: usize,
    work: &mut usize,
) -> Result<Term> {
    tick(work)?;
    if depth > 512 {
        return Err(ProofError::ResourceLimit);
    }
    let go = |child: &Term, work: &mut usize| rewrite(child, target, edit, depth + 1, work);
    if let TermNode::Hole { name } = &*term.node
        && name == target
    {
        return Ok(match edit {
            FocalEdit::Replace(t) => t.clone(),
            FocalEdit::Expected(ty) => Term::new(
                TermNode::Annotation {
                    expr: term.clone(),
                    ty: ty.clone(),
                },
                term.loc.clone(),
            ),
        });
    }
    let node = match &*term.node {
        TermNode::Annotation { expr, ty } => {
            if matches!(&*expr.node,TermNode::Hole{name} if name==target) {
                match edit {
                    FocalEdit::Replace(t) => return Ok(t.clone()),
                    FocalEdit::Expected(new) => TermNode::Annotation {
                        expr: expr.clone(),
                        ty: new.clone(),
                    },
                }
            } else {
                TermNode::Annotation {
                    expr: go(expr, work)?,
                    ty: ty.clone(),
                }
            }
        }
        TermNode::Application { fun, arg } => TermNode::Application {
            fun: go(fun, work)?,
            arg: go(arg, work)?,
        },
        TermNode::Abstraction { var_name, body } => TermNode::Abstraction {
            var_name: var_name.clone(),
            body: go(body, work)?,
        },
        TermNode::If {
            cond,
            then,
            otherwise,
        } => TermNode::If {
            cond: go(cond, work)?,
            then: go(then, work)?,
            otherwise: go(otherwise, work)?,
        },
        TermNode::TypeApplication { body, ty } => TermNode::TypeApplication {
            body: go(body, work)?,
            ty: ty.clone(),
        },
        TermNode::RefinementApplication { body, refinement } => TermNode::RefinementApplication {
            body: go(body, work)?,
            refinement: refinement.clone(),
        },
        TermNode::Rec {
            var_name,
            var_type,
            var_value,
            body,
            multiplicity,
            decreasing_by,
            mutual_group_id,
            companions,
        } => TermNode::Rec {
            var_name: var_name.clone(),
            var_type: var_type.clone(),
            var_value: go(var_value, work)?,
            body: go(body, work)?,
            multiplicity: *multiplicity,
            decreasing_by: decreasing_by.clone(),
            mutual_group_id: mutual_group_id.clone(),
            companions: companions.clone(),
        },
        TermNode::Var { .. } | TermNode::Literal { .. } | TermNode::Hole { .. } => {
            return Ok(term.clone());
        }
        _ => return Err(unsupported("unsupported term shape in focal rewrite")),
    };
    Ok(Term::new(node, term.loc.clone()))
}
pub fn rewrite_focal(
    term: &Term,
    target: &Name,
    replacement: Option<&Term>,
    expected: Option<&Type>,
) -> Result<Term> {
    let edit = match (replacement, expected) {
        (Some(t), None) => FocalEdit::Replace(t),
        (None, Some(ty)) => FocalEdit::Expected(ty),
        _ => return Err(unsupported("exactly one focal edit required")),
    };
    {
        let mut work = WORK;
        rewrite(term, target, edit, 0, &mut work)
    }
}
fn fresh_proofs<'a>(
    fresh: &'a mut FreshCounter,
    registry: &'a ConstructorRegistry,
    timeout_ms: u32,
) -> Proofs<'a> {
    Proofs {
        fresh,
        registry,
        timeout_ms,
        work: WORK,
        sketch_check: None,
        component_cache: vec![],
    }
}
/// Shared source grammar preparation. The authored proof tactics keep
/// their separate selection policy, while native synthesis supplies its
/// own exact skip and expression domain.
pub(crate) fn search_components(
    ctx: &TypingContext,
    goal: Option<&Type>,
    logical: bool,
    skip: &dyn Fn(&Name) -> bool,
    fresh: &mut FreshCounter,
    registry: &ConstructorRegistry,
) -> Result<Vec<(Term, Type)>> {
    fresh_proofs(fresh, registry, 1000).build_components(ctx, goal, logical, skip)
}
pub(crate) fn search_declaration_instances(
    ctx: &TypingContext,
    name: &Name,
    ty: &Type,
    goal: &Type,
    fresh: &mut FreshCounter,
    registry: &ConstructorRegistry,
) -> Result<Vec<(Term, Type)>> {
    fresh_proofs(fresh, registry, 1000).declaration_instances(name, ty, ctx, Some(goal))
}
pub(crate) fn search_goal_key(goal: &Type) -> Result<Option<Type>> {
    let mut work = WORK;
    tactic_components::base(goal)
        .filter(|t| matches!(&*t.node,TypeNode::Constructor{args,refinements,..} if !args.is_empty() || !refinements.is_empty()))
        .map(|t| tactic_components::canonical_goal(t,&mut work))
        .transpose()
}
pub(crate) fn search_bindings(ctx: &TypingContext, logical: bool) -> Vec<(Name, Type)> {
    tactic_components::grammar_bindings(ctx, logical)
}
pub(crate) fn search_shapes_match(a: &Type, b: &Type) -> bool {
    tactic_components::shapes_match(a, b)
}

pub fn collect_tactic_judgments(
    ctx: &TypingContext,
    term: &Term,
    goal: &Type,
    refined: bool,
    fresh: &mut FreshCounter,
    registry: &ConstructorRegistry,
    timeout_ms: u32,
) -> Result<HashMap<Name, HoleJudgment>> {
    fresh_proofs(fresh, registry, timeout_ms).tactic_judgments(ctx, term, goal, refined)
}
pub fn tactic_feasible(ctx: &TypingContext, sketch: &TacticSketch) -> bool {
    let annotation = Term::new(
        TermNode::Annotation {
            expr: sketch.term.clone(),
            ty: sketch.goal.clone(),
        },
        default_location(),
    );
    matches!(check_linearity(&annotation,Some(ctx)),Ok(ds) if ds.is_empty())
}
pub fn tactic_step(
    ctx: &TypingContext,
    sketch: &TacticSketch,
    target: &Name,
    step: &str,
    fresh: &mut FreshCounter,
    registry: &ConstructorRegistry,
    timeout_ms: u32,
) -> Result<Option<TacticSketch>> {
    fresh_proofs(fresh, registry, timeout_ms).tactic_step(ctx, sketch, target, step)
}

/// Use a caller's enclosing typed sketch, not only the isolated goal.
#[allow(clippy::too_many_arguments)] // Source state + checker callback seam.
pub fn tactic_step_with_validator(
    ctx: &TypingContext,
    sketch: &TacticSketch,
    target: &Name,
    step: &str,
    fresh: &mut FreshCounter,
    registry: &ConstructorRegistry,
    timeout_ms: u32,
    check_sketch: &dyn Fn(&Term) -> bool,
) -> Result<Option<TacticSketch>> {
    let mut engine = fresh_proofs(fresh, registry, timeout_ms);
    engine.sketch_check = Some(check_sketch);
    engine.tactic_step(ctx, sketch, target, step)
}

fn concrete_types(ctx: &TypingContext) -> Vec<Type> {
    let mut result: Vec<_> = ["Int", "Bool", "Float", "String"]
        .into_iter()
        .map(Type::builtin)
        .collect();
    let mut seen: HashSet<String> = ["Int", "Bool", "Float", "String"]
        .into_iter()
        .map(str::to_owned)
        .collect();
    for (_, ty) in ctx.concrete_vars() {
        let base = ty.base();
        if let TypeNode::Constructor { name, .. } = &*base.node
            && !base.source_eq(&Type::builtin("Unit"))
            && seen.insert(name.pretty().into())
        {
            result.push(base);
        }
    }
    result
}

impl Proofs<'_> {
    fn tactic_judgments(
        &mut self,
        ctx: &TypingContext,
        term: &Term,
        goal: &Type,
        refined: bool,
    ) -> Result<HashMap<Name, HoleJudgment>> {
        let mut out = HashMap::new();
        self.collect_tactics(ctx, term, goal, refined, 0, &mut out)?;
        Ok(out)
    }
    fn collect_tactics(
        &mut self,
        ctx: &TypingContext,
        term: &Term,
        goal: &Type,
        refined: bool,
        depth: usize,
        out: &mut HashMap<Name, HoleJudgment>,
    ) -> Result<()> {
        tick(&mut self.work)?;
        if depth > 512 {
            return Err(ProofError::ResourceLimit);
        }
        let d = depth + 1;
        match &*term.node {
            TermNode::Hole { name } => {
                out.insert(
                    name.clone(),
                    HoleJudgment {
                        expected: norm(goal, refined),
                        context: ctx.snapshot(),
                    },
                );
            }
            TermNode::Annotation { expr, ty } => {
                self.collect_tactics(ctx, expr, &norm(ty, refined), refined, d, out)?
            }
            TermNode::Abstraction { var_name, body } => {
                let TypeNode::Abstraction {
                    var_name: formal,
                    var_type,
                    result,
                    ..
                } = &*goal.node
                else {
                    return Err(unsupported("tactic abstraction has non-arrow type"));
                };
                let inner = substitution_in_type(
                    result,
                    &variable(var_name),
                    formal,
                    self.fresh,
                    self.registry,
                )
                .map_err(unsupported)?;
                self.collect_tactics(
                    &ctx.with_var(var_name.clone(), var_type.clone()),
                    body,
                    &inner,
                    refined,
                    d,
                    out,
                )?;
            }
            TermNode::Application { fun, arg } => {
                let ft = if holes_with_budget(fun, &mut self.work)?.is_empty() {
                    Some(self.synth(ctx, fun)?)
                } else {
                    None
                };
                if let Some(ft) = ft
                    && let TypeNode::Abstraction { var_type, .. } = &*ft.node
                {
                    self.collect_tactics(ctx, fun, &ft, refined, d, out)?;
                    self.collect_tactics(ctx, arg, var_type, refined, d, out)?;
                } else {
                    self.collect_tactics(ctx, fun, goal, refined, d, out)?;
                    self.collect_tactics(ctx, arg, goal, refined, d, out)?;
                }
            }
            TermNode::If {
                cond,
                then,
                otherwise,
            } => {
                self.collect_tactics(ctx, cond, &Type::builtin("Bool"), refined, d, out)?;
                self.collect_tactics(ctx, then, goal, refined, d, out)?;
                self.collect_tactics(ctx, otherwise, goal, refined, d, out)?;
            }
            TermNode::Rec {
                var_name,
                var_type,
                var_value,
                body,
                ..
            } => {
                self.collect_tactics(ctx, var_value, var_type, refined, d, out)?;
                self.collect_tactics(
                    &ctx.with_var(var_name.clone(), var_type.clone()),
                    body,
                    goal,
                    refined,
                    d,
                    out,
                )?;
            }
            TermNode::RefinementApplication { body, .. } => {
                self.collect_tactics(ctx, body, goal, refined, d, out)?
            }
            TermNode::TypeApplication { body, .. } => {
                let ty = self.synth(ctx, body)?;
                let expected = if matches!(*ty.node, TypeNode::Polymorphism { .. }) {
                    &ty
                } else {
                    goal
                };
                self.collect_tactics(ctx, body, expected, refined, d, out)?;
            }
            TermNode::Var { .. } | TermNode::Literal { .. } => {}
            _ => return Err(unsupported("unsupported term shape in tactic judgment")),
        }
        Ok(())
    }
    fn feasible(&self, ctx: &TypingContext, sketch: &TacticSketch) -> bool {
        self.sketch_check
            .map_or_else(|| tactic_feasible(ctx, sketch), |check| check(&sketch.term))
    }
    fn transition(&self, ctx: &TypingContext, term: Term, goal: Type) -> Option<TacticSketch> {
        let sketch = TacticSketch { term, goal };
        self.feasible(ctx, &sketch).then_some(sketch)
    }
    fn replace_transition(
        &self,
        ctx: &TypingContext,
        sketch: &TacticSketch,
        target: &Name,
        candidate: Term,
    ) -> Result<Option<TacticSketch>> {
        let term = substitute_term(&sketch.term, &candidate, target).map_err(unsupported)?;
        Ok(self.transition(ctx, term, sketch.goal.clone()))
    }
    fn tactic_step(
        &mut self,
        ctx: &TypingContext,
        sketch: &TacticSketch,
        target: &Name,
        step: &str,
    ) -> Result<Option<TacticSketch>> {
        tick(&mut self.work)?;
        let mut holes = self.tactic_judgments(ctx, &sketch.term, &sketch.goal, true)?;
        let Some(j) = holes.remove(target) else {
            return Ok(None);
        };
        let hole_ctx = &j.context;
        let goal = &j.expected;
        match step {
            "assumption" | "apply?" => {
                for (x, xty) in hole_ctx.concrete_vars() {
                    tick(&mut self.work)?;
                    if excluded(x.pretty()) {
                        continue;
                    }
                    if self.fits(hole_ctx, &xty, goal)
                        && (step == "apply?" || self.fits(hole_ctx, goal, &xty))
                        && let Some(n) =
                            self.replace_transition(ctx, sketch, target, tactic_var(x))?
                    {
                        return Ok(Some(n));
                    }
                }
            }
            "split" => {
                if let TypeNode::Refined {
                    name,
                    base,
                    refinement,
                } = &*goal.node
                    && let LiquidNode::App { fun, args } = &*refinement.node
                    && fun == &Name::new("&&", 0)
                    && args.len() == 2
                {
                    let ty = Type::new(
                        TypeNode::Refined {
                            name: name.clone(),
                            base: base.clone(),
                            refinement: args[0].clone(),
                        },
                        goal.loc.clone(),
                    );
                    let term = rewrite(
                        &sketch.term,
                        target,
                        FocalEdit::Expected(&ty),
                        0,
                        &mut self.work,
                    )?;
                    return Ok(self.transition(ctx, term, sketch.goal.clone()));
                }
            }
            "by_cases" => {
                for (b, bty) in hole_ctx.concrete_vars() {
                    tick(&mut self.work)?;
                    if excluded(b.pretty()) || !self.fits(hole_ctx, &bty, &Type::builtin("Bool")) {
                        continue;
                    }
                    let ht = Name::new("_then", self.fresh.fresh());
                    let he = Name::new("_else", self.fresh.fresh());
                    let candidate = tactic_term(TermNode::If {
                        cond: tactic_var(b),
                        then: annotated_hole(ht, goal.clone(), default_location()),
                        otherwise: annotated_hole(he, goal.clone(), default_location()),
                    });
                    if let Some(n) = self.replace_transition(ctx, sketch, target, candidate)? {
                        return Ok(Some(n));
                    }
                }
            }
            "inst" => {
                if let TypeNode::Polymorphism { name, kind, body } = &*goal.node {
                    for tau in concrete_types(hole_ctx) {
                        tick(&mut self.work)?;
                        if !matches!(hole_ctx.kind_of(&tau),Ok(k) if k.compatible_with(kind)) {
                            continue;
                        }
                        let ty = type_substitution(body, name, &tau).map_err(unsupported)?;
                        let h = Name::new("_ti", self.fresh.fresh());
                        let wrapped = tactic_term(TermNode::TypeApplication {
                            body: annotated_hole(h, ty.clone(), tactic_loc()),
                            ty: tau,
                        });
                        let term = rewrite(
                            &sketch.term,
                            target,
                            FocalEdit::Replace(&wrapped),
                            0,
                            &mut self.work,
                        )?;
                        let new_goal = if goal.source_eq(&sketch.goal) {
                            ty
                        } else {
                            sketch.goal.clone()
                        };
                        if let Some(n) = self.transition(ctx, term, new_goal) {
                            return Ok(Some(n));
                        }
                    }
                }
            }
            "constructor" => {
                if let TypeNode::Abstraction {
                    var_name, result, ..
                } = &*goal.node
                {
                    let vn = Name::new(&format!("{}_i", var_name.pretty()), self.fresh.fresh());
                    let ty = substitution_in_type(
                        result,
                        &variable(&vn),
                        var_name,
                        self.fresh,
                        self.registry,
                    )
                    .map_err(unsupported)?;
                    let h = Name::new("_h", self.fresh.fresh());
                    let lam = tactic_term(TermNode::Abstraction {
                        var_name: vn,
                        body: annotated_hole(h, ty, default_location()),
                    });
                    return self.replace_transition(ctx, sketch, target, lam);
                }
                return self.constructor_application(ctx, sketch, target, hole_ctx, goal);
            }
            "choose_literal" => {
                use crate::literal_models::{
                    LiteralHole, base_name, has_refinement, solve_literals,
                };
                let Some(base) = base_name(goal) else {
                    return Ok(None);
                };
                if !matches!(base.as_str(), "Int" | "Bool" | "Float") {
                    return Ok(None);
                }
                let hole = LiteralHole::new(target.clone(), goal.clone());
                let models = solve_literals(
                    hole_ctx,
                    &[hole],
                    1,
                    self.fresh,
                    self.registry,
                    self.timeout_ms,
                );
                let lit = models
                    .ok()
                    .and_then(|mut rows| rows.pop())
                    .and_then(|mut row| row.pop())
                    .map(|(_, t)| t);
                let candidate = match lit {
                    Some(t) => t,
                    None if has_refinement(goal) => return Ok(None),
                    None => {
                        let literal = match base.as_str() {
                            "Int" => Literal::Int(crate::ast::DecimalInt(0.into())),
                            "Bool" => Literal::Bool(true),
                            "Float" => Literal::from_float(0.0),
                            _ => unreachable!(),
                        };
                        tactic_term(TermNode::Literal {
                            literal: literal.into(),
                            ty: Type::builtin(&base),
                        })
                    }
                };
                return self.replace_transition(ctx, sketch, target, candidate);
            }
            _ => return Ok(None),
        }
        Ok(None)
    }
    /// Real explicit-script control flow: recompute focal judgments after
    /// every transition and check the original target independently.
    pub(super) fn explicit(
        &mut self,
        ctx: &TypingContext,
        goal: &Type,
        steps: &[String],
    ) -> Result<Option<Term>> {
        if steps.iter().any(|s| {
            !matches!(
                s.as_str(),
                "assumption"
                    | "apply?"
                    | "constructor"
                    | "inst"
                    | "choose_literal"
                    | "by_cases"
                    | "split"
            )
        }) {
            return Ok(None);
        }
        let root = Name::new("_root", self.fresh.fresh());
        let mut state = TacticSketch {
            term: Term::new(
                TermNode::Hole { name: root },
                Location::Synthesized {
                    reason: "explicit_tactics".into(),
                },
            ),
            goal: goal.clone(),
        };
        for step in steps {
            let holes = self.tactic_judgments(ctx, &state.term, &state.goal, true)?;
            let Some(name) = holes
                .keys()
                .min_by(|a, b| a.pretty().cmp(b.pretty()).then_with(|| a.id().cmp(b.id())))
            else {
                break;
            };
            let Some(next) = self.tactic_step(ctx, &state, name, step)? else {
                return Ok(None);
            };
            state = next;
        }
        if !self
            .tactic_judgments(ctx, &state.term, &state.goal, true)?
            .is_empty()
        {
            return Ok(None);
        }
        // A synthesis hole hidden from source partial judgments must never
        // be treated as a finished proof. This includes refinement arguments
        // and metrics; implicit Horn placeholders are not explicit goals.
        if !holes_with_budget(&state.term, &mut self.work)?.is_empty() {
            return Ok(None);
        }
        Ok(
            (self.feasible(ctx, &state) && self.validate(ctx, &state.term, goal))
                .then_some(state.term),
        )
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn partial_qtt_defers_missing_and_skips_erased_candidate() {
        let int = Type::builtin("Int");
        let x = Name::new("x", 101);
        let y = Name::new("y", 102);
        let h = Name::new("h", 103);
        let goal = Type::new(
            TypeNode::Abstraction {
                var_name: x.clone(),
                var_type: int.clone(),
                result: Type::new(
                    TypeNode::Abstraction {
                        var_name: y.clone(),
                        var_type: int.clone(),
                        result: int,
                        multiplicity: crate::multiplicity::Multiplicity::One,
                    },
                    default_location(),
                ),
                multiplicity: crate::multiplicity::Multiplicity::Zero,
            },
            default_location(),
        );
        let term = Term::new(
            TermNode::Abstraction {
                var_name: x.clone(),
                body: Term::new(
                    TermNode::Abstraction {
                        var_name: y.clone(),
                        body: Term::new(TermNode::Hole { name: h.clone() }, default_location()),
                    },
                    default_location(),
                ),
            },
            default_location(),
        );
        let ctx = TypingContext::new(vec![]);
        let sketch = TacticSketch { term, goal };
        assert!(tactic_feasible(&ctx, &sketch));
        let registry = ConstructorRegistry::default();
        let chosen = tactic_step(
            &ctx,
            &sketch,
            &h,
            "assumption",
            &mut FreshCounter::default(),
            &registry,
            1000,
        )
        .unwrap()
        .unwrap();
        assert_eq!(get_holes(&sketch.term).unwrap(), vec![h]);
        assert!(get_holes(&chosen.term).unwrap().is_empty());
        assert!(
            matches!(&*chosen.term.node,TermNode::Abstraction{body,..} if matches!(&*body.node,TermNode::Abstraction{body,..} if matches!(&*body.node,TermNode::Var{name} if name==&y)))
        );
    }
    #[test]
    fn focal_rewrites_keep_outer_annotation_and_do_not_replace_variable() {
        let target = Name::new("h", 1);
        let hole = Term::new(
            TermNode::Hole {
                name: target.clone(),
            },
            tactic_loc(),
        );
        let ty = Type::builtin("Int");
        let inner = Term::new(
            TermNode::Annotation {
                expr: hole,
                ty: ty.clone(),
            },
            default_location(),
        );
        let outer = Term::new(TermNode::Annotation { expr: inner, ty }, tactic_loc());
        let replaced = rewrite_focal(&outer, &target, Some(&variable(&target)), None).unwrap();
        assert!(
            matches!(&*replaced.node,TermNode::Annotation{expr,..} if matches!(&*expr.node,TermNode::Var{name} if name==&target))
        );
        let rewritten = rewrite_focal(&outer, &target, None, Some(&Type::builtin("Bool"))).unwrap();
        assert!(
            matches!(&*rewritten.node,TermNode::Annotation{expr,..} if matches!(&*expr.node,TermNode::Annotation{ty,..} if ty.source_eq(&Type::builtin("Bool"))))
        );
    }
}
