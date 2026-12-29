//! Compile-time execution of closed refinements using the native interpreter.
//! Calls must be prechecked by the compilation driver before entering this pass.
//! No open-hole prompting, host Python evaluation, or proof from an unavailable
//! runtime. Unexecutable subexpressions remain as source terms.
use crate::{
    ast::{CoreValue, Term, TermNode, default_location},
    inductives::ConstructorRegistry,
    lowering::{LowerError, Lowerer},
    name::{FreshCounter, Name},
    runtime::{Evaluator, PRELUDE_NAMES, RuntimeError},
    surface_ast::{STerm, STermNode, SType, STypeNode},
};
use std::{
    collections::{HashMap, HashSet},
    sync::Arc,
};

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum FoldError {
    OpenHole,
    ResourceLimit,
}
type Result<T> = std::result::Result<T, FoldError>;

fn children(t: &STerm, refinement_argument: bool) -> Vec<&STerm> {
    use STermNode::*;
    match &*t.node {
        SApplication { fun, arg } => vec![fun, arg],
        SAbstraction { body, .. }
        | STypeAbstraction { body, .. }
        | SRefinementAbstraction { body, .. }
        | STypeApplication { body, .. } => vec![body],
        SRefinementApplication { body, refinement } => {
            if refinement_argument {
                vec![body, refinement]
            } else {
                vec![body]
            }
        }
        SAnnotation { expr, .. } => vec![expr],
        SLet {
            var_value, body, ..
        } => var_value.iter().chain(std::iter::once(body)).collect(),
        SRec {
            var_value, body, ..
        } => vec![var_value, body],
        SIf {
            cond,
            then,
            otherwise,
        } => vec![cond, then, otherwise],
        _ => vec![],
    }
}
pub fn has_user_hole(t: &STerm) -> Result<bool> {
    let mut pending = vec![t];
    let mut seen = HashSet::new();
    while let Some(t) = pending.pop() {
        if !seen.insert(Arc::as_ptr(&t.node)) {
            continue;
        }
        if seen.len() > 200_000 {
            return Err(FoldError::ResourceLimit);
        }
        if matches!(&*t.node,STermNode::SHole{name} if name.pretty()!="main") {
            return Ok(true);
        }
        pending.extend(children(t, true));
    }
    Ok(false)
}
const ALL_OPS: &[&str] = &[
    "+", "*", "-", "/", "%", "<", ">", "<=", ">=", "&&", "||", "==", "!=",
];

#[derive(Default)]
struct FreeVars {
    cache: HashMap<usize, (STerm, HashSet<Name>)>,
}
impl FreeVars {
    fn get(&mut self, t: &STerm, depth: usize) -> Result<HashSet<Name>> {
        if depth > 512 || self.cache.len() > 200_000 {
            return Err(FoldError::ResourceLimit);
        }
        let key = Arc::as_ptr(&t.node) as usize;
        if let Some((_, v)) = self.cache.get(&key) {
            return Ok(v.clone());
        }
        use STermNode::*;
        let mut names = HashSet::new();
        match &*t.node {
            SVar { name } if !ALL_OPS.contains(&name.pretty()) => {
                names.insert(name.clone());
            }
            SLet {
                var_name,
                var_value,
                body,
                ..
            } => {
                names = self.get(body, depth + 1)?;
                names.remove(var_name);
                if let Some(v) = var_value {
                    names.extend(self.get(v, depth + 1)?);
                }
            }
            _ => {
                for child in children(t, false) {
                    names.extend(self.get(child, depth + 1)?);
                }
                match &*t.node {
                    SRec { var_name, .. } | SAbstraction { var_name, .. } => {
                        names.remove(var_name);
                    }
                    SRefinementAbstraction { name, .. } => {
                        names.remove(name);
                    }
                    _ => {}
                }
            }
        }
        self.cache.insert(key, (t.clone(), names.clone()));
        Ok(names)
    }
}
pub fn free_vars(t: &STerm) -> Result<HashSet<Name>> {
    FreeVars::default().get(t, 0)
}

#[derive(Clone, Copy)]
enum Mode<'a> {
    Erase,
    Fold,
    Reduce(&'a Name),
}

#[derive(Debug)]
pub struct FoldReport {
    pub term: STerm,
    pub output: String,
    /// Explicit incompleteness, not successful execution. In particular
    /// unknown foreign code is not replaced by a fabricated boolean.
    pub deferred: Vec<String>,
}

/// A fold may have emitted real local output before failing later. Keep
/// those observed effects without treating a failed fold as success.
#[derive(Debug)]
pub struct FoldFailure {
    pub error: FoldError,
    pub output: String,
}
pub struct Folder<'a> {
    original: &'a STerm,
    deps: &'a [Term],
    registry: &'a ConstructorRegistry,
    fresh: &'a mut FreshCounter,
    available: HashSet<Name>,
    free: FreeVars,
    erased_types: HashMap<(usize, crate::location::Location), (SType, SType)>,
    erased_terms: HashMap<(usize, crate::location::Location), (STerm, STerm)>,
    spine: Option<std::result::Result<Term, LowerError>>,
    work: usize,
    output: String,
    deferred: Vec<String>,
}
impl<'a> Folder<'a> {
    pub fn new(
        original: &'a STerm,
        deps: &'a [Term],
        registry: &'a ConstructorRegistry,
        fresh: &'a mut FreshCounter,
    ) -> Self {
        let mut available = PRELUDE_NAMES
            .iter()
            .map(|n| Name::new(n, 0))
            .collect::<HashSet<_>>();
        let mut t = original;
        while let STermNode::SRec { var_name, body, .. } = &*t.node {
            available.insert(var_name.clone());
            t = body;
        }
        for dep in deps {
            let mut t = dep;
            while let TermNode::Rec { var_name, body, .. } = &*t.node {
                available.insert(var_name.clone());
                t = body;
            }
        }
        Self {
            original,
            deps,
            registry,
            fresh,
            available,
            free: FreeVars::default(),
            erased_types: HashMap::new(),
            erased_terms: HashMap::new(),
            spine: None,
            work: 1_000_000,
            output: String::new(),
            deferred: vec![],
        }
    }
    pub fn run(self) -> Result<FoldReport> {
        self.run_observed().map_err(|e| e.error)
    }
    pub fn run_observed(mut self) -> std::result::Result<FoldReport, FoldFailure> {
        let term = match has_user_hole(self.original) {
            Ok(false) => self.term(self.original, Mode::Fold, 0),
            Ok(true) => Err(FoldError::OpenHole),
            Err(e) => Err(e),
        };
        match term {
            Ok(term) => Ok(FoldReport {
                term,
                output: self.output,
                deferred: self.deferred,
            }),
            Err(error) => Err(FoldFailure {
                error,
                output: self.output,
            }),
        }
    }
    fn tick(&mut self, depth: usize) -> Result<()> {
        self.work = self.work.checked_sub(1).ok_or(FoldError::ResourceLimit)?;
        if depth > 512 {
            return Err(FoldError::ResourceLimit);
        }
        Ok(())
    }
    fn ty(&mut self, t: &SType, mode: Mode<'_>, depth: usize) -> Result<SType> {
        self.tick(depth)?;
        let key = (Arc::as_ptr(&t.node) as usize, t.loc.clone());
        if matches!(mode, Mode::Erase)
            && let Some((_, v)) = self.erased_types.get(&key)
        {
            return Ok(v.clone());
        }
        use STypeNode::*;
        let erase = matches!(mode, Mode::Erase);
        let v = match &*t.node {
            SRefinedType { ty, .. } if erase => self.ty(ty, mode, depth + 1)?,
            SRefinedType {
                name,
                ty,
                refinement,
            } => {
                let refinement = self.refinement(refinement, name, depth + 1)?;
                SType::new(
                    SRefinedType {
                        name: name.clone(),
                        ty: self.ty(ty, mode, depth + 1)?,
                        refinement,
                    },
                    t.loc.clone(),
                )
            }
            SAbstractionType {
                var_name,
                var_type,
                ty,
                multiplicity,
                is_instance,
            } => SType::new(
                SAbstractionType {
                    var_name: var_name.clone(),
                    var_type: self.ty(var_type, mode, depth + 1)?,
                    ty: self.ty(ty, mode, depth + 1)?,
                    multiplicity: *multiplicity,
                    is_instance: *is_instance,
                },
                t.loc.clone(),
            ),
            STypePolymorphism { name, kind, body } => SType::new(
                STypePolymorphism {
                    name: name.clone(),
                    kind: kind.clone(),
                    body: self.ty(body, mode, depth + 1)?,
                },
                t.loc.clone(),
            ),
            SRefinementPolymorphism { name, sort, body } => SType::new(
                SRefinementPolymorphism {
                    name: name.clone(),
                    sort: self.ty(sort, mode, depth + 1)?,
                    body: self.ty(body, mode, depth + 1)?,
                },
                t.loc.clone(),
            ),
            STypeConstructor {
                name,
                args,
                refinements,
            } => SType::new(
                STypeConstructor {
                    name: name.clone(),
                    args: args
                        .iter()
                        .map(|a| self.ty(a, mode, depth + 1))
                        .collect::<Result<_>>()?,
                    refinements: if erase { vec![] } else { refinements.clone() },
                },
                t.loc.clone(),
            ),
            _ => t.clone(),
        };
        if erase {
            self.erased_types.insert(key, (t.clone(), v.clone()));
        }
        Ok(v)
    }
    fn term(&mut self, t: &STerm, mode: Mode<'_>, depth: usize) -> Result<STerm> {
        self.tick(depth)?;
        let key = (Arc::as_ptr(&t.node) as usize, t.loc.clone());
        let erase = matches!(mode, Mode::Erase);
        let reduce = matches!(mode, Mode::Reduce(_));
        if erase && let Some((_, v)) = self.erased_terms.get(&key) {
            return Ok(v.clone());
        }
        use STermNode::*;
        let node = match &*t.node {
            SApplication { fun, arg } => SApplication {
                fun: self.term(fun, mode, depth + 1)?,
                arg: self.term(arg, mode, depth + 1)?,
            },
            SAbstraction { var_name, body } => SAbstraction {
                var_name: var_name.clone(),
                body: self.term(body, mode, depth + 1)?,
            },
            SIf {
                cond,
                then,
                otherwise,
            } => SIf {
                cond: self.term(cond, mode, depth + 1)?,
                then: self.term(then, mode, depth + 1)?,
                otherwise: self.term(otherwise, mode, depth + 1)?,
            },
            SAnnotation { expr, ty } => SAnnotation {
                expr: self.term(expr, mode, depth + 1)?,
                ty: if reduce {
                    ty.clone()
                } else {
                    self.ty(ty, mode, depth + 1)?
                },
            },
            STypeApplication { body, ty } => STypeApplication {
                body: self.term(body, mode, depth + 1)?,
                ty: if reduce {
                    ty.clone()
                } else {
                    self.ty(ty, mode, depth + 1)?
                },
            },
            SRefinementApplication { body, refinement } => SRefinementApplication {
                body: self.term(body, mode, depth + 1)?,
                refinement: self.term(refinement, mode, depth + 1)?,
            },
            SLet { .. } | SRec { .. } if reduce => return Ok(t.clone()),
            SLet {
                var_name,
                var_value,
                body,
                multiplicity,
            } => SLet {
                var_name: var_name.clone(),
                var_value: var_value
                    .as_ref()
                    .map(|v| self.term(v, mode, depth + 1))
                    .transpose()?,
                body: self.term(body, mode, depth + 1)?,
                multiplicity: *multiplicity,
            },
            SRec {
                var_name,
                var_type,
                var_value,
                body,
                decreasing_by,
                multiplicity,
                mutual_group_id,
                companions,
            } => SRec {
                var_name: var_name.clone(),
                var_type: self.ty(var_type, mode, depth + 1)?,
                var_value: self.term(var_value, mode, depth + 1)?,
                body: self.term(body, mode, depth + 1)?,
                decreasing_by: if erase {
                    decreasing_by
                        .iter()
                        .map(|m| self.term(m, mode, depth + 1))
                        .collect::<Result<_>>()?
                } else {
                    decreasing_by.clone()
                },
                multiplicity: *multiplicity,
                mutual_group_id: mutual_group_id.clone(),
                companions: companions.clone(),
            },
            SLiteral { value, ty } if erase => SLiteral {
                value: value.clone(),
                ty: self.ty(ty, mode, depth + 1)?,
            },
            STypeAbstraction { name, kind, body } if erase => STypeAbstraction {
                name: name.clone(),
                kind: kind.clone(),
                body: self.term(body, mode, depth + 1)?,
            },
            SRefinementAbstraction { name, sort, body } if erase => SRefinementAbstraction {
                name: name.clone(),
                sort: self.ty(sort, mode, depth + 1)?,
                body: self.term(body, mode, depth + 1)?,
            },
            // The source folding traversal does not enter the two abstraction
            // wrappers. Reduction may still attempt to execute a closed one.
            _ => {
                return if let Mode::Reduce(binder) = mode {
                    Ok(self
                        .try_execute(t, binder, false, depth + 1)?
                        .unwrap_or_else(|| t.clone()))
                } else {
                    Ok(t.clone())
                };
            }
        };
        let v = STerm::new(node, t.loc.clone());
        if erase {
            self.erased_terms.insert(key, (t.clone(), v.clone()));
        }
        if let Mode::Reduce(binder) = mode {
            Ok(self.try_execute(&v, binder, false, depth + 1)?.unwrap_or(v))
        } else {
            Ok(v)
        }
    }
    fn refinement(&mut self, t: &STerm, binder: &Name, depth: usize) -> Result<STerm> {
        if let Some(v) = self.try_execute(t, binder, true, depth + 1)? {
            return Ok(v);
        }
        self.term(t, Mode::Reduce(binder), depth + 1)
    }
    fn prepare_spine(&mut self) -> Result<()> {
        if self.spine.is_some() {
            return Ok(());
        }
        let erased = self.term(self.original, Mode::Erase, 0)?;
        let dummy = Term::new(
            TermNode::Literal {
                literal: CoreValue::Unit,
                ty: crate::ast::Type::builtin("Unit"),
            },
            default_location(),
        );
        let mut bindings = vec![];
        let mut t = &erased;
        let mut l = Lowerer::new(self.fresh, self.registry);
        let result = (|| {
            while let STermNode::SRec {
                var_name,
                var_type,
                var_value,
                body,
                decreasing_by,
                multiplicity,
                mutual_group_id,
                ..
            } = &*t.node
            {
                let binding = Term::new(
                    TermNode::Rec {
                        var_name: var_name.clone(),
                        var_type: l.type_to_core(var_type, &[])?,
                        var_value: l.lower_to_core(var_value)?,
                        body: dummy.clone(),
                        decreasing_by: decreasing_by
                            .iter()
                            .map(|m| l.lower_to_core(m))
                            .collect::<std::result::Result<_, _>>()?,
                        multiplicity: *multiplicity,
                        mutual_group_id: mutual_group_id.clone(),
                        companions: vec![],
                    },
                    t.loc.clone(),
                );
                bindings.push(binding);
                t = body;
            }
            Ok(graft_bindings(&bindings, dummy))
        })();
        self.spine = Some(result);
        Ok(())
    }
    fn try_execute(
        &mut self,
        t: &STerm,
        binder: &Name,
        bool_only: bool,
        depth: usize,
    ) -> Result<Option<STerm>> {
        self.tick(depth)?;
        let free = self.free.get(t, 0)?;
        if free.iter().any(|n| n.pretty() == binder.pretty()) || !free.is_subset(&self.available) {
            return Ok(None);
        }
        let erased = self.term(t, Mode::Erase, 0)?;
        let mut core = match Lowerer::new(self.fresh, self.registry).lower_to_core(&erased) {
            Ok(t) => t,
            Err(LowerError::ResourceLimit) => return Err(FoldError::ResourceLimit),
            Err(_) => return Ok(None),
        };
        if !free.is_empty() {
            if matches!(&*self.original.node, STermNode::SRec { .. }) {
                self.prepare_spine()?;
                match self.spine.as_ref().expect("prepared spine") {
                    Ok(spine) => core = graft(spine, core),
                    Err(LowerError::ResourceLimit) => return Err(FoldError::ResourceLimit),
                    Err(_) => return Ok(None),
                }
            } else {
                for dep in self.deps.iter().rev() {
                    core = graft(dep, core);
                }
            }
        }
        let mut eval = Evaluator::new(self.registry);
        let result = eval.evaluate(&core);
        if self.output.len().saturating_add(eval.output.len()) > 1_000_000 {
            return Err(FoldError::ResourceLimit);
        }
        self.output.push_str(&eval.output);
        let v = match result {
            Ok(v) => v,
            Err(RuntimeError::UnsupportedNative(reason)) => {
                if !self.deferred.contains(&reason) {
                    self.deferred.push(reason);
                }
                return Ok(None);
            }
            Err(RuntimeError::ResourceLimit) => return Err(FoldError::ResourceLimit),
            Err(_) => return Ok(None),
        };
        let Some(scalar) = v.scalar() else {
            return Ok(None);
        };
        let Some(value) = scalar.scalar() else {
            return Ok(None);
        };
        let ty = match &value {
            crate::ast::Literal::Bool(_) => "Bool",
            _ if bool_only => return Ok(None),
            crate::ast::Literal::Int(_) => "Int",
            crate::ast::Literal::Float(_) => "Float",
            crate::ast::Literal::String(_) => "String",
            _ => return Ok(None),
        };
        Ok(Some(STerm::literal(value, ty, default_location())))
    }
}
fn graft_bindings(bindings: &[Term], mut inner: Term) -> Term {
    for binding in bindings.iter().rev() {
        let TermNode::Rec {
            var_name,
            var_type,
            var_value,
            decreasing_by,
            multiplicity,
            mutual_group_id,
            companions,
            ..
        } = &*binding.node
        else {
            continue;
        };
        inner = Term::new(
            TermNode::Rec {
                var_name: var_name.clone(),
                var_type: var_type.clone(),
                var_value: var_value.clone(),
                body: inner,
                decreasing_by: decreasing_by.clone(),
                multiplicity: *multiplicity,
                mutual_group_id: mutual_group_id.clone(),
                companions: companions.clone(),
            },
            binding.loc.clone(),
        );
    }
    inner
}
fn graft(outer: &Term, inner: Term) -> Term {
    let mut bindings = vec![];
    let mut t = outer;
    while let TermNode::Rec { body, .. } = &*t.node {
        bindings.push(t.clone());
        t = body;
    }
    graft_bindings(&bindings, inner)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        ast::Literal,
        surface_ast::{STerm, STermNode, SType, STypeNode},
    };
    fn int(n: i32) -> STerm {
        STerm::literal(
            Literal::Int(crate::ast::DecimalInt(n.into())),
            "Int",
            default_location(),
        )
    }
    fn var(n: &str, id: i32) -> STerm {
        STerm::var(Name::new(n, id), default_location())
    }
    fn app(fun: STerm, arg: STerm) -> STerm {
        STerm::synthetic(STermNode::SApplication { fun, arg })
    }
    fn bin(op: &str, x: STerm, y: STerm) -> STerm {
        app(app(var(op, 0), x), y)
    }
    fn annotation(refinement: STerm) -> STerm {
        STerm::synthetic(STermNode::SAnnotation {
            expr: int(0),
            ty: SType::refined(Name::new("x", 2), SType::builtin("Int"), refinement),
        })
    }
    fn predicate(t: &STerm) -> &STerm {
        let STermNode::SAnnotation { ty, .. } = &*t.node else {
            panic!("annotation")
        };
        let STypeNode::SRefinedType { refinement, .. } = &*ty.node else {
            panic!("refined")
        };
        refinement
    }
    #[test]
    fn actual_closed_boolean_and_partial_fold() {
        let reg = ConstructorRegistry::default();
        let mut fresh = FreshCounter::default();
        let t = annotation(bin(">", bin("+", int(1), int(2)), int(0)));
        let r = Folder::new(&t, &[], &reg, &mut fresh).run().unwrap();
        assert!(matches!(
            &*predicate(&r.term).node,
            STermNode::SLiteral {
                value: Literal::Bool(true),
                ..
            }
        ));
        let t = annotation(bin(">", var("x", 2), bin("+", int(1), int(2))));
        let r = Folder::new(&t, &[], &reg, &mut fresh).run().unwrap();
        let STermNode::SApplication { arg, .. } = &*predicate(&r.term).node else {
            panic!("partial")
        };
        assert_eq!(arg, &int(3));
    }
    #[test]
    fn unported_native_is_not_a_proof_and_holes_are_rejected() {
        let reg = ConstructorRegistry::default();
        let mut fresh = FreshCounter::default();
        let t = annotation(app(
            var("native", 0),
            STerm::literal(
                Literal::String("bool(1)".into()),
                "String",
                default_location(),
            ),
        ));
        let r = Folder::new(&t, &[], &reg, &mut fresh).run().unwrap();
        assert_eq!(r.deferred, vec!["bool(1)"]);
        assert!(matches!(
            &*predicate(&r.term).node,
            STermNode::SApplication { .. }
        ));
        let t = STerm::synthetic(STermNode::SHole {
            name: Name::new("unfinished", 0),
        });
        assert!(matches!(
            Folder::new(&t, &[], &reg, &mut fresh).run(),
            Err(FoldError::OpenHole)
        ));
    }
}
