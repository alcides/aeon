//! Synthesis-local checked constructive refinement examples. A sampled witness
//! is not a label unless the separate relation solver proves uniqueness.
use crate::{
    ast::{Liquid, LiquidNode, Literal, Term, TermNode, Type, TypeNode, default_location},
    core_check::Checker,
    core_typing::TypingContext,
    core_value_substitute::substitution_in_type,
    decorators::{FunctionMetadata, GroundValue, IoExample},
    entailment::{entailment, entailment_context},
    inductives::ConstructorRegistry,
    kind::Kind,
    name::{FreshCounter, Name},
    property_sampling::PropertyCorpus,
    smt_solver::{RelationOptions, checked_refinement_relation, prepare_model_clauses},
    synthesis_examples::{AdaptedExamples, adapt_examples},
    vcs::Constraint,
    well_formed::wellformed,
};
use serde::Serialize;
use std::{
    collections::HashMap,
    time::{Duration, Instant},
};

#[derive(Debug, Serialize)]
#[serde(tag = "status", content = "reason", rename_all = "snake_case")]
pub enum ExampleError {
    Unsupported(String),
    NoCheckedExamples(String),
}
type Result<T> = std::result::Result<T, ExampleError>;
fn unsupported(e: impl std::fmt::Debug) -> ExampleError {
    ExampleError::Unsupported(format!("{e:?}"))
}
#[derive(Debug, Clone, Copy)]
pub struct ExampleOptions {
    pub max_examples: usize,
    pub budget_ms: u32,
    pub seed: u32,
    // Opt-in test only; never supplied by a production driver.
    #[cfg(feature = "parity-probe")]
    pub semantic_validation: bool,
}
impl Default for ExampleOptions {
    fn default() -> Self {
        Self {
            max_examples: 32,
            budget_ms: 2000,
            seed: 0,
            #[cfg(feature = "parity-probe")]
            semantic_validation: false,
        }
    }
}

impl ExampleOptions {
    fn solver_timeout(self) -> u32 {
        #[cfg(feature = "parity-probe")]
        if self.semantic_validation {
            return 2000;
        }
        200
    }
    fn solver_rlimit(self) -> Option<u32> {
        #[cfg(feature = "parity-probe")]
        if self.semantic_validation {
            return Some(1_000_000);
        }
        None
    }
}

#[derive(Serialize)]
pub struct RefinementExamples {
    pub io_params: Vec<Name>,
    pub refinement_examples: Vec<IoExample>,
    pub refinement_examples_unique: bool,
    pub refinement_examples_complete: bool,
    /// Diagnostic evidence: false uniqueness/coverage may be inconclusive,
    /// not a proven counterexample or a proven incomplete input set.
    pub sample_end: &'static str,
    pub uniqueness_unknown: usize,
    pub coverage_unknown: bool,
    pub rejected_rows: usize,
    pub reencoded_rows: usize,
    pub duplicate_inputs: usize,
    #[serde(skip)]
    targets: Vec<Type>,
    #[serde(skip)]
    prefix: TypingContext,
    #[serde(skip)]
    output: Type,
    #[serde(skip)]
    constructors: ExampleConstructors,
    #[serde(skip)]
    solver_timeout_ms: u32,
}
pub(crate) fn scalar_base(ty: &Type) -> Option<Type> {
    let base = ty.base();
    if matches!(&*base.node, TypeNode::Constructor { name, args, refinements }
        if name.id() == &0.into() && matches!(name.pretty(), "Int" | "Bool" | "Unit" | "String" | "Float")
        && args.is_empty() && refinements.is_empty())
    {
        Some(base)
    } else {
        None
    }
}
fn literal_term(value: &Literal, ty: &Type) -> Option<Term> {
    let base = scalar_base(ty)?;
    let TypeNode::Constructor { name, .. } = &*base.node else {
        return None;
    };
    let expected = match value {
        Literal::Int(_) => "Int",
        Literal::Bool(_) => "Bool",
        Literal::Unit => "Unit",
        Literal::String(_) => "String",
        Literal::Float(bits) if f64::from_bits(*bits).is_finite() => "Float",
        Literal::Float(_) => return None,
    };
    if name.pretty() != expected {
        return None;
    }
    Some(Term::new(
        TermNode::Literal {
            literal: value.clone().into(),
            ty: base,
        },
        default_location(),
    ))
}
/// Exact linked Rec declarations visible at the owner (source resolves
/// constructor tags by their textual name, but executable terms keep IDs).
pub(crate) type ExampleConstructors = HashMap<String, (Name, Type)>;

pub(crate) fn example_constructor(
    constructors: &ExampleConstructors,
    tag: &str,
    args: &[Type],
) -> std::result::Result<(Name, Type), String> {
    let (name, signature) = constructors
        .get(tag)
        .ok_or("missing constructor declaration")?;
    let mut current = signature.clone();
    for arg in args {
        let TypeNode::Polymorphism { name, body, .. } = &*current.node else {
            return Err("constructor type parameter mismatch".into());
        };
        current = crate::core_liquid::substitute_vartype(body, arg, name)
            .map_err(|e| format!("{e:?}"))?;
    }
    Ok((name.clone(), current))
}

fn ground_term(
    value: &GroundValue,
    ty: &Type,
    constructors: &ExampleConstructors,
    fresh: &mut FreshCounter,
    registry: &ConstructorRegistry,
    depth: usize,
) -> Option<Term> {
    if depth > 128 {
        return None;
    }
    if let GroundValue::Scalar(value) = value {
        return literal_term(value, ty);
    }
    let GroundValue::Constructor { tag, arguments } = value else {
        return None;
    };
    let base = ty.base();
    let TypeNode::Constructor {
        name,
        args,
        refinements,
    } = &*base.node
    else {
        return None;
    };
    if !refinements.is_empty() || !registry.constructor_order(name.pretty())?.contains(tag) {
        return None;
    }
    let (name, mut current) = example_constructor(constructors, tag, args).ok()?;
    let mut term = Term::new(TermNode::Var { name }, default_location());
    for arg in args {
        term = Term::new(
            TermNode::TypeApplication {
                body: term,
                ty: arg.clone(),
            },
            default_location(),
        );
    }
    for field in arguments {
        let TypeNode::Abstraction {
            var_name,
            var_type,
            result,
            ..
        } = &*current.node
        else {
            return None;
        };
        let arg = ground_term(field, var_type, constructors, fresh, registry, depth + 1)?;
        current = substitution_in_type(result, &arg, var_name, fresh, registry).ok()?;
        term = Term::new(TermNode::Application { fun: term, arg }, default_location());
    }
    // The full core type judgment checks the actual result and contracts.
    if matches!(
        *current.node,
        TypeNode::Abstraction { .. }
            | TypeNode::Polymorphism { .. }
            | TypeNode::RefinementPolymorphism { .. }
    ) {
        return None;
    }
    Some(term)
}
fn checked(
    ctx: &TypingContext,
    term: &Term,
    ty: &Type,
    fresh: &mut FreshCounter,
    registry: &ConstructorRegistry,
    timeout_ms: u32,
) -> bool {
    if !matches!(wellformed(ctx, ty, &Kind::Star, fresh), Ok(true)) {
        return false;
    }
    let mut checker = Checker::new(fresh, registry).with_native_entailment(timeout_ms);
    let Ok(goal) = checker.check(ctx, term, ty) else {
        return false;
    };
    entailment(ctx, goal, fresh, registry, timeout_ms).proved()
}
#[derive(Debug, Serialize)]
#[serde(tag = "status", rename_all = "snake_case")]
pub enum RelationMatch {
    Matched,
    Rejected,
    Inconclusive { reason: String },
    Timeout,
    ResourceLimit,
    Unsupported { reason: String },
}

impl RefinementExamples {
    pub fn matches(
        &self,
        outputs: &[GroundValue],
        fresh: &mut FreshCounter,
        registry: &ConstructorRegistry,
    ) -> bool {
        outputs.len() == self.targets.len()
            && outputs.iter().zip(&self.targets).all(|(out, ty)| {
                ground_term(out, &self.output, &self.constructors, fresh, registry, 0).is_some_and(
                    |term| {
                        checked(
                            &self.prefix,
                            &term,
                            ty,
                            fresh,
                            registry,
                            self.solver_timeout_ms,
                        )
                    },
                )
            })
    }
    /// The same ground judgment as matches(), but retain solver uncertainty
    /// and a caller's actual search deadline. Never count an unknown as a
    /// match or a proven counterexample.
    pub fn match_outputs_until(
        &self,
        outputs: &[GroundValue],
        fresh: &mut FreshCounter,
        registry: &ConstructorRegistry,
        deadline: Instant,
    ) -> RelationMatch {
        use crate::{core_check::CheckError, core_typing::TypingError, smt_solver::Verdict};
        if outputs.len() != self.targets.len() {
            return RelationMatch::Rejected;
        }
        for (out, ty) in outputs.iter().zip(&self.targets) {
            let Some(remaining) = deadline.checked_duration_since(Instant::now()) else {
                return RelationMatch::Timeout;
            };
            let ms = remaining
                .as_millis()
                .clamp(1, self.solver_timeout_ms.max(1).into()) as u32;
            let Some(term) = ground_term(out, &self.output, &self.constructors, fresh, registry, 0)
            else {
                // Source match refuses non-reconstructable ground values.
                // Keep this separate from a disproved refinement obligation.
                return RelationMatch::Unsupported {
                    reason: "cannot reconstruct typed output".into(),
                };
            };
            match wellformed(&self.prefix, ty, &Kind::Star, fresh) {
                Ok(true) => {}
                Ok(false) => return RelationMatch::Rejected,
                Err(TypingError::ResourceLimit) => return RelationMatch::ResourceLimit,
                Err(e) => {
                    return RelationMatch::Unsupported {
                        reason: format!("{e:?}"),
                    };
                }
            }
            let mut checker = Checker::new(fresh, registry).with_native_entailment(ms);
            let goal = checker.check(&self.prefix, &term, ty);
            if let Some(v) = checker
                .auxiliary_results()
                .iter()
                .find(|v| matches!(v, Verdict::Unknown { .. } | Verdict::Unsupported { .. }))
            {
                return RelationMatch::Inconclusive {
                    reason: format!("{v:?}"),
                };
            }
            let goal = match goal {
                Ok(goal) => goal,
                Err(CheckError::Typing(TypingError::ResourceLimit)) => {
                    return RelationMatch::ResourceLimit;
                }
                Err(CheckError::Deferred(reason)) => {
                    return RelationMatch::Unsupported {
                        reason: reason.into(),
                    };
                }
                Err(_) => return RelationMatch::Rejected,
            };
            let verdict = entailment(&self.prefix, goal, fresh, registry, ms);
            if Instant::now() >= deadline {
                return RelationMatch::Timeout;
            }
            match verdict {
                Verdict::Valid => {}
                Verdict::Invalid { .. } => return RelationMatch::Rejected,
                Verdict::Unknown { reason } => return RelationMatch::Inconclusive { reason },
                Verdict::Unsupported { reason } => return RelationMatch::Unsupported { reason },
            }
        }
        RelationMatch::Matched
    }
    pub fn apply_metadata(&self, entry: &mut FunctionMetadata) {
        entry.io_params = Some(self.io_params.clone());
        if self.refinement_examples_unique {
            entry.io_examples = Some(self.refinement_examples.clone());
            entry.constructor_io_examples = Some(self.refinement_examples.clone());
            let numeric = self
                .refinement_examples
                .iter()
                .map(|(ins, out)| {
                    ins.iter()
                        .chain(std::iter::once(out))
                        .map(|v| match v {
                            GroundValue::Scalar(v @ (Literal::Int(_) | Literal::Float(_))) => {
                                Some(v.clone())
                            }
                            _ => None,
                        })
                        .collect::<Option<Vec<_>>>()
                })
                .collect::<Option<Vec<_>>>();
            if numeric.is_some() {
                entry.training_data = numeric;
            }
        }
    }
}

pub fn derive_refinement_examples(
    ctx: &TypingContext,
    program: &Term,
    owner: &Name,
    hole: Option<&Name>,
    options: ExampleOptions,
    fresh: &mut FreshCounter,
    registry: &ConstructorRegistry,
) -> Result<RefinementExamples> {
    let started = Instant::now();
    let mut prefix = ctx.snapshot();
    let mut constructors = ExampleConstructors::new();
    let mut target = program;
    let (mut declared, mut body) = loop {
        match &*target.node {
            TermNode::Rec {
                var_name,
                var_type,
                var_value,
                body,
                ..
            } => {
                constructors.insert(
                    var_name.pretty().to_owned(),
                    (var_name.clone(), var_type.clone()),
                );
                if var_name == owner {
                    break (var_type.clone(), var_value);
                }
                prefix = prefix.with_var(var_name.clone(), var_type.clone());
                target = body;
            }
            TermNode::Let { var_name, body, .. } if var_name != owner => target = body,
            _ => {
                return Err(ExampleError::Unsupported(
                    "Example generation requires a top-level function".into(),
                ));
            }
        }
    };
    let mut params = Vec::new();
    while let (
        TypeNode::Abstraction {
            var_name: binder,
            var_type,
            result,
            ..
        },
        TermNode::Abstraction {
            var_name,
            body: next,
        },
    ) = (&*declared.node, &*body.node)
    {
        params.push((var_name.clone(), var_type.clone()));
        let var = Term::new(
            TermNode::Var {
                name: var_name.clone(),
            },
            default_location(),
        );
        declared =
            substitution_in_type(result, &var, binder, fresh, registry).map_err(unsupported)?;
        body = next;
    }
    while let TermNode::Let { body: next, .. }
    | TermNode::Rec { body: next, .. }
    | TermNode::Annotation { expr: next, .. } = &*body.node
    {
        body = next;
    }
    if !matches!(&*body.node, TermNode::Hole { name } if hole.is_none_or(|h| h == name)) {
        return Err(ExampleError::Unsupported(
            "Automatic examples require a hole in the function's result position".into(),
        ));
    }
    if !matches!(&*declared.node, TypeNode::Refined { refinement, .. }
        if !matches!(*refinement.node, LiquidNode::Literal { literal: Literal::Bool(true) }))
    {
        return Err(ExampleError::Unsupported(format!(
            "{} needs an output refinement to derive examples",
            owner.pretty()
        )));
    }
    for ty in params
        .iter()
        .map(|(_, ty)| ty)
        .chain(std::iter::once(&declared))
    {
        if scalar_base(ty).is_none()
            && !matches!(&*ty.base().node, TypeNode::Constructor { name, refinements, .. }
            if refinements.is_empty() && registry.constructor_order(name.pretty()).is_some())
        {
            return Err(ExampleError::Unsupported(format!(
                "Cannot sample opaque or unsupported type {ty}"
            )));
        }
    }
    let mut sample_ctx = prefix.snapshot();
    for (name, ty) in &params {
        sample_ctx = sample_ctx.with_var(name.clone(), ty.clone());
    }
    let result_name = Name::new("example_result", fresh.fresh());
    sample_ctx = sample_ctx.with_var(result_name.clone(), declared.clone());
    let goal = Constraint::liquid(Liquid::literal(Literal::Bool(false)), None);
    let vc = entailment_context(&sample_ctx, goal, fresh, registry).map_err(unsupported)?;
    let solver_timeout_ms = options.solver_timeout();
    let clauses =
        prepare_model_clauses(&vc, fresh, registry, solver_timeout_ms).map_err(unsupported)?;
    let mut bindings = params.clone();
    bindings.push((result_name, declared.clone()));
    let mut targets = Vec::new();
    let mut checked_targets = std::collections::HashMap::new();
    let relation = checked_refinement_relation(
        &clauses,
        &bindings,
        &constructors,
        registry,
        RelationOptions {
            max_rows: options.max_examples,
            budget: Duration::from_millis(options.budget_ms.into()),
            started,
            seed: options.seed,
            timeout_ms: solver_timeout_ms,
            rlimit: options.solver_rlimit(),
        },
        |row| {
            let mut specialised = declared.clone();
            let mut selected: Vec<(Name, Term)> = vec![];
            for ((name, ty), value) in params.iter().zip(row) {
                let mut ty = ty.clone();
                for (previous, arg) in &selected {
                    ty = substitution_in_type(&ty, arg, previous, fresh, registry)
                        .map_err(|e| format!("{e:?}"))?;
                }
                let Some(arg) = ground_term(value, &ty, &constructors, fresh, registry, 0) else {
                    return Ok(false);
                };
                if !checked(&prefix, &arg, &ty, fresh, registry, solver_timeout_ms) {
                    return Ok(false);
                }
                specialised = substitution_in_type(&specialised, &arg, name, fresh, registry)
                    .map_err(|e| format!("{e:?}"))?;
                selected.push((name.clone(), arg));
            }
            let Some(arg) = ground_term(
                &row[params.len()],
                &declared,
                &constructors,
                fresh,
                registry,
                0,
            ) else {
                return Ok(false);
            };
            if !checked(
                &prefix,
                &arg,
                &specialised,
                fresh,
                registry,
                solver_timeout_ms,
            ) {
                return Ok(false);
            }
            checked_targets.insert(row.to_vec(), specialised);
            Ok(true)
        },
    )
    .map_err(unsupported)?;
    if relation.rows.is_empty() {
        return Err(ExampleError::NoCheckedExamples(format!(
            "No checked refinement examples for {} within the generation budget (sample_end={}, rejected_rows={})",
            owner.pretty(),
            relation.sample_end,
            relation.rejected_rows,
        )));
    }
    let mut rows = Vec::new();
    for row in relation.rows {
        targets.push(
            checked_targets
                .remove(&row)
                .ok_or_else(|| unsupported("missing independently checked target"))?,
        );
        rows.push((row[..params.len()].to_vec(), row[params.len()].clone()));
    }
    Ok(RefinementExamples {
        io_params: params.into_iter().map(|(name, _)| name).collect(),
        refinement_examples: rows,
        refinement_examples_unique: relation.unique,
        refinement_examples_complete: relation.complete,
        sample_end: relation.sample_end,
        uniqueness_unknown: relation.uniqueness_unknown,
        coverage_unknown: relation.coverage_unknown,
        rejected_rows: relation.rejected_rows,
        reencoded_rows: relation.reencoded_rows,
        duplicate_inputs: relation.duplicate_inputs,
        targets,
        prefix,
        output: declared,
        constructors,
        solver_timeout_ms,
    })
}

#[derive(Serialize)]
pub struct OwnerExamples {
    pub adapted: AdaptedExamples,
    pub derived: Option<RefinementExamples>,
}
pub struct OwnerExampleRequest<'a> {
    pub context: &'a TypingContext,
    pub program: &'a Term,
    pub owner: &'a Name,
    pub hole: Option<&'a Name>,
    pub entry: &'a FunctionMetadata,
    pub corpora: &'a [PropertyCorpus],
    pub requires_examples: bool,
    pub options: ExampleOptions,
}
pub fn adapt_owner_examples(
    request: OwnerExampleRequest<'_>,
    fresh: &mut FreshCounter,
    registry: &ConstructorRegistry,
) -> Result<OwnerExamples> {
    let started = Instant::now();
    let mut adapted = adapt_examples(
        request.program,
        request.owner,
        request.entry,
        request.corpora,
        registry,
        request.options.budget_ms,
    )
    .map_err(unsupported)?;
    let m = &mut adapted.metadata;
    let mut derived = None;
    if request.requires_examples
        && m.training_data.as_ref().is_none_or(Vec::is_empty)
        && m.io_examples.as_ref().is_none_or(Vec::is_empty)
        && m.constructor_io_examples.as_ref().is_none_or(Vec::is_empty)
        && m.tactic_scripts.as_ref().is_none_or(Vec::is_empty)
    {
        let mut options = request.options;
        options.budget_ms = options
            .budget_ms
            .saturating_sub(started.elapsed().as_millis().min(u32::MAX.into()) as u32);
        let examples = derive_refinement_examples(request.context, request.program, request.owner,
            request.hole, options, fresh, registry).map_err(|e| match e {
                ExampleError::Unsupported(reason) => ExampleError::Unsupported(format!("{} needs usable @example/CSV rows, a property equality, or an output refinement: {reason}", request.owner.pretty())),
                e => e,
            })?;
        examples.apply_metadata(m);
        derived = Some(examples);
    }
    Ok(OwnerExamples { adapted, derived })
}
