//! Whole-program Contata acceptance for a proposed group assignment.
//! Unlike per-member fitness, this deliberately checks *every* source
//! example and property, including properties not referencing the group.
use crate::{
    ast::{Term, TermNode, Type, TypeNode, default_location},
    core_typing::TypingContext,
    decorators::Metadata,
    inductives::ConstructorRegistry,
    name::{FreshCounter, Name},
    property_sampling::{PropertyPlan, prepare_all},
    runtime::{Evaluator, RuntimeError, RuntimeValue},
    synthesis_assessment::verification_observation,
    verification_driver::{CheckOptions, CheckedCore},
};
use serde::Serialize;
use std::{
    collections::HashMap,
    time::{Duration, Instant},
};

const MAX_DEFINITIONS: usize = 512;
const MAX_EXAMPLES: usize = 16_384;
const SOURCE_TRIAL_TIMEOUT: Duration = Duration::from_secs(5);

#[derive(Debug, PartialEq, Eq, Serialize)]
#[serde(tag = "status", rename_all = "snake_case")]
pub enum JointEnd {
    Accepted,
    TypeRejected,
    ExampleRejected,
    PropertyRejected,
    Unverified,
    Unsupported { reason: String },
    ResourceLimit,
    Timeout,
}
#[derive(Debug, PartialEq, Eq, Serialize)]
#[serde(tag = "status", rename_all = "snake_case")]
pub enum CheckTrial {
    Passed,
    False,
    NonBoolean,
    MissingExample,
    Error { category: String },
}
#[derive(Debug, Serialize)]
pub struct ExampleCheck {
    pub owner: Name,
    pub index: usize,
    pub outcome: CheckTrial,
}
#[derive(Debug, Serialize)]
pub struct PropertyCheck {
    pub name: Name,
    pub trials: Vec<CheckTrial>,
}
#[derive(Debug, Serialize)]
pub struct JointReport {
    pub end: JointEnd,
    pub examples: Vec<ExampleCheck>,
    pub properties: Vec<PropertyCheck>,
    /// Source's explicitly skipped (polymorphic or non-Bool) properties.
    /// These are not silently reported as executed or proved.
    pub skipped_properties: Vec<Name>,
}
impl JointReport {
    pub fn accepted(&self) -> bool {
        self.end == JointEnd::Accepted
    }
    pub fn conclusive(&self) -> bool {
        matches!(
            self.end,
            JointEnd::Accepted
                | JointEnd::TypeRejected
                | JointEnd::ExampleRejected
                | JointEnd::PropertyRejected
        )
    }
}
type Result<T> = std::result::Result<T, JointEnd>;

/// The source runner walks Rec, Let and Annotation, but only Rec names
/// are top-level definitions for metadata lookup. Last textual binding wins
/// for examples. Keep exact identities in the actual executable core.
struct ProgramSpine<'a> {
    bindings: Vec<&'a Term>,
    definitions: HashMap<&'a str, &'a Name>,
}
impl<'a> ProgramSpine<'a> {
    fn new(mut term: &'a Term) -> Result<Self> {
        let mut bindings = vec![];
        let mut definitions = HashMap::new();
        loop {
            let body = match &*term.node {
                TermNode::Rec { var_name, body, .. } => {
                    definitions.insert(var_name.pretty(), var_name);
                    body
                }
                TermNode::Let { body, .. } => body,
                TermNode::Annotation { expr, .. } => expr,
                _ => {
                    return Ok(Self {
                        bindings,
                        definitions,
                    });
                }
            };
            if bindings.len() >= MAX_DEFINITIONS {
                return Err(JointEnd::ResourceLimit);
            }
            bindings.push(term);
            term = body;
        }
    }

    fn with_tail(&self, mut tail: Term) -> Term {
        for binding in self.bindings.iter().rev() {
            let mut node = (*binding.node).clone();
            match &mut node {
                TermNode::Rec { body, .. } | TermNode::Let { body, .. } => *body = tail,
                TermNode::Annotation { expr, .. } => *expr = tail,
                _ => unreachable!("only top-level bindings collected"),
            }
            tail = Term::new(node, binding.loc.clone());
        }
        tail
    }

    fn trial(
        &self,
        tail: Term,
        registry: &ConstructorRegistry,
        deadline: Instant,
    ) -> Result<CheckTrial> {
        if Instant::now() >= deadline {
            return Err(JointEnd::Timeout);
        }
        // Every trial evaluates the entire filled program in a fresh
        // interpreter, including simultaneous mutual recursive bindings.
        // Never reuse a candidate prefix or partially evaluated closures.
        let limit = deadline.min(Instant::now() + SOURCE_TRIAL_TIMEOUT);
        let mut evaluator = Evaluator::new(registry);
        let evaluated = evaluator.evaluate_until(&self.with_tail(tail), limit);
        if Instant::now() >= limit {
            return Err(JointEnd::Timeout);
        }
        match evaluated.as_deref() {
            Ok(RuntimeValue::Bool(true)) => Ok(CheckTrial::Passed),
            Ok(RuntimeValue::Bool(false)) => Ok(CheckTrial::False),
            Ok(_) => Ok(CheckTrial::NonBoolean),
            Err(RuntimeError::Timeout) => Err(JointEnd::Timeout),
            Err(RuntimeError::ResourceLimit) => Err(JointEnd::ResourceLimit),
            Err(RuntimeError::UnsupportedNative(reason)) => Err(JointEnd::Unsupported {
                reason: reason.clone(),
            }),
            Err(e) => Ok(CheckTrial::Error {
                category: e.category().into(),
            }),
        }
    }
}

fn variable(n: &Name) -> Term {
    Term::new(TermNode::Var { name: n.clone() }, default_location())
}

fn remaining_ms(deadline: Instant) -> Result<u32> {
    let ms = deadline
        .saturating_duration_since(Instant::now())
        .as_millis();
    if ms == 0 {
        return Err(JointEnd::Timeout);
    }
    Ok(u32::try_from(ms).unwrap_or(u32::MAX))
}

/// Source _joint_accepts after applying the group fills. The caller must
/// supply the actual substituted core, not the earlier sketch with stubs.
/// A conclusive negative is different from an unavailable native judgement.
/// Unknown SMT, native resource guards or unsupported input generation cannot
/// masquerade as either a satisfying group or a finite counterexample.
pub fn check(
    ctx: &TypingContext,
    program: &Term,
    metadata: &Metadata,
    registry: &ConstructorRegistry,
    fresh: &mut FreshCounter,
    options: CheckOptions<'_>,
) -> JointReport {
    let mut report = JointReport {
        end: JointEnd::Unverified,
        examples: vec![],
        properties: vec![],
        skipped_properties: vec![],
    };
    let deadline = Instant::now() + Duration::from_millis(options.timeout_ms.into());
    let completed = (|| -> Result<JointEnd> {
        let checked = CheckedCore::check(
            ctx,
            program,
            &Type::new(TypeNode::Top, default_location()),
            fresh,
            registry,
            CheckOptions {
                timeout_ms: remaining_ms(deadline)?,
                ..options
            },
        );
        remaining_ms(deadline)?;
        let observed = verification_observation(&checked);
        if !observed.conclusive {
            return Ok(JointEnd::Unverified);
        }
        if !observed.value {
            return Ok(JointEnd::TypeRejected);
        }
        let spine = ProgramSpine::new(program)?;
        for (owner, entry) in &metadata.functions {
            for (index, ex) in entry.examples.iter().flatten().enumerate() {
                if report.examples.len() >= MAX_EXAMPLES {
                    return Err(JointEnd::ResourceLimit);
                }
                let outcome = match spine.definitions.get(ex.function.pretty()) {
                    Some(name) => spine.trial(variable(name), registry, deadline)?,
                    None => CheckTrial::MissingExample,
                };
                report.examples.push(ExampleCheck {
                    owner: owner.clone(),
                    index,
                    outcome,
                });
            }
        }
        if report
            .examples
            .iter()
            .any(|e| e.outcome != CheckTrial::Passed)
        {
            return Ok(JointEnd::ExampleRejected);
        }
        let (plan, skipped) = prepare_all(
            ctx,
            program,
            metadata,
            registry,
            fresh,
            remaining_ms(deadline)?,
        );
        report.skipped_properties = skipped;
        let corpora = match plan {
            PropertyPlan::Ready { corpora } => corpora,
            PropertyPlan::Unsupported { reason } => return Err(JointEnd::Unsupported { reason }),
            PropertyPlan::ResourceLimit => return Err(JointEnd::ResourceLimit),
            PropertyPlan::Timeout => return Err(JointEnd::Timeout),
        };
        let mut passed = true;
        for corpus in corpora {
            let mut property = PropertyCheck {
                name: corpus.name.clone(),
                trials: vec![],
            };
            if corpus.cases.is_empty() {
                return Err(JointEnd::Unsupported {
                    reason: "empty property corpus".into(),
                });
            }
            for args in corpus.cases {
                let call = args.into_iter().fold(variable(&corpus.name), |fun, arg| {
                    Term::new(TermNode::Application { fun, arg }, default_location())
                });
                let trial = spine.trial(call, registry, deadline)?;
                let valid = trial == CheckTrial::Passed;
                property.trials.push(trial);
                if !valid {
                    // As source _check_property, stop this property's original
                    // trial stream at the first failing trial; still check
                    // every later property. Shrinking is report-only and is
                    // not part of the acceptance predicate.
                    passed = false;
                    break;
                }
            }
            report.properties.push(property);
        }
        Ok(if passed {
            JointEnd::Accepted
        } else {
            JointEnd::PropertyRejected
        })
    })();
    report.end = completed.unwrap_or_else(|e| e);
    report
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        ast::CoreValue,
        decorators::{Example, Property},
        multiplicity::Multiplicity,
    };

    fn literal(value: CoreValue, ty: &str) -> Term {
        Term::new(
            TermNode::Literal {
                literal: value,
                ty: Type::builtin(ty),
            },
            default_location(),
        )
    }

    fn program_with_example(value: bool) -> (Term, Metadata) {
        let helper = Name::new("example", 2);
        let mut metadata = Metadata::default();
        metadata.entry(&Name::new("owner", 1)).examples = Some(vec![Example {
            // Metadata text matching must resolve the actual executable ID.
            function: Name::new("example", 99),
            text: "example".into(),
        }]);
        let program = Term::new(
            TermNode::Rec {
                var_name: helper,
                var_type: Type::builtin("Bool"),
                var_value: literal(CoreValue::Bool(value), "Bool"),
                body: literal(CoreValue::Bool(true), "Bool"),
                decreasing_by: vec![],
                multiplicity: Multiplicity::Omega,
                mutual_group_id: None,
                companions: vec![],
            },
            default_location(),
        );
        (program, metadata)
    }
    fn check_fixture(program: &Term, metadata: &Metadata, timeout_ms: u32) -> JointReport {
        check(
            &TypingContext::new(vec![]),
            program,
            metadata,
            &ConstructorRegistry::default(),
            &mut FreshCounter::default(),
            CheckOptions {
                timeout_ms,
                source_path: None,
                strict_decidable: false,
            },
        )
    }

    #[test]
    fn actual_example_identity_and_missing_helper_are_not_vacuous_success() {
        let (program, mut metadata) = program_with_example(true);
        assert!(check_fixture(&program, &metadata, 1000).accepted());
        metadata.functions[0].1.examples.as_mut().unwrap()[0].function = Name::new("missing", 3);
        let result = check_fixture(&program, &metadata, 1000);
        assert_eq!(result.end, JointEnd::ExampleRejected);
        assert_eq!(result.examples[0].outcome, CheckTrial::MissingExample);
        assert!(result.properties.is_empty());
    }

    #[test]
    fn actual_example_failure_precedes_property_generation() {
        let (program, mut metadata) = program_with_example(false);
        metadata.entry(&Name::new("example", 2)).property = Some(Property {
            samples: Some(crate::ast::Literal::Int(crate::ast::DecimalInt(
                2000.into(),
            ))),
        });
        let result = check_fixture(&program, &metadata, 1000);
        assert_eq!(result.end, JointEnd::ExampleRejected);
        assert_eq!(result.examples[0].outcome, CheckTrial::False);
        assert!(result.properties.is_empty());
    }

    #[test]
    fn resource_limited_plan_and_deadline_are_inconclusive() {
        let (program, mut metadata) = program_with_example(true);
        metadata.entry(&Name::new("example", 2)).property = Some(Property {
            samples: Some(crate::ast::Literal::Int(crate::ast::DecimalInt(
                2000.into(),
            ))),
        });
        let result = check_fixture(&program, &metadata, 1000);
        assert_eq!(result.end, JointEnd::ResourceLimit);
        assert!(!result.conclusive());
        let result = check_fixture(&program, &metadata, 0);
        assert_eq!(result.end, JointEnd::Timeout);
        assert!(!result.conclusive());
    }

    #[test]
    fn exact_boolean_runtime_boundary_and_annotation_spine() {
        let (program, _) = program_with_example(true);
        let annotated = Term::new(
            TermNode::Annotation {
                expr: program,
                ty: Type::builtin("Bool"),
            },
            default_location(),
        );
        let spine = ProgramSpine::new(&annotated).unwrap();
        let reg = ConstructorRegistry::default();
        let deadline = Instant::now() + Duration::from_secs(1);
        assert_eq!(
            spine
                .trial(variable(spine.definitions["example"]), &reg, deadline)
                .unwrap(),
            CheckTrial::Passed
        );
        assert_eq!(
            spine
                .trial(
                    literal(CoreValue::Int(crate::ast::DecimalInt(1.into())), "Int"),
                    &reg,
                    deadline
                )
                .unwrap(),
            CheckTrial::NonBoolean
        );
    }
}
