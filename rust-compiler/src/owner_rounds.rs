//! The native Contata fallback schedule, distinct from its version-space
//! backend. A stub is an aid to sibling search, never a successful fill.
//! Keep the real joint gate and accumulated metadata separate from local
//! per-member fitness and from the final source-compatible partial mapping.
use crate::{
    ast::{CoreValue, DecimalInt, Term, TermNode, Type, TypeNode, default_location},
    contata_refinement::{self, RefinementReport},
    core_typing::TypingContext,
    decorators::Metadata,
    inductives::ConstructorRegistry,
    joint_acceptance::{self, JointReport},
    name::{FreshCounter, Name},
    search_walk::WalkError,
    verification_driver::CheckOptions,
};
use serde::Serialize;
use std::collections::{HashMap, HashSet};

pub const ROUND_COUNT: usize = 3;

pub fn per_member_budget(total: std::time::Duration, count: usize) -> std::time::Duration {
    std::time::Duration::from_secs_f64(
        (total.as_secs_f64() / (ROUND_COUNT.saturating_mul(count).max(1) as f64)).max(1.0),
    )
}

/// Source peels exactly one refinement and uses the carrier's literal,
/// not a proof of the refined result or an executable final solution.
fn trivial_stub(ty: &Type) -> Option<Term> {
    let carrier = match &*ty.node {
        TypeNode::Refined { base, .. } => base,
        _ => ty,
    };
    let TypeNode::Constructor { name, .. } = &*carrier.node else {
        return None;
    };
    if name != &Name::new(name.pretty(), 0) {
        return None;
    }
    let literal = match name.pretty() {
        "Int" => CoreValue::Int(DecimalInt(0.into())),
        "Bool" => CoreValue::Bool(false),
        "Float" => CoreValue::from_float(0.0),
        "String" => CoreValue::String(String::new()),
        _ => return None,
    };
    Some(Term::new(
        TermNode::Literal {
            literal,
            ty: Type::builtin(name.pretty()),
        },
        default_location(),
    ))
}

#[derive(Debug, Serialize)]
pub struct RoundReport {
    pub gate: Option<JointReport>,
    pub refinement: Option<RefinementReport>,
}
impl RoundReport {
    pub fn accepted(&self) -> bool {
        self.gate.as_ref().is_some_and(JointReport::accepted)
    }
}

#[derive(Debug, Serialize)]
pub struct GroupSearchReport {
    pub mapping: Vec<(Name, Option<Term>)>,
    pub rounds: Vec<Vec<RoundReport>>,
}
/// A returned None replaces the earlier stub/candidate; an exception
/// retains it as a sibling aid while discarding its genuine-fill status.
pub enum MemberResult {
    Returned(Option<Term>),
    Failed,
}

pub struct OwnerRounds {
    members: Vec<(Name, Name)>,
    fills: Vec<Option<Term>>,
    genuine: Vec<bool>,
    next: usize,
    rounds: usize,
    accepted: bool,
}
impl OwnerRounds {
    pub fn new(sites: &[(Name, Name, Type)]) -> Result<Self, WalkError> {
        if sites.len() < 2
            || sites
                .iter()
                .map(|(_, hole, _)| hole)
                .collect::<HashSet<_>>()
                .len()
                != sites.len()
            || sites
                .iter()
                .map(|(owner, _, _)| owner)
                .collect::<HashSet<_>>()
                .len()
                != sites.len()
        {
            return Err("invalid mutual owner sites".to_owned().into());
        }
        Ok(Self {
            members: sites
                .iter()
                .map(|(owner, hole, _)| (owner.clone(), hole.clone()))
                .collect(),
            fills: sites.iter().map(|(_, _, ty)| trivial_stub(ty)).collect(),
            genuine: vec![false; sites.len()],
            next: 0,
            rounds: 0,
            accepted: false,
        })
    }

    fn fill_except(&self, program: &Term, skip: Option<usize>) -> Result<Term, WalkError> {
        let mut sketch = program.clone();
        for (i, ((_, hole), candidate)) in self.members.iter().zip(&self.fills).enumerate() {
            if Some(i) != skip
                && let Some(candidate) = candidate
            {
                sketch = crate::search_worklist::substitute_holes_map(
                    &sketch,
                    &HashMap::from([(hole.clone(), candidate.clone())]),
                )?;
            }
        }
        Ok(sketch)
    }

    pub fn sketch(&self, program: &Term, member: usize) -> Result<Term, WalkError> {
        if member != self.next || member >= self.members.len() || self.done() {
            return Err("out-of-order mutual owner search".to_owned().into());
        }
        self.fill_except(program, Some(member))
    }

    pub fn record(&mut self, member: usize, result: MemberResult) -> Result<(), WalkError> {
        if member != self.next || member >= self.members.len() || self.done() {
            return Err("out-of-order mutual owner result".to_owned().into());
        }
        match result {
            MemberResult::Returned(term) => {
                self.fills[member] = term;
                self.genuine[member] = true;
            }
            MemberResult::Failed => self.genuine[member] = false,
        }
        self.next += 1;
        Ok(())
    }

    pub(crate) fn has_all_stubs(&self) -> bool {
        self.fills.iter().all(Option::is_some)
    }

    pub fn done(&self) -> bool {
        self.accepted || self.rounds == ROUND_COUNT
    }

    /// The whole-round oracle runs only for all-genuine non-None fills.
    /// After *every* unsuccessful round, including the last and partial
    /// rounds, refine the current (possibly stub-assisted) program. The
    /// refiner grows only member IO metadata for the following search.
    #[allow(clippy::too_many_arguments)]
    pub fn finish_round(
        &mut self,
        program: &Term,
        ctx: &TypingContext,
        metadata: &mut Metadata,
        registry: &ConstructorRegistry,
        fresh: &mut FreshCounter,
        options: CheckOptions<'_>,
    ) -> Result<RoundReport, WalkError> {
        if self.next != self.members.len() || self.done() {
            return Err("incomplete or finished mutual round".to_owned().into());
        }
        let filled = self.fill_except(program, None)?;
        let gate = if self.genuine.iter().all(|v| *v) && self.fills.iter().all(Option::is_some) {
            let checked = joint_acceptance::check(
                ctx,
                &filled,
                metadata,
                registry,
                fresh,
                CheckOptions { ..options },
            );
            if !checked.conclusive() {
                return Err(WalkError::Unsupported {
                    reason: format!("inconclusive mutual assignment check: {:?}", checked.end),
                });
            }
            self.accepted = checked.accepted();
            Some(checked)
        } else {
            None
        };
        let names = self
            .members
            .iter()
            .map(|(owner, _)| owner.clone())
            .collect::<Vec<_>>();
        let has_obligations = names.iter().any(|name| {
            metadata
                .get(name)
                .and_then(|m| m.io_examples.as_ref())
                .is_some_and(|r| !r.is_empty())
        }) || metadata.functions.iter().any(|(_, m)| m.property.is_some());
        // The source refiner is an exact no-op when there are neither
        // member IO rows nor property metadata. Avoid an empty SMT job.
        let refinement = if !self.accepted && has_obligations {
            Some(
                contata_refinement::refine_obligations(
                    &filled,
                    &names,
                    metadata,
                    registry,
                    options.timeout_ms,
                    None,
                )
                .map_err(|e| match e {
                    contata_refinement::RefinementError::Timeout => WalkError::Timeout,
                    contata_refinement::RefinementError::ResourceLimit => WalkError::ResourceLimit,
                    other => WalkError::Unsupported {
                        reason: format!("mutual obligation refinement: {other:?}"),
                    },
                })?,
            )
        } else {
            None
        };
        self.rounds += 1;
        self.next = 0;
        Ok(RoundReport { gate, refinement })
    }

    pub fn accepted(&self) -> bool {
        self.accepted
    }

    pub fn mapping(&self) -> Vec<(Name, Option<Term>)> {
        self.members
            .iter()
            .zip(&self.fills)
            .zip(&self.genuine)
            .map(|(((_, hole), fill), real)| {
                (hole.clone(), if *real { fill.clone() } else { None })
            })
            .collect()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::time::Duration;

    #[test]
    fn source_budget_is_per_member_per_round_with_one_second_floor() {
        assert_eq!(per_member_budget(Duration::ZERO, 2), Duration::from_secs(1));
        assert_eq!(
            per_member_budget(Duration::from_secs(12), 2),
            Duration::from_secs(2)
        );
        assert_eq!(
            per_member_budget(Duration::from_secs(7), 3),
            Duration::from_secs(1)
        );
    }

    #[test]
    fn schedule_forbids_repeated_identity_and_out_of_order_results() {
        let f = Name::new("f", 1);
        let g = Name::new("g", 2);
        let h = Name::new("h", 3);
        let k = Name::new("h", 4);
        let t = Type::builtin("Bool");
        let first = (f, h.clone(), t.clone());
        assert!(OwnerRounds::new(&[first.clone(), (g.clone(), h, t.clone())]).is_err());
        let mut schedule = OwnerRounds::new(&[first, (g, k, t)]).unwrap();
        assert!(schedule.record(1, MemberResult::Failed).is_err());
        assert!(schedule.mapping().iter().all(|(_, v)| v.is_none()));
        schedule.record(0, MemberResult::Failed).unwrap();
        assert!(schedule.record(0, MemberResult::Returned(None)).is_err());
        schedule.record(1, MemberResult::Failed).unwrap();
        assert!(!schedule.done());
        assert!(!schedule.accepted());
        assert!(schedule.mapping().iter().all(|(_, v)| v.is_none()));
    }
}
