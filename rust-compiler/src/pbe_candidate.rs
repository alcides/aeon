//! Candidate acceptance seam for example-driven backends. Observation
//! consistency precedes (and never replaces) the source's whole-program
//! validator and required runtime checks.
use crate::{
    ast::{Term, Type, TypeNode, default_location},
    bounded_cnf::{CnfCheckEnd, check_program},
    core_typing::TypingContext,
    decorators::{GoalKind, GroundValue, IoExample, Metadata},
    inductives::ConstructorRegistry,
    name::{FreshCounter, Name},
    property_sampling::PropertyPlan,
    refinement_examples::{OwnerExamples, RelationMatch},
    runtime::{PbeCallable, PbeProbe, ProbeError, ProbeObservation, RuntimeSpecEnd},
    synthesis_assessment::{prepare_candidate, verification_observation},
    synthesis_problem::HoleSpec,
    verification_driver::{CheckOptions, CheckedCore},
};
use serde::Serialize;
use std::{collections::HashMap, time::Instant};

#[derive(Debug, Serialize)]
#[serde(tag = "status", rename_all = "snake_case")]
pub enum PbeEnd {
    Accepted,
    ExampleRejected,
    TypeRejected,
    RuntimeRejected,
    Inconclusive { reason: String },
    Probe { error: ProbeError },
    Timeout,
    ResourceLimit,
    Unsupported { reason: String },
}
impl PbeEnd {
    pub fn accepted(&self) -> bool {
        matches!(self, Self::Accepted)
    }
}
#[derive(Debug, Serialize)]
pub struct PbeCandidateReport {
    pub end: PbeEnd,
    pub outputs: Vec<GroundValue>,
    pub examples_matched: bool,
    pub whole_program_checked: bool,
    pub runtime_checked: bool,
}
type Result<T> = std::result::Result<T, PbeEnd>;
fn unsupported(reason: impl Into<String>) -> PbeEnd {
    PbeEnd::Unsupported {
        reason: reason.into(),
    }
}
impl From<ProbeError> for PbeEnd {
    fn from(error: ProbeError) -> Self {
        match error {
            ProbeError::Timeout => Self::Timeout,
            ProbeError::ResourceLimit => Self::ResourceLimit,
            error => Self::Probe { error },
        }
    }
}

pub struct PbeCandidateSession<'a> {
    probe: PbeProbe<'a>,
    program: &'a Term,
    ctx: &'a TypingContext,
    site: &'a HoleSpec,
    metadata: &'a Metadata,
    owner_examples: &'a OwnerExamples,
    rows: &'a [IoExample],
    required: Metadata,
    properties: &'a PropertyPlan,
    registry: &'a ConstructorRegistry,
    deadline: Instant,
}
impl<'a> PbeCandidateSession<'a> {
    #[allow(clippy::too_many_arguments)]
    pub fn new(
        program: &'a Term,
        ctx: &'a TypingContext,
        site: &'a HoleSpec,
        metadata: &'a Metadata,
        owner_examples: &'a OwnerExamples,
        properties: &'a PropertyPlan,
        registry: &'a ConstructorRegistry,
        deadline: Instant,
    ) -> Result<Self> {
        let entry = &owner_examples.adapted.metadata;
        let params = entry.io_params.as_deref().unwrap_or(&[]);
        // Source BUSTLE's row precedence. The derived matcher, if present,
        // pertains to the same actual derived rows (never fabricated labels).
        let rows = entry
            .constructor_io_examples
            .as_deref()
            .filter(|v| !v.is_empty())
            .or_else(|| entry.io_examples.as_deref().filter(|v| !v.is_empty()))
            .or_else(|| {
                owner_examples
                    .derived
                    .as_ref()
                    .map(|d| d.refinement_examples.as_slice())
            })
            .ok_or_else(|| unsupported("no usable PBE rows"))?;
        if rows.is_empty() || rows.iter().any(|(ins, _)| ins.len() != params.len()) {
            return Err(unsupported("inconsistent PBE input arity"));
        }
        if rows.len() > 1024 || params.len() > 1024 {
            return Err(PbeEnd::ResourceLimit);
        }
        if owner_examples
            .derived
            .as_ref()
            .is_some_and(|d| d.refinement_examples.as_slice() != rows)
        {
            return Err(unsupported(
                "refinement matcher does not describe selected rows",
            ));
        }
        let holes =
            crate::theorem_completion::get_holes(program).map_err(|_| PbeEnd::ResourceLimit)?;
        if holes.is_empty() || holes.iter().any(|h| h != &site.name) {
            return Err(unsupported(
                "PBE candidate gate requires one complete linked site",
            ));
        }
        // A caller supplies the *same* actual property corpus used by
        // the example adapter. Reject failed preparation before evaluating
        // the prefix; never silently replace it with an empty plan.
        match properties {
            PropertyPlan::Ready { .. } => {}
            PropertyPlan::Unsupported { reason } => return Err(unsupported(reason.clone())),
            PropertyPlan::ResourceLimit => return Err(PbeEnd::ResourceLimit),
            PropertyPlan::Timeout => return Err(PbeEnd::Timeout),
        }
        let mut fuel = 1_000_000;
        for (ins, out) in rows {
            for value in ins.iter().chain(std::iter::once(out)) {
                if Instant::now() >= deadline {
                    return Err(PbeEnd::Timeout);
                }
                crate::runtime::validate_pbe_value(value, registry, &mut fuel)?;
            }
        }
        let probe = PbeProbe::new(program, &site.function, params, registry, deadline)?;
        let mut required = Metadata::default();
        let goals = entry
            .goals
            .iter()
            .flatten()
            .filter(|g| {
                matches!(
                    g.kind,
                    GoalKind::Require | GoalKind::Example | GoalKind::Csv | GoalKind::Constraint
                )
            })
            .cloned()
            .collect::<Vec<_>>();
        required.entry(&site.function).goals = Some(goals);
        Ok(Self {
            probe,
            program,
            ctx,
            site,
            metadata,
            owner_examples,
            rows,
            required,
            properties,
            registry,
            deadline,
        })
    }
    pub fn probe(
        &mut self,
        term: &Term,
        inputs: &[GroundValue],
        arguments: &[GroundValue],
    ) -> std::result::Result<ProbeObservation, ProbeError> {
        self.probe.observe(term, inputs, arguments)
    }
    pub fn bind_callable(
        &mut self,
        term: &Term,
        inputs: &[GroundValue],
    ) -> std::result::Result<PbeCallable, ProbeError> {
        self.probe.bind_callable(term, inputs)
    }
    pub fn call_bound(
        &mut self,
        callable: &PbeCallable,
        arguments: &[GroundValue],
    ) -> std::result::Result<ProbeObservation, ProbeError> {
        self.probe.call_bound(callable, arguments)
    }
    pub fn evaluated_bindings(&self) -> &[Name] {
        &self.probe.evaluated_bindings
    }
    pub fn output(&self) -> &str {
        self.probe.output()
    }
    pub(crate) fn rows(&self) -> &[IoExample] {
        self.rows
    }
    pub(crate) fn params(&self) -> &[Name] {
        self.owner_examples
            .adapted
            .metadata
            .io_params
            .as_deref()
            .unwrap_or(&[])
    }
    pub(crate) fn deadline(&self) -> Instant {
        self.deadline
    }
    // Only the native bottom-up bank supplies cached observations. The
    // public assessment still evaluates each actual term on every row.
    pub(crate) fn assess_generated(
        &mut self,
        term: &Term,
        outputs: &[GroundValue],
        fresh: &mut FreshCounter,
    ) -> PbeCandidateReport {
        let mut report = PbeCandidateReport {
            end: PbeEnd::Accepted,
            outputs: outputs.to_vec(),
            examples_matched: false,
            whole_program_checked: false,
            runtime_checked: false,
        };
        let result = self
            .check_closed(term)
            .and_then(|()| self.validate_observations(term, fresh, &mut report));
        report.end = result.map_or_else(|e| e, |()| PbeEnd::Accepted);
        report
    }
    pub fn assess(&mut self, term: &Term, fresh: &mut FreshCounter) -> PbeCandidateReport {
        let mut report = PbeCandidateReport {
            end: PbeEnd::Accepted,
            outputs: vec![],
            examples_matched: false,
            whole_program_checked: false,
            runtime_checked: false,
        };
        let result = self.assess_inner(term, fresh, &mut report);
        report.end = result.map_or_else(|e| e, |()| PbeEnd::Accepted);
        report
    }
    fn check_closed(&self, term: &Term) -> Result<()> {
        self.probe.remaining_ms()?;
        if !crate::theorem_completion::get_holes(term)
            .map_err(|_| PbeEnd::ResourceLimit)?
            .is_empty()
        {
            return Err(unsupported("open PBE candidate"));
        }
        Ok(())
    }
    fn assess_inner(
        &mut self,
        term: &Term,
        fresh: &mut FreshCounter,
        report: &mut PbeCandidateReport,
    ) -> Result<()> {
        self.check_closed(term)?;
        for (inputs, _) in self.rows {
            let observed = self.probe.observe(term, inputs, &[])?;
            let ProbeObservation::Ground { value } = observed else {
                return Err(unsupported("callable candidate output"));
            };
            report.outputs.push(value);
        }
        self.validate_observations(term, fresh, report)
    }
    fn validate_observations(
        &mut self,
        term: &Term,
        fresh: &mut FreshCounter,
        report: &mut PbeCandidateReport,
    ) -> Result<()> {
        self.probe.remaining_ms()?;
        if report.outputs.len() != self.rows.len() {
            return Err(unsupported("inconsistent PBE output arity"));
        }
        if let Some(derived) = &self.owner_examples.derived {
            match derived.match_outputs_until(&report.outputs, fresh, self.registry, self.deadline)
            {
                RelationMatch::Matched => {}
                RelationMatch::Rejected => return Err(PbeEnd::ExampleRejected),
                RelationMatch::Timeout => return Err(PbeEnd::Timeout),
                RelationMatch::ResourceLimit => return Err(PbeEnd::ResourceLimit),
                RelationMatch::Inconclusive { reason } => {
                    return Err(PbeEnd::Inconclusive { reason });
                }
                RelationMatch::Unsupported { reason } => return Err(unsupported(reason)),
            }
        } else if !self
            .rows
            .iter()
            .zip(&report.outputs)
            .all(|((_, expected), observed)| crate::runtime::exact_value(expected, observed))
        {
            return Err(PbeEnd::ExampleRejected);
        }
        report.examples_matched = true;
        self.probe.remaining_ms()?;
        // Source QTTValidator/make_validator: check unprepared whole
        // program and bounded CNF, then the actual prepared candidate proof.
        let replacements = HashMap::from([(self.site.name.clone(), term.clone())]);
        let completed = crate::search_worklist::substitute_holes_map(self.program, &replacements)
            .map_err(|e| unsupported(format!("{e:?}")))?;
        if !crate::search_walk::linked_feasible(self.program, self.ctx, &replacements)
            .map_err(|e| unsupported(format!("{e:?}")))?
        {
            return Err(PbeEnd::TypeRejected);
        }
        match check_program(&completed, self.metadata).end {
            CnfCheckEnd::Passed => {}
            CnfCheckEnd::Rejected { .. } => return Err(PbeEnd::TypeRejected),
            CnfCheckEnd::ResourceLimit { .. } => return Err(PbeEnd::ResourceLimit),
            CnfCheckEnd::Skipped { reason } => return Err(unsupported(reason)),
        }
        let prepared = prepare_candidate(term, self.registry, fresh)
            .map_err(|e| unsupported(format!("{e:?}")))?;
        let checking = crate::search_worklist::substitute_holes_map(
            self.program,
            &HashMap::from([(self.site.name.clone(), prepared)]),
        )
        .map_err(|e| unsupported(format!("{e:?}")))?;
        let checked = CheckedCore::check(
            self.ctx,
            &checking,
            &Type::new(TypeNode::Top, default_location()),
            fresh,
            self.registry,
            CheckOptions {
                timeout_ms: self.probe.remaining_ms()?,
                source_path: None,
                strict_decidable: false,
            },
        );
        self.probe.remaining_ms()?;
        let verified = verification_observation(&checked);
        if !verified.conclusive {
            return Err(PbeEnd::Inconclusive {
                reason: format!("{:?}", checked.diagnostics),
            });
        }
        if !verified.value {
            return Err(PbeEnd::TypeRejected);
        }
        report.whole_program_checked = true;
        // Source BUSTLE has supports_optimization=False, and its validator
        // checks require and all checkable goals. Other objectives are
        // for the archive/fitness stage, not specification rejection.
        let runtime = crate::runtime::check_runtime(
            self.program,
            &completed,
            &self.required,
            self.registry,
            self.probe.remaining_ms()?,
        );
        self.probe.remaining_ms()?;
        runtime_result(runtime.end)?;
        let properties = crate::runtime::check_properties(
            self.program,
            &completed,
            self.properties,
            self.registry,
            self.probe.remaining_ms()?,
        );
        self.probe.remaining_ms()?;
        runtime_result(properties.end)?;
        report.runtime_checked = true;
        Ok(())
    }
}
fn runtime_result(end: RuntimeSpecEnd) -> Result<()> {
    match end {
        RuntimeSpecEnd::Passed => Ok(()),
        RuntimeSpecEnd::Rejected { .. } => Err(PbeEnd::RuntimeRejected),
        RuntimeSpecEnd::Timeout => Err(PbeEnd::Timeout),
        RuntimeSpecEnd::ResourceLimit => Err(PbeEnd::ResourceLimit),
        RuntimeSpecEnd::Error { category, reason } => Err(PbeEnd::Probe {
            error: ProbeError::Error { category, reason },
        }),
        RuntimeSpecEnd::Unsupported { reason } | RuntimeSpecEnd::Skipped { reason } => {
            Err(unsupported(reason))
        }
    }
}
