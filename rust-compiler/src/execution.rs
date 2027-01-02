//! Native driver preparation and execution of a successfully linked,
//! concrete program. A selected backend or unfilled hole cannot silently
//! turn into a successful interpreter run.
use crate::{
    ast::{Literal, Term, TermNode},
    compilation::{CompiledUnit, LinkedProgram},
    decorators::Metadata,
    llvm_cpu::CpuProgram,
    name::Name,
    runtime::{Evaluator, RuntimeError, RuntimeValue},
};
use std::rc::Rc;

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct BackendTarget {
    pub name: Name,
    pub cpu: bool,
    /// The source decorator preserves raw literal device options. Do not
    /// coerce a non-string into a supported device name.
    pub gpu: Option<Literal>,
}

fn truth(value: Option<&Literal>) -> bool {
    match value {
        None | Some(Literal::Unit) => false,
        Some(Literal::Bool(v)) => *v,
        Some(Literal::Int(v)) => v.0.sign() != num_bigint::Sign::NoSign,
        Some(Literal::Float(v)) => f64::from_bits(*v) != 0.0,
        Some(Literal::String(v)) => !v.is_empty(),
    }
}

/// Source MultiBackendPipeline discovers Rec nodes in the top-level Let/Rec
/// spine by *any* matching base-name metadata record. Backend resolution
/// subsequently prefers exact identity, otherwise the first base match.
/// In particular, discovery may select a CPU target even when that exact
/// record disables both flags.
pub fn discover_backends(core: &Term, metadata: &Metadata) -> Vec<BackendTarget> {
    let mut current = core;
    let mut targets: Vec<BackendTarget> = vec![];
    loop {
        match &*current.node {
            TermNode::Let { body, .. } => current = body,
            TermNode::Rec { var_name, body, .. } => {
                let active = metadata.functions.iter().any(|(name, m)| {
                    name.pretty() == var_name.pretty()
                        && (truth(m.llvm.as_ref()) || truth(m.gpu.as_ref()))
                });
                if active {
                    let meta = metadata.get(var_name).or_else(|| {
                        metadata
                            .functions
                            .iter()
                            .find(|(n, _)| n.pretty() == var_name.pretty())
                            .map(|(_, m)| m)
                    });
                    if let Some(m) = meta {
                        let gpu = truth(m.gpu.as_ref()).then(|| {
                            m.gpu_device
                                .clone()
                                .unwrap_or_else(|| Literal::String("cuda".into()))
                        });
                        let cpu = truth(m.llvm.as_ref()) || gpu.is_none();
                        let target = BackendTarget {
                            name: var_name.clone(),
                            cpu,
                            gpu,
                        };
                        // Source discovery uses an ordered dictionary.
                        if let Some(existing) = targets.iter_mut().find(|t| t.name == *var_name) {
                            *existing = target;
                        } else {
                            targets.push(target);
                        }
                    }
                }
                current = body;
            }
            _ => break,
        }
    }
    targets
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum PreparationError {
    Backend(Vec<BackendTarget>),
    Cpu(String),
    OpenHoles(Vec<Name>),
    Unverified,
}

pub struct NativeExecution {
    /// Actual stdout, including anything observed before a runtime error.
    pub output: String,
    /// The CLI discards the value on success. Embedders may inspect it.
    pub result: Result<Rc<RuntimeValue>, RuntimeError>,
    /// Real selected native LLVM engine, if any.
    pub llvm_version: Option<String>,
    /// Actual host-boundary trampoline invocations, not evaluator calls.
    pub llvm_calls: usize,
    /// Diagnostic facts from the actual generated module, not estimates
    /// based on source annotations or the interpreter's result.
    pub llvm_refinement_hints: bool,
    pub llvm_logical_shift: bool,
    pub llvm_call_range: bool,
    pub llvm_optimized_shift: bool,
}

/// Source prepare_execution precedes has_synth/run. For this migration
/// stage, explicitly defer active GPU and unsupported CPU forms.
/// Do not reinterpret a failed check, hole, or unsupported stage as a
/// successful execution. Constructors use the exact compiled registry.
pub fn execute(
    unit: &CompiledUnit,
    program: &LinkedProgram,
    runtime_contracts: bool,
) -> Result<NativeExecution, PreparationError> {
    let targets = discover_backends(&program.core, &program.metadata);
    if targets.iter().any(|t| !t.cpu || t.gpu.is_some()) {
        return Err(PreparationError::Backend(targets));
    }
    if !unit.remaining_holes.is_empty() {
        return Err(PreparationError::OpenHoles(unit.remaining_holes.clone()));
    }
    if !unit.body_checked || !unit.deferred.is_empty() {
        return Err(PreparationError::Unverified);
    }
    let mut evaluator = Evaluator::new(&unit.registry);
    let mut llvm_refinement_hints = false;
    let mut llvm_logical_shift = false;
    let mut llvm_call_range = false;
    let mut llvm_optimized_shift = false;
    let llvm_version = if targets.is_empty() {
        None
    } else {
        let program =
            Rc::new(CpuProgram::prepare(&program.core, &targets).map_err(PreparationError::Cpu)?);
        let version = program.version().to_owned();
        llvm_refinement_hints = program.ir().contains("call void @llvm.assume(");
        llvm_logical_shift = program.ir().contains("lshr i64");
        llvm_call_range = program.ir().contains(", !range !");
        llvm_optimized_shift = program.optimized_shift();
        evaluator.enable_cpu(program);
        Some(version)
    };
    if runtime_contracts {
        evaluator.enable_contracts(&program.context);
    }
    let result = evaluator.evaluate(&program.core);
    Ok(NativeExecution {
        result,
        llvm_version,
        llvm_calls: evaluator.cpu_calls(),
        llvm_refinement_hints,
        llvm_logical_shift,
        llvm_call_range,
        llvm_optimized_shift,
        output: evaluator.output,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        ast::{Type, TypeNode, default_location},
        decorators::FunctionMetadata,
        multiplicity::Multiplicity,
    };

    fn literal() -> Term {
        Term::new(
            TermNode::Var {
                name: Name::new("unit", 0),
            },
            default_location(),
        )
    }
    fn rec(name: Name, body: Term) -> Term {
        Term::new(
            TermNode::Rec {
                var_name: name,
                var_type: Type::new(TypeNode::Top, default_location()),
                var_value: literal(),
                body,
                decreasing_by: vec![],
                companions: vec![],
                mutual_group_id: None,
                multiplicity: Multiplicity::Omega,
            },
            default_location(),
        )
    }
    #[test]
    fn source_backend_discovery_and_exact_record_precedence() {
        let n = Name::new("f", 1);
        let same = Name::new("f", 2);
        let other = Name::new("g", 3);
        let mut metadata = Metadata::default();
        metadata.functions.push((
            same.clone(),
            FunctionMetadata {
                gpu: Some(Literal::Bool(true)),
                gpu_device: Some(Literal::String("cuda".into())),
                ..Default::default()
            },
        ));
        metadata.functions.push((
            n.clone(),
            FunctionMetadata {
                llvm: Some(Literal::Bool(false)),
                gpu: Some(Literal::String(String::new())),
                ..Default::default()
            },
        ));
        // A non-matching metadata record must not become a target.
        metadata.entry(&Name::new("missing", 3)).llvm = Some(Literal::Bool(true));
        let core = rec(n.clone(), rec(same.clone(), rec(other, literal())));
        assert_eq!(
            discover_backends(&core, &metadata),
            vec![
                BackendTarget {
                    name: n,
                    cpu: true,
                    gpu: None
                },
                BackendTarget {
                    name: same,
                    cpu: false,
                    gpu: Some(Literal::String("cuda".into()))
                },
            ]
        );
    }

    #[test]
    fn backend_flag_truthiness_preserves_source_literals() {
        let flags = [
            (Literal::Unit, false),
            (Literal::Bool(false), false),
            (Literal::Int(crate::ast::DecimalInt(0.into())), false),
            (Literal::Int(crate::ast::DecimalInt((-7).into())), true),
            (Literal::Float((-0.0f64).to_bits()), false),
            (Literal::Float(f64::NAN.to_bits()), true),
            (Literal::String(String::new()), false),
            (Literal::String("false".into()), true),
        ];
        for (f, expected) in flags {
            assert_eq!(truth(Some(&f)), expected);
        }
    }
}
