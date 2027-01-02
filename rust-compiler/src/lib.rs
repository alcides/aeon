//! Native components of the Aeon compiler, migrated and checked against Python.
//! This crate is not yet a standalone compiler; see PARITY.md and PORTING.md.
pub mod kind;
pub mod location;
pub mod multiplicity;
pub mod name;
pub mod persistent;
pub mod scripts;

pub mod ast;
mod decimal;

pub mod core_parser;

pub mod proof_layout;
pub mod surface_parser;

pub mod surface_ast;
pub mod surface_transform;

pub mod surface_bind;

pub mod core_bind;

pub mod bindings;

pub mod surface_analysis;

pub mod typeclasses;

pub mod surface_substitute;

pub mod surface_equality;

pub mod name_resolution;

pub mod compilation;
pub mod compilation_artifact;
pub mod contata_binding;
pub mod contata_refinement;
pub mod contata_scalar_cata;
pub mod contata_version_space;
pub mod joint_acceptance;
pub mod module_interface;
pub mod module_link;
pub mod module_resolution;
pub mod owner_rounds;

pub mod lifting;

pub mod import_interfaces;

pub mod inductives;

pub mod induction;

pub mod source_imports;

pub mod desugar_helpers;

pub mod desugar_types;

pub mod desugar_proofs;

pub mod surface_pretty;

pub mod decorators;
pub mod execution;
pub mod llvm_cpu;

pub mod preconditions;
pub mod provider_hoist;

pub mod desugar;

pub mod surface_prepare;

pub mod elaboration_types;

pub mod inference_resolution;

pub mod branch_evidence;
pub mod core_check;
pub mod core_liquid;
pub mod core_recursor;
pub mod core_reflection;
pub mod core_typing;
pub mod core_value_substitute;
pub mod elaborate_term;
pub mod elaboration_remove;
pub mod horn;
pub mod horn_solver;
pub mod inference_diagnostics;
mod inference_terms;
mod instance_resolution;
pub mod liquid_typing;
pub mod lowering;
pub mod refinement_instantiation;
pub mod subtyping;
pub mod termination;
pub mod vc_display;
pub mod vcs;
pub mod well_formed;

pub mod ownership;
pub mod qtt_usage;

pub mod ownership_facts;

pub mod linearity;

pub mod entailment;

pub mod qualifiers;

pub mod smt_prepare;

pub mod smt_reflect;

pub mod literal_models;
mod smt_carriers;
mod smt_model_values;
mod smt_numeric;
pub mod smt_set_macros;
pub mod smt_solver;

pub mod resource_meters;
pub mod runtime;

pub mod bounded_cnf;
pub mod bustle_bank;
pub mod joint_assessment;
pub mod pbe_candidate;
pub mod property_sampling;
pub mod refinement_examples;
pub mod refinement_exec;
pub mod refinement_warnings;
pub mod search_abduction;
pub mod search_components;
pub mod search_guards;
pub mod search_recursive;
pub mod search_walk;
pub mod search_weakest;
pub mod search_worklist;
pub mod synthesis_assessment;
pub mod synthesis_examples;
pub mod synthesis_problem;
pub mod synthesis_public;
pub mod synthesis_scope;
pub mod synthesis_typeclasses;
pub mod theorem_completion;
pub mod verification_driver;
