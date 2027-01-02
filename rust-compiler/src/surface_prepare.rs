//! The entry and exit seams of the surface desugar phase. This prepares
//! elaboration input; it does not compile imports or verify theorem bodies.
use crate::{
    desugar::DesugaredProgram,
    induction::{self, ProofElaborationError},
    location::Location,
    name::FreshCounter,
    surface_ast::{InductiveDecl, Program, STerm, STermNode, SType, STypeNode},
    surface_bind::{self, BindError, Renamings},
};

#[derive(Debug)]
pub struct IncompleteTheorem {
    pub name: String,
    pub loc: Location,
}
impl std::fmt::Display for IncompleteTheorem {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(
            f,
            "Theorem '{}' is incomplete: unresolved hole in theorem statement",
            self.name
        )
    }
}
fn hole_in_type(t: &SType) -> bool {
    use STypeNode::*;
    match &*t.node {
        STypeVar { .. } => false,
        SRefinedType { ty, refinement, .. } => hole_in_type(ty) || hole_in_term(refinement),
        SAbstractionType { var_type, ty, .. } => hole_in_type(var_type) || hole_in_type(ty),
        STypePolymorphism { body, .. } => hole_in_type(body),
        SRefinementPolymorphism { sort, body, .. } => hole_in_type(sort) || hole_in_type(body),
        STypeConstructor {
            args, refinements, ..
        } => args.iter().any(hole_in_type) || refinements.iter().any(hole_in_term),
    }
}
fn hole_in_term(t: &STerm) -> bool {
    use STermNode::*;
    match &*t.node {
        SHole { .. } => true,
        SLiteral { ty, .. } | SInstanceHole { class_type: ty } => hole_in_type(ty),
        SAnnotation { expr, ty } => hole_in_term(expr) || hole_in_type(ty),
        SApplication { fun, arg } => hole_in_term(fun) || hole_in_term(arg),
        SAbstraction { body, .. } | STypeAbstraction { body, .. } => hole_in_term(body),
        SLet {
            var_value, body, ..
        } => var_value.as_ref().is_some_and(hole_in_term) || hole_in_term(body),
        SRec {
            var_type,
            var_value,
            body,
            decreasing_by,
            companions,
            ..
        } => {
            hole_in_type(var_type)
                || hole_in_term(var_value)
                || hole_in_term(body)
                || decreasing_by.iter().any(hole_in_term)
                || companions.iter().any(|(_, t)| hole_in_type(t))
        }
        SIf {
            cond,
            then,
            otherwise,
        } => hole_in_term(cond) || hole_in_term(then) || hole_in_term(otherwise),
        // The source only descends into STerm/SType dataclasses and lists/
        // tuples. A match branch is neither: retain this statement-check
        // behavior, not an assertion that the branch has a completed proof.
        SMatch { scrutinee, .. } => hole_in_term(scrutinee),
        SRefinementAbstraction { sort, body, .. } => hole_in_type(sort) || hole_in_term(body),
        STypeApplication { body, ty } => hole_in_term(body) || hole_in_type(ty),
        SRefinementApplication { body, refinement } => {
            hole_in_term(body) || hole_in_term(refinement)
        }
        SVar { .. }
        | SQualifiedVar { .. }
        | SImplicitRefinementHole { .. }
        | SBy { .. }
        | SInduction { .. }
        | SAnonConstructor { .. }
        | SMethodSelector { .. } => false,
    }
}
pub fn check_theorem_statements(p: &Program) -> Result<(), IncompleteTheorem> {
    for d in &p.definitions {
        if d.is_theorem && (hole_in_type(&d.ty) || d.args.iter().any(|(_, t)| hole_in_type(t))) {
            return Err(IncompleteTheorem {
                name: d.name.pretty().into(),
                loc: d.loc.clone(),
            });
        }
    }
    Ok(())
}
#[derive(Debug)]
pub enum PreparationError {
    Statement(IncompleteTheorem),
    Induction(ProofElaborationError),
    Binding(BindError),
}
/// Compile driver order before desugaring: reject explicit theorem-statement
/// holes, expand induction with supplied dependency metadata, bind names but
/// defer typeclass expansion until all source classes are collected.
pub fn prepare_program(
    p: &Program,
    imported: &[InductiveDecl],
    fresh: &mut FreshCounter,
) -> Result<Program, PreparationError> {
    check_theorem_statements(p).map_err(PreparationError::Statement)?;
    let p = induction::expand_induction(p, imported).map_err(PreparationError::Induction)?;
    surface_bind::bind_expanded_program(&p, &Renamings::default(), fresh)
        .map_err(PreparationError::Binding)
}

/// Final binding of the complete context and term, on the way to elaboration.
pub fn bind_desugared(d: &mut DesugaredProgram, fresh: &mut FreshCounter) -> Result<(), BindError> {
    let (entries, term) = surface_bind::bind(&d.elabcontext.entries, &d.program, fresh)?;
    d.elabcontext.entries = entries;
    d.elabcontext.instances.clear();
    d.program = term;
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::surface_transform::parse_program;
    #[test]
    fn rejects_statement_holes_but_does_not_claim_completed_proof() {
        let mut fresh = FreshCounter::default();
        let invalid = parse_program(
            "theorem unspecified : ?statement := by smt;",
            "Main.ae",
            &mut fresh,
        )
        .unwrap();
        assert!(matches!(
            prepare_program(&invalid, &[], &mut fresh),
            Err(PreparationError::Statement(_))
        ));
        let unfinished =
            parse_program("theorem unfinished : true := ?todo;", "Main.ae", &mut fresh).unwrap();
        // This is preparation only. Later proof checking must reject it.
        assert!(prepare_program(&unfinished, &[], &mut fresh).is_ok());
    }
}
