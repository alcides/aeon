//! Surface substitutions mirror source scoping, location resets and distinct
//! type-name matching modes. These are compiler transformations, not proofs.
use crate::{ast::default_location, name::Name, surface_ast::*};

#[derive(Clone, Debug, Eq, PartialEq, serde::Serialize)]
pub enum SubstitutionError {
    AssertionError,
    UnresolvedReplacement,
    ValueError(String),
}
type Result<T> = std::result::Result<T, SubstitutionError>;

#[derive(Clone, Copy)]
pub enum TypeParameter<'a> {
    Exact(&'a Name),
    ByText(&'a str),
}
impl TypeParameter<'_> {
    fn matches_type(self, n: &Name) -> bool {
        fn key(s: &str) -> &str {
            s.trim_start_matches('\'').trim_end_matches('?')
        }
        match self {
            Self::Exact(a) => a == n,
            Self::ByText(a) => key(a) == key(n.pretty()),
        }
    }
    fn matches_term_binder(self, n: &Name) -> bool {
        match self {
            Self::Exact(a) => a == n,
            Self::ByText(a) => a == n.pretty(),
        }
    }
}
enum Substitution<'a> {
    Type {
        replacement: &'a SType,
        parameter: TypeParameter<'a>,
    },
    Value {
        replacement: Option<&'a STerm>,
        name: &'a Name,
    },
    Refinement {
        old: &'a Name,
        new: &'a Name,
    },
}
pub fn normalize(ty: &SType) -> Result<SType> {
    if let STypeNode::SRefinedType {
        name,
        ty: inner,
        refinement: outer,
    } = &*ty.node
        && let STypeNode::SRefinedType {
            name: inner_name,
            ty,
            refinement,
        } = &*inner.node
    {
        let v = STerm::var(name.clone(), default_location());
        let a = substitute_term(refinement, &v, inner_name)?;
        let b = STerm::app(
            STerm::var(Name::new("&&", 0), default_location()),
            a,
            default_location(),
        );
        Ok(SType::refined(
            name.clone(),
            ty.clone(),
            STerm::app(b, outer.clone(), default_location()),
        ))
    } else {
        Ok(ty.clone())
    }
}
pub fn substitute_type(ty: &SType, rep: &SType, p: TypeParameter<'_>) -> Result<SType> {
    Substitution::Type {
        replacement: rep,
        parameter: p,
    }
    .ty(ty)
}
pub fn substitute_type_in_term(term: &STerm, rep: &SType, p: TypeParameter<'_>) -> Result<STerm> {
    Substitution::Type {
        replacement: rep,
        parameter: p,
    }
    .term(term)
}
pub fn substitute_value_in_type(ty: &SType, rep: &STerm, n: &Name) -> Result<SType> {
    Substitution::Value {
        replacement: Some(rep),
        name: n,
    }
    .ty(ty)
}
pub fn substitute_term(term: &STerm, rep: &STerm, n: &Name) -> Result<STerm> {
    Substitution::Value {
        replacement: Some(rep),
        name: n,
    }
    .term(term)
}
/// Apply the same lexical traversal and location resets, but fail if an
/// unresolved elaboration-only term would actually have to be embedded.
pub(crate) fn substitute_optional_term(
    term: &STerm,
    rep: Option<&STerm>,
    n: &Name,
) -> Result<STerm> {
    Substitution::Value {
        replacement: rep,
        name: n,
    }
    .term(term)
}
pub fn substitute_refinement_parameter(ty: &SType, old: &Name, new: &Name) -> Result<SType> {
    Substitution::Refinement { old, new }.ty(ty)
}
pub fn align_refined_binder(ty: &SType, param: &Name) -> Result<SType> {
    if let STypeNode::SRefinedType {
        name,
        ty: base,
        refinement,
    } = &*ty.node
        && name != param
    {
        let replacement = STerm::var(param.clone(), default_location());
        Ok(SType::new(
            STypeNode::SRefinedType {
                name: param.clone(),
                ty: base.clone(),
                refinement: substitute_term(refinement, &replacement, name)?,
            },
            ty.loc.clone(),
        ))
    } else {
        Ok(ty.clone())
    }
}
impl Substitution<'_> {
    fn predicate(&self, t: &STerm) -> Result<STerm> {
        match self {
            Self::Type { .. } => Ok(t.clone()),
            Self::Value { .. } => self.term(t),
            Self::Refinement { old, new } => {
                substitute_term(t, &STerm::var((*new).clone(), default_location()), old)
            }
        }
    }
    fn ty(&self, t: &SType) -> Result<SType> {
        use STypeNode::*;
        let t = if matches!(self, Self::Value { .. }) {
            t.clone()
        } else {
            normalize(t)?
        };
        let node = match &*t.node {
            STypeVar { name } => {
                if let Self::Type {
                    replacement,
                    parameter,
                } = self
                    && parameter.matches_type(name)
                {
                    return Ok((*replacement).clone());
                }
                return Ok(t);
            }
            SRefinedType {
                name,
                ty,
                refinement,
            } => SRefinedType {
                name: name.clone(),
                ty: self.ty(ty)?,
                refinement: self.predicate(refinement)?,
            },
            SAbstractionType {
                var_name,
                var_type,
                ty,
                multiplicity,
                is_instance,
            } => SAbstractionType {
                var_name: var_name.clone(),
                var_type: self.ty(var_type)?,
                ty: self.ty(ty)?,
                multiplicity: *multiplicity,
                is_instance: *is_instance,
            },
            STypePolymorphism { name, kind, body } => {
                if let Self::Type { parameter, .. } = self
                    && parameter.matches_type(name)
                {
                    return Ok(t);
                }
                STypePolymorphism {
                    name: name.clone(),
                    kind: kind.clone(),
                    body: self.ty(body)?,
                }
            }
            SRefinementPolymorphism { name, sort, body } => {
                if let Self::Refinement { old, .. } = self
                    && *old == name
                {
                    return Ok(t);
                }
                let sort = self.ty(sort)?;
                let body = if matches!(self,Self::Value{name:n,..} if *n==name) {
                    body.clone()
                } else {
                    self.ty(body)?
                };
                SRefinementPolymorphism {
                    name: name.clone(),
                    sort,
                    body,
                }
            }
            STypeConstructor {
                name,
                args,
                refinements,
            } => {
                let (head, prefix) = if let Self::Type {
                    replacement,
                    parameter,
                } = self
                    && parameter.matches_type(name)
                {
                    let actual = if let SRefinedType { ty, .. } = &*replacement.node {
                        ty
                    } else {
                        replacement
                    };
                    match &*actual.node {
                        STypeConstructor { name, args, .. } => (name.clone(), args.clone()),
                        STypeVar { name } => (name.clone(), vec![]),
                        _ => {
                            return Err(SubstitutionError::ValueError(format!(
                                "Cannot apply type arguments to {actual}"
                            )));
                        }
                    }
                } else {
                    (name.clone(), vec![])
                };
                let mut new_args = prefix;
                new_args.extend(
                    args.iter()
                        .map(|t| self.ty(t))
                        .collect::<Result<Vec<_>>>()?,
                );
                let refinements = refinements
                    .iter()
                    .map(|t| self.predicate(t))
                    .collect::<Result<_>>()?;
                STypeConstructor {
                    name: head,
                    args: new_args,
                    refinements,
                }
            }
        };
        Ok(SType::synthetic(node))
    }
    fn term(&self, t: &STerm) -> Result<STerm> {
        use STermNode::*;
        let bound = |n: &Name| matches!(self,Self::Value{name,..} if *name==n);
        let node = match &*t.node {
            SHole { .. }
            | SImplicitRefinementHole { .. }
            | SBy { .. }
            | SQualifiedVar { .. }
            | SAnonConstructor { .. }
            | SMethodSelector { .. } => return Ok(t.clone()),
            SLiteral { value, ty } => {
                if !matches!(self, Self::Type { .. }) {
                    return Ok(t.clone());
                }
                SLiteral {
                    value: value.clone(),
                    ty: self.ty(ty)?,
                }
            }
            SVar { name } => {
                if let Self::Value {
                    replacement,
                    name: n,
                } = self
                    && *n == name
                {
                    return replacement
                        .cloned()
                        .ok_or(SubstitutionError::UnresolvedReplacement);
                }
                return Ok(t.clone());
            }
            SAbstraction { var_name, body } => {
                if bound(var_name) {
                    return Ok(t.clone());
                }
                SAbstraction {
                    var_name: var_name.clone(),
                    body: self.term(body)?,
                }
            }
            SApplication { fun, arg } => SApplication {
                fun: self.term(fun)?,
                arg: self.term(arg)?,
            },
            SLet {
                var_name,
                var_value,
                body,
                multiplicity,
            } => SLet {
                var_name: var_name.clone(),
                var_value: Some(
                    self.term(
                        var_value
                            .as_ref()
                            .ok_or(SubstitutionError::AssertionError)?,
                    )?,
                ),
                body: if bound(var_name) {
                    body.clone()
                } else {
                    self.term(body)?
                },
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
            } => {
                let decreasing_by = decreasing_by
                    .iter()
                    .map(|m| self.term(m))
                    .collect::<Result<_>>()?;
                let companions = companions
                    .iter()
                    .map(|(n, t)| Ok((n.clone(), self.ty(t)?)))
                    .collect::<Result<_>>()?;
                SRec {
                    var_name: var_name.clone(),
                    var_type: self.ty(var_type)?,
                    var_value: self.term(var_value)?,
                    body: if bound(var_name) {
                        body.clone()
                    } else {
                        self.term(body)?
                    },
                    decreasing_by,
                    multiplicity: *multiplicity,
                    mutual_group_id: mutual_group_id.clone(),
                    companions,
                }
            }
            SAnnotation { expr, ty } => SAnnotation {
                expr: self.term(expr)?,
                ty: self.ty(ty)?,
            },
            SIf {
                cond,
                then,
                otherwise,
            } => SIf {
                cond: self.term(cond)?,
                then: self.term(then)?,
                otherwise: self.term(otherwise)?,
            },
            STypeApplication { body, ty } => STypeApplication {
                body: self.term(body)?,
                ty: self.ty(ty)?,
            },
            SRefinementApplication { body, refinement } => SRefinementApplication {
                body: self.term(body)?,
                refinement: self.term(refinement)?,
            },
            STypeAbstraction { name, kind, body } => {
                if let Self::Type { parameter, .. } = self
                    && parameter.matches_term_binder(name)
                {
                    return Ok(t.clone());
                }
                STypeAbstraction {
                    name: name.clone(),
                    kind: kind.clone(),
                    body: self.term(body)?,
                }
            }
            SRefinementAbstraction { name, sort, body } => {
                if bound(name) {
                    return Ok(t.clone());
                }
                SRefinementAbstraction {
                    name: name.clone(),
                    sort: self.ty(sort)?,
                    body: self.term(body)?,
                }
            }
            SMatch {
                scrutinee,
                branches,
            } => SMatch {
                scrutinee: self.term(scrutinee)?,
                branches: branches
                    .iter()
                    .map(|br| {
                        Ok(SMatchBranch {
                            body: if br.binders.iter().any(bound) {
                                br.body.clone()
                            } else {
                                self.term(&br.body)?
                            },
                            ..br.clone()
                        })
                    })
                    .collect::<Result<_>>()?,
            },
            SInstanceHole { .. } | SInduction { .. } => {
                return Err(SubstitutionError::AssertionError);
            }
        };
        Ok(STerm::new(node, t.loc.clone()))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        name::FreshCounter,
        surface_transform::{parse_expression, parse_type},
    };
    #[test]
    fn bound_type_variable_substitution_and_higher_kinded_application() {
        let mut fresh = FreshCounter::default();
        let ty = parse_type("forall a:B, (x:a) -> a", "test.ae", &mut fresh).unwrap();
        assert_eq!(
            substitute_type(&ty, &SType::builtin("Int"), TypeParameter::ByText("a")).unwrap(),
            ty
        );
        let ty = parse_type("f Int", "test.ae", &mut fresh).unwrap();
        let replacement =
            SType::constructor(Name::unresolved("Pair"), vec![SType::builtin("Bool")]);
        let out = substitute_type(&ty, &replacement, TypeParameter::ByText("f")).unwrap();
        let STypeNode::STypeConstructor { name, args, .. } = &*out.node else {
            panic!("constructor")
        };
        assert_eq!(name.pretty(), "Pair");
        assert_eq!(args.len(), 2);
    }
    #[test]
    fn dependent_refinement_alignment_preserves_outer_location() {
        let mut fresh = FreshCounter::default();
        let ty = parse_type("{x:Int|x>0}", "test.ae", &mut fresh).unwrap();
        let n = Name::new("y", 20);
        let out = align_refined_binder(&ty, &n).unwrap();
        assert_eq!(out.loc, ty.loc);
        assert!(!out.to_string().contains("x?"));
        assert!(out.to_string().contains("y²⁰"));
    }
    #[test]
    fn value_substitution_respects_lambda_shadowing() {
        let t = parse_expression("fun x => x", "test.ae", &mut FreshCounter::default()).unwrap();
        let STermNode::SAbstraction { var_name, .. } = &*t.node else {
            panic!("lambda")
        };
        let replacement = STerm::var(Name::unresolved("y"), default_location());
        assert_eq!(substitute_term(&t, &replacement, var_name).unwrap(), t);
    }
}
