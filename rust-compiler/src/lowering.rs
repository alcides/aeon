//! Translate elaborated surface syntax to native core syntax. Converting a
//! refinement into liquid syntax does not verify it; unliquefiable refinements
//! remain explicitly invalid, exactly as the reference's None placeholder.
use crate::{
    ast::{AstError, Liquid, LiquidNode, Term, TermNode, Type, TypeNode, default_location},
    bindings::{Binder, BinderData, Scope},
    core_bind,
    core_liquid::{self, CoreLiquidError},
    import_interfaces::ElaborationScope,
    inductives::ConstructorRegistry,
    name::{FreshCounter, Name},
    surface_ast::{STerm, STermNode, SType, STypeNode},
    surface_substitute::{self, SubstitutionError},
};
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum LowerError {
    Assertion,
    ValueError(String),
    Liquefaction(String),
    UnableToLiquefy,
    ResourceLimit,
    Binding,
    UnresolvedInference,
}
impl From<CoreLiquidError> for LowerError {
    fn from(e: CoreLiquidError) -> Self {
        match e {
            CoreLiquidError::Assertion => Self::Assertion,
            CoreLiquidError::ValueError(s) => Self::ValueError(s),
            CoreLiquidError::UnableToLiquefy => Self::UnableToLiquefy,
            CoreLiquidError::ResourceLimit => Self::ResourceLimit,
        }
    }
}
impl From<SubstitutionError> for LowerError {
    fn from(e: SubstitutionError) -> Self {
        match e {
            SubstitutionError::AssertionError => Self::Assertion,
            SubstitutionError::ValueError(s) => Self::ValueError(s),
        }
    }
}
impl From<AstError> for LowerError {
    fn from(e: AstError) -> Self {
        CoreLiquidError::from(e).into()
    }
}
pub type Result<T> = std::result::Result<T, LowerError>;
pub type Available = Vec<(Name, Type)>;

pub struct Lowerer<'a> {
    pub fresh: &'a mut FreshCounter,
    pub registry: &'a ConstructorRegistry,
    fuel: usize,
}
impl<'a> Lowerer<'a> {
    pub fn new(fresh: &'a mut FreshCounter, registry: &'a ConstructorRegistry) -> Self {
        Self {
            fresh,
            registry,
            fuel: 200_000,
        }
    }
    fn tick(&mut self, depth: usize) -> Result<()> {
        if depth > 512 || self.fuel == 0 {
            return Err(LowerError::ResourceLimit);
        }
        self.fuel -= 1;
        Ok(())
    }
    pub fn liquefy(&mut self, t: &STerm, available: &[(Name, Type)]) -> Result<Option<Liquid>> {
        self.liquefy_at(t, available, 0)
    }
    fn horn(name: &Name, loc: &crate::location::Location, available: &[(Name, Type)]) -> Liquid {
        Liquid::new(
            LiquidNode::Horn {
                name: name.clone(),
                argtypes: available
                    .iter()
                    .map(|(n, t)| (Liquid::variable(n.clone()), t.clone()))
                    .collect(),
            },
            Some(loc.clone()),
        )
    }
    fn liquefy_at(
        &mut self,
        t: &STerm,
        av: &[(Name, Type)],
        depth: usize,
    ) -> Result<Option<Liquid>> {
        self.tick(depth)?;
        use STermNode::*;
        let loc = Some(t.loc.clone());
        let node = match &*t.node {
            SLiteral { value, ty } => {
                let STypeNode::STypeConstructor { name, .. } = &*ty.node else {
                    return Err(LowerError::Assertion);
                };
                let literal = core_liquid::checked_literal(name.pretty(), value)
                    .map_err(|_| LowerError::Assertion)?;
                LiquidNode::Literal { literal }
            }
            SVar { name } => LiquidNode::Var { name: name.clone() },
            SIf {
                cond,
                then,
                otherwise,
            } => {
                let c = self.liquefy_at(cond, av, depth + 1)?;
                let a = self.liquefy_at(then, av, depth + 1)?;
                let b = self.liquefy_at(otherwise, av, depth + 1)?;
                let (Some(c), Some(a), Some(b)) = (c, a, b) else {
                    return Ok(None);
                };
                LiquidNode::App {
                    fun: Name::new("ite", 0),
                    args: vec![c, a, b],
                }
            }
            SAnnotation { expr, .. } => return self.liquefy_at(expr, av, depth + 1),
            SAbstraction { .. } => return Ok(None),
            STypeApplication { body, .. }
            | SRefinementApplication { body, .. }
            | STypeAbstraction { body, .. }
            | SRefinementAbstraction { body, .. } => return self.liquefy_at(body, av, depth + 1),
            SApplication { .. } => return self.liquefy_app(t, av, depth + 1),
            SLet {
                var_name,
                var_value,
                body,
                ..
            } => {
                let v = self.liquefy_at(
                    var_value.as_ref().ok_or(LowerError::Assertion)?,
                    av,
                    depth + 1,
                )?;
                let b = self.liquefy_at(body, av, depth + 1)?;
                return if let (Some(v), Some(b)) = (v, b) {
                    Ok(Some(b.substitute(&v, var_name)?))
                } else {
                    Ok(None)
                };
            }
            SRec {
                var_name,
                var_value,
                body,
                ..
            } => {
                let v = self.liquefy_at(var_value, av, depth + 1)?;
                let b = self.liquefy_at(body, av, depth + 1)?;
                return if let (Some(v), Some(b)) = (v, b) {
                    Ok(Some(b.substitute(&v, var_name)?))
                } else {
                    Ok(None)
                };
            }
            SHole { name } => return Ok(Some(Self::horn(name, &t.loc, av))),
            _ => return Err(LowerError::Assertion),
        };
        Ok(Some(Liquid::new(node, loc)))
    }
    fn liquefy_app(
        &mut self,
        t: &STerm,
        av: &[(Name, Type)],
        depth: usize,
    ) -> Result<Option<Liquid>> {
        self.tick(depth)?;
        use STermNode::*;
        let SApplication { fun, arg } = &*t.node else {
            return Err(LowerError::Assertion);
        };
        let Some(a) = self.liquefy_at(arg, av, depth + 1)? else {
            return Ok(None);
        };
        let mut f = fun;
        while let STypeApplication { body, .. } | SRefinementApplication { body, .. } = &*f.node {
            f = body
        }
        let node = match &*f.node {
            SVar { name } => LiquidNode::App {
                fun: name.clone(),
                args: vec![a],
            },
            SHole { name } => return Ok(Some(Self::horn(name, &f.loc, av))),
            SApplication { .. } => {
                let Some(l) = self.liquefy_app(f, av, depth + 1)? else {
                    return Ok(None);
                };
                let LiquidNode::App { fun, args } = &*l.node else {
                    return Ok(None);
                };
                let mut args = args.clone();
                args.push(a);
                LiquidNode::App {
                    fun: fun.clone(),
                    args,
                }
            }
            SLet {
                var_name,
                var_value,
                body,
                ..
            } => {
                let v = var_value.as_ref().ok_or(LowerError::Assertion)?;
                let sub = surface_substitute::substitute_term(body, v, var_name)?;
                return self.liquefy_app(
                    &STerm::app(sub, arg.clone(), t.loc.clone()),
                    av,
                    depth + 1,
                );
            }
            _ => {
                return Err(LowerError::Liquefaction(format!(
                    "{t} is not a valid predicate."
                )));
            }
        };
        Ok(Some(Liquid::new(node, Some(t.loc.clone()))))
    }
    pub fn type_to_core(&mut self, t: &SType, av: &[(Name, Type)]) -> Result<Type> {
        self.type_at(t, av, 0)
    }
    fn type_at(&mut self, t: &SType, av: &[(Name, Type)], depth: usize) -> Result<Type> {
        self.tick(depth)?;
        let t = surface_substitute::normalize(t)?;
        use STypeNode::*;
        let node = match &*t.node {
            STypeConstructor { name, .. } if name == &Name::new("Top", 0) => TypeNode::Top,
            STypeVar { name } => {
                if matches!(name.pretty(), "Int" | "Bool") {
                    return Err(LowerError::Assertion);
                }
                TypeNode::Var { name: name.clone() }
            }
            SAbstractionType {
                var_name,
                var_type,
                ty,
                multiplicity,
                ..
            } => {
                let name = Name::new(var_name.pretty(), self.fresh.fresh());
                let arg = self.type_at(var_type, av, depth + 1)?;
                let mut av = av.to_vec();
                let result = if matches!(
                    &*arg.node,
                    TypeNode::Constructor { .. } | TypeNode::Var { .. } | TypeNode::Refined { .. }
                ) {
                    av.push((name.clone(), basic_type(&arg)?));
                    let rep = STerm::var(name.clone(), default_location());
                    surface_substitute::substitute_value_in_type(ty, &rep, var_name)?
                } else {
                    ty.clone()
                };
                TypeNode::Abstraction {
                    var_name: name,
                    var_type: arg,
                    result: self.type_at(&result, &av, depth + 1)?,
                    multiplicity: *multiplicity,
                }
            }
            STypePolymorphism { name, kind, body } => TypeNode::Polymorphism {
                name: name.clone(),
                kind: kind.clone(),
                body: self.type_at(body, av, depth + 1)?,
            },
            SRefinementPolymorphism { name, sort, body } => TypeNode::RefinementPolymorphism {
                name: name.clone(),
                sort: self.type_at(sort, av, depth + 1)?,
                body: self.type_at(body, av, depth + 1)?,
            },
            SRefinedType {
                name: oname,
                ty,
                refinement,
            } => {
                let (name, p) = if oname.id() == &(-1).into() {
                    let n = Name::new(oname.pretty(), self.fresh.fresh());
                    let rep = STerm::var(n.clone(), default_location());
                    (
                        n,
                        surface_substitute::substitute_term(refinement, &rep, oname)?,
                    )
                } else {
                    (oname.clone(), refinement.clone())
                };
                let base = self.type_at(ty, av, depth + 1)?;
                if !base.is_base() {
                    return Err(LowerError::Assertion);
                }
                let mut av = av.to_vec();
                av.push((name.clone(), base.clone()));
                let refinement = self
                    .liquefy_at(&p, &av, depth + 1)?
                    .unwrap_or_else(|| Liquid::new(LiquidNode::Unliquefiable, None));
                TypeNode::Refined {
                    name,
                    base,
                    refinement,
                }
            }
            STypeConstructor {
                name,
                args,
                refinements,
            } => {
                let args = if name.pretty() == "Set" && args.is_empty() {
                    vec![SType::builtin("Int")]
                } else {
                    args.clone()
                };
                let args = args
                    .iter()
                    .map(|a| self.type_at(a, av, depth + 1))
                    .collect::<Result<_>>()?;
                let mut predicates = vec![];
                for p in refinements {
                    let p = self.term_at(p, depth + 1)?;
                    predicates.push(core_liquid::predicate_from_term(&p, self.registry)?);
                }
                TypeNode::Constructor {
                    name: name.clone(),
                    args,
                    refinements: predicates,
                }
            }
        };
        Ok(Type::new(node, t.loc.clone()))
    }
    pub fn lower_to_core(&mut self, t: &STerm) -> Result<Term> {
        self.term_at(t, 0)
    }
    fn term_at(&mut self, t: &STerm, depth: usize) -> Result<Term> {
        self.tick(depth)?;
        use STermNode::*;
        let node = match &*t.node {
            SHole { name } => TermNode::Hole { name: name.clone() },
            SImplicitRefinementHole { name } => {
                TermNode::ImplicitRefinementHole { name: name.clone() }
            }
            SLiteral { value, ty } => TermNode::Literal {
                literal: value.clone().into(),
                ty: self.type_at(ty, &[], depth + 1)?,
            },
            SVar { name } => TermNode::Var { name: name.clone() },
            SIf {
                cond,
                then,
                otherwise,
            } => TermNode::If {
                cond: self.term_at(cond, depth + 1)?,
                then: self.term_at(then, depth + 1)?,
                otherwise: self.term_at(otherwise, depth + 1)?,
            },
            SApplication { fun, arg } => TermNode::Application {
                fun: self.term_at(fun, depth + 1)?,
                arg: self.term_at(arg, depth + 1)?,
            },
            SLet {
                var_name,
                var_value,
                body,
                multiplicity,
            } => TermNode::Let {
                var_name: var_name.clone(),
                var_value: self
                    .term_at(var_value.as_ref().ok_or(LowerError::Assertion)?, depth + 1)?,
                body: self.term_at(body, depth + 1)?,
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
                ..
            } => TermNode::Rec {
                var_name: var_name.clone(),
                var_type: self.type_at(var_type, &[], depth + 1)?,
                var_value: self.term_at(var_value, depth + 1)?,
                body: self.term_at(body, depth + 1)?,
                decreasing_by: decreasing_by
                    .iter()
                    .map(|t| self.term_at(t, depth + 1))
                    .collect::<Result<_>>()?,
                multiplicity: *multiplicity,
                mutual_group_id: mutual_group_id.clone(),
                companions: vec![],
            },
            SAnnotation { expr, ty } => TermNode::Annotation {
                expr: self.term_at(expr, depth + 1)?,
                ty: self.type_at(ty, &[], depth + 1)?,
            },
            SAbstraction { var_name, body } => TermNode::Abstraction {
                var_name: var_name.clone(),
                body: self.term_at(body, depth + 1)?,
            },
            STypeApplication { body, ty } => TermNode::TypeApplication {
                body: self.term_at(body, depth + 1)?,
                ty: self.type_at(ty, &[], depth + 1)?,
            },
            SRefinementApplication { body, refinement } => TermNode::RefinementApplication {
                body: self.term_at(body, depth + 1)?,
                refinement: self.term_at(refinement, depth + 1)?,
            },
            STypeAbstraction { name, kind, body } => TermNode::TypeAbstraction {
                name: name.clone(),
                kind: kind.clone(),
                body: self.term_at(body, depth + 1)?,
            },
            SRefinementAbstraction { name, sort, body } => TermNode::RefinementAbstraction {
                name: name.clone(),
                sort: self.type_at(sort, &[], depth + 1)?,
                body: self.term_at(body, depth + 1)?,
            },
            _ => return Err(LowerError::Assertion),
        };
        Ok(Term::new(node, t.loc.clone()))
    }
    pub fn lower_context(&mut self, ctx: &ElaborationScope) -> Result<Scope<Type>> {
        let mut entries = vec![];
        for e in ctx.entries.entries() {
            let name = e.name();
            let data = match e.data() {
                BinderData::Variable(t) => BinderData::Variable(self.type_to_core(&t, &[])?),
                BinderData::Uninterpreted(t) => BinderData::Uninterpreted(
                    uninterpreted_binder_type(self.type_to_core(&t, &[])?)?,
                ),
                BinderData::TypeVariable(k) => BinderData::TypeVariable(k),
                BinderData::TypeConstructor {
                    args,
                    rforalls,
                    linear,
                    arg_kinds,
                    is_typeclass,
                } => BinderData::TypeConstructor {
                    args,
                    rforalls: rforalls
                        .into_iter()
                        .map(|(n, t)| Ok((n, self.type_to_core(&t, &[])?)))
                        .collect::<Result<_>>()?,
                    linear,
                    arg_kinds,
                    is_typeclass,
                },
                _ => return Err(LowerError::Assertion),
            };
            entries.push(Binder::new(name, data));
        }
        core_bind::ensure_builtin_entries(&mut entries);
        Ok(Scope::new(entries))
    }
    /// Driver ordering includes a first context lowering for refinement-call
    /// precondition checks, whose execution is still a later stage. This API
    /// represents the lowering-only seam; the caller must carry out the
    /// precondition and refinement execution stages before product verification.
    pub fn lower_bound(&mut self, ctx: &ElaborationScope, t: &STerm) -> Result<Lowered> {
        let ctx = self.lower_context(ctx)?;
        let term = self.lower_to_core(t)?;
        let (ctx, term) =
            core_bind::bind_ids(&ctx, &term, self.fresh).map_err(|_| LowerError::Binding)?;
        Ok(Lowered {
            ctx,
            term: core_bind::populate_mutual_companions(&term),
        })
    }
}
pub struct Lowered {
    pub ctx: Scope<Type>,
    pub term: Term,
}
pub fn basic_type(t: &Type) -> Result<Type> {
    match &*t.node {
        TypeNode::Var { name } if matches!(name.pretty(), "Int" | "Bool") => {
            Err(LowerError::Assertion)
        }
        TypeNode::Constructor { .. } | TypeNode::Var { .. } => Ok(t.clone()),
        TypeNode::Refined { base, .. } => basic_type(base),
        TypeNode::Top => Ok(Type::builtin("Unit")),
        _ => Err(LowerError::Assertion),
    }
}
pub fn uninterpreted_binder_type(t: Type) -> Result<Type> {
    match &*t.node {
        TypeNode::Polymorphism { name, kind, body } => Ok(Type::new(
            TypeNode::Polymorphism {
                name: name.clone(),
                kind: kind.clone(),
                body: uninterpreted_binder_type(body.clone())?,
            },
            default_location(),
        )),
        TypeNode::RefinementPolymorphism { body, .. } => uninterpreted_binder_type(body.clone()),
        TypeNode::Abstraction { .. } => Ok(t),
        _ => Err(LowerError::Assertion),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        ast::LiquidNode,
        surface_transform::{parse_expression, parse_type},
    };
    #[test]
    fn lower_horn_uses_complete_ordered_dependent_scope() {
        let mut f = FreshCounter::default();
        let ty = parse_type("(x:Int)->(y:Bool)->{v:Int | ?h v}", "test.ae", &mut f).unwrap();
        let r = ConstructorRegistry::default();
        let ty = Lowerer::new(&mut f, &r).type_to_core(&ty, &[]).unwrap();
        let TypeNode::Abstraction {
            var_name: x,
            result,
            ..
        } = &*ty.node
        else {
            panic!("outer arrow")
        };
        let TypeNode::Abstraction {
            var_name: y,
            result,
            ..
        } = &*result.node
        else {
            panic!("inner arrow")
        };
        let TypeNode::Refined {
            name: v,
            refinement,
            ..
        } = &*result.node
        else {
            panic!("refined")
        };
        let LiquidNode::Horn { argtypes, .. } = &*refinement.node else {
            panic!("horn")
        };
        assert_eq!(argtypes.len(), 3);
        for ((a, t), (name, base)) in argtypes.iter().zip([(x, "Int"), (y, "Bool"), (v, "Int")]) {
            assert!(matches!(&*a.node,LiquidNode::Var{name:n} if n==name));
            assert!(t.source_eq(&Type::builtin(base)));
        }
        assert!(ty.valid());
    }
    #[test]
    fn higher_order_surface_predicate_is_not_a_proof() {
        let mut f = FreshCounter::default();
        let ty = parse_type("{x:Int | fun y => y}", "test.ae", &mut f).unwrap();
        let r = ConstructorRegistry::default();
        let ty = Lowerer::new(&mut f, &r).type_to_core(&ty, &[]).unwrap();
        assert!(
            matches!(&*ty.node,TypeNode::Refined{refinement,..} if matches!(&*refinement.node,LiquidNode::Unliquefiable))
        );
        assert!(!ty.valid());
    }
    #[test]
    fn surface_application_and_core_application_have_different_head_locations() {
        let mut f = FreshCounter::default();
        let r = ConstructorRegistry::default();
        let t = parse_expression("f 1 2", "test.ae", &mut f).unwrap();
        let mut l = Lowerer::new(&mut f, &r);
        let s = l.liquefy(&t, &[]).unwrap().unwrap();
        let core = l.lower_to_core(&t).unwrap();
        let c = core_liquid::liquefy(&core, &r).unwrap().unwrap();
        assert!(s.source_eq(&c));
        assert_ne!(s.loc, c.loc);
    }
    #[test]
    fn uninterpreted_preserves_type_forall_and_erases_refinement_forall() {
        let mut f = FreshCounter::default();
        let r = ConstructorRegistry::default();
        let t = parse_type(
            "forall a:B, forall <p:a -> Bool>, (x:a<p>)->a<p>",
            "test.ae",
            &mut f,
        )
        .unwrap();
        let t = Lowerer::new(&mut f, &r).type_to_core(&t, &[]).unwrap();
        let t = uninterpreted_binder_type(t).unwrap();
        assert!(
            matches!(&*t.node,TypeNode::Polymorphism{body,..} if matches!(&*body.node,TypeNode::Abstraction{..}))
        );
    }
}
