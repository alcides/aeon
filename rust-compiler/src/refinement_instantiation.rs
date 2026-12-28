//! Abstract-refinement application before constraint solving. An implicit
//! application introduces Horn slots, never an assumed successful predicate.
use crate::{
    ast::{
        Liquid, LiquidNode, Literal, Predicate, Term, TermNode, Type, TypeNode, default_location,
    },
    core_liquid,
    core_typing::{Result, TypingError},
    inductives::ConstructorRegistry,
    name::{FreshCounter, Name},
    well_formed::predicate_domains,
};

pub enum Replacement<'a> {
    Predicate(&'a Predicate),
    Lambda(&'a Term),
    Horn { sort: &'a Type, name: &'a Name },
}
pub struct Instantiation<'a> {
    pub target: &'a Name,
    pub replacement: Replacement<'a>,
    pub fresh: &'a mut FreshCounter,
    pub registry: &'a ConstructorRegistry,
}
impl Instantiation<'_> {
    pub fn liquid(&mut self, l: &Liquid) -> Result<Liquid> {
        self.liquid_at(l, 0)
    }
    fn liquid_at(&mut self, l: &Liquid, depth: usize) -> Result<Liquid> {
        if depth > 512 {
            return Err(TypingError::ResourceLimit);
        }
        let node = match &*l.node {
            LiquidNode::Literal { .. } | LiquidNode::Var { .. } => return Ok(l.clone()),
            LiquidNode::App { fun, args } => {
                if fun == self.target {
                    match self.replacement {
                        Replacement::Horn { sort, name } => {
                            let domains = predicate_domains(sort);
                            let mut argtypes = Vec::with_capacity(args.len());
                            for (i, a) in args.iter().enumerate() {
                                let domain = domains[i.min(domains.len() - 1)].base();
                                if !domain.is_base() {
                                    return Err(TypingError::Assertion);
                                }
                                argtypes.push((a.clone(), domain));
                            }
                            let out = Liquid::new(
                                LiquidNode::Horn {
                                    name: name.clone(),
                                    argtypes,
                                },
                                l.loc.clone(),
                            );
                            if !horn_literals_valid(&out) {
                                return Err(TypingError::Assertion);
                            }
                            return Ok(out);
                        }
                        Replacement::Predicate(p) if !args.is_empty() => {
                            let args = args
                                .iter()
                                .map(|a| self.liquid_at(a, depth + 1))
                                .collect::<Result<Vec<_>>>()?;
                            return Ok(p.apply(&args, self.fresh)?);
                        }
                        Replacement::Lambda(t) if !args.is_empty() => {
                            let mut params = vec![];
                            let mut body = t;
                            for _ in args {
                                if let TermNode::Abstraction {
                                    var_name,
                                    body: next,
                                } = &*body.node
                                {
                                    params.push(var_name.clone());
                                    body = next;
                                } else {
                                    break;
                                }
                            }
                            if params.len() == args.len()
                                && let Some(body) = core_liquid::liquefy(
                                    &core_liquid::inline_lets(body)?,
                                    self.registry,
                                )?
                            {
                                let arguments = args
                                    .iter()
                                    .map(|a| self.liquid_at(a, depth + 1))
                                    .collect::<Result<Vec<_>>>()?;
                                return Ok(Predicate {
                                    parameters: params,
                                    body,
                                    implicit: false,
                                }
                                .apply(&arguments, self.fresh)?);
                            }
                        }
                        _ => {}
                    }
                }
                LiquidNode::App {
                    fun: fun.clone(),
                    args: args
                        .iter()
                        .map(|a| self.liquid_at(a, depth + 1))
                        .collect::<Result<_>>()?,
                }
            }
            LiquidNode::Horn { name, argtypes } => LiquidNode::Horn {
                name: name.clone(),
                argtypes: argtypes
                    .iter()
                    .map(|(a, t)| Ok((self.liquid_at(a, depth + 1)?, t.clone())))
                    .collect::<Result<_>>()?,
            },
            _ => return Err(TypingError::Assertion),
        };
        let out = Liquid::new(node, l.loc.clone());
        if !horn_literals_valid(&out) {
            return Err(TypingError::Assertion);
        }
        Ok(out)
    }
    pub fn predicate(&mut self, p: &Predicate) -> Result<Predicate> {
        if p.parameters.contains(self.target) {
            return Ok(p.clone());
        }
        let mut p = p.clone();
        if p.parameters.is_empty()
            && matches!(&*p.body.node, LiquidNode::Var{name} if name == self.target)
        {
            match self.replacement {
                Replacement::Predicate(replacement) => return Ok(replacement.clone()),
                Replacement::Lambda(term) => {
                    return Ok(core_liquid::predicate_from_term(term, self.registry)?);
                }
                Replacement::Horn { sort, .. } => {
                    p.parameters = predicate_domains(sort)
                        .iter()
                        .map(|_| Name::new("predicate_arg", self.fresh.fresh()))
                        .collect();
                    p.body = Liquid::new(
                        LiquidNode::App {
                            fun: self.target.clone(),
                            args: p.parameters.iter().cloned().map(Liquid::variable).collect(),
                        },
                        Some(default_location()),
                    );
                }
            }
        }
        Ok(Predicate {
            parameters: p.parameters,
            body: self.liquid(&p.body)?,
            implicit: false,
        })
    }
    pub fn ty(&mut self, t: &Type) -> Result<Type> {
        self.type_at(t, 0)
    }
    fn type_at(&mut self, t: &Type, depth: usize) -> Result<Type> {
        if depth > 512 {
            return Err(TypingError::ResourceLimit);
        }
        let mut rec = |t: &Type| self.type_at(t, depth + 1);
        let node = match &*t.node {
            TypeNode::Top | TypeNode::Var { .. } => return Ok(t.clone()),
            TypeNode::Abstraction {
                var_name,
                var_type,
                result,
                multiplicity,
            } => TypeNode::Abstraction {
                var_name: var_name.clone(),
                var_type: rec(var_type)?,
                result: rec(result)?,
                multiplicity: *multiplicity,
            },
            TypeNode::Refined {
                name,
                base,
                refinement,
            } => {
                let base = rec(base)?;
                if !base.is_base() {
                    return Err(TypingError::Assertion);
                }
                TypeNode::Refined {
                    name: name.clone(),
                    base,
                    refinement: self.liquid(refinement)?,
                }
            }
            TypeNode::Polymorphism { name, kind, body } => TypeNode::Polymorphism {
                name: name.clone(),
                kind: kind.clone(),
                body: rec(body)?,
            },
            TypeNode::RefinementPolymorphism { name, sort, body } => {
                TypeNode::RefinementPolymorphism {
                    name: name.clone(),
                    sort: rec(sort)?,
                    body: rec(body)?,
                }
            }
            TypeNode::Constructor {
                name,
                args,
                refinements,
            } => {
                let args = args.iter().map(&mut rec).collect::<Result<_>>()?;
                TypeNode::Constructor {
                    name: name.clone(),
                    args,
                    refinements: refinements
                        .iter()
                        .map(|p| self.predicate(p))
                        .collect::<Result<_>>()?,
                }
            }
            TypeNode::Existential { binders, body } => TypeNode::Existential {
                binders: binders
                    .iter()
                    .map(|(n, t)| Ok((n.clone(), rec(t)?)))
                    .collect::<Result<_>>()?,
                body: rec(body)?,
            },
        };
        Ok(Type::new(node, t.loc.clone()))
    }
}

fn horn_literals_valid(l: &Liquid) -> bool {
    let LiquidNode::Horn { argtypes, .. } = &*l.node else {
        return true;
    };
    argtypes.iter().all(|(a, t)| match &*a.node {
        LiquidNode::Literal { literal } => t.source_eq(&Type::builtin(match literal {
            Literal::Bool(_) => "Bool",
            Literal::Int(_) => "Int",
            Literal::Float(_) => "Float",
            Literal::String(_) => "String",
            Literal::Unit => "Unit",
        })),
        _ => true,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::core_typing::{abstraction, app};
    #[test]
    fn explicit_is_simultaneous_and_implicit_uses_original_slots() {
        let target = Name::new("p", 22);
        let x = Name::new("x", 77);
        let y = Name::new("y", 78);
        let h = Name::new("h", 79);
        let l = app(
            target.clone(),
            vec![Liquid::variable(y.clone()), Liquid::variable(x.clone())],
        );
        let p = Predicate {
            parameters: vec![x.clone(), y.clone()],
            body: app(
                Name::new("<", 0),
                vec![Liquid::variable(x.clone()), Liquid::variable(y.clone())],
            ),
            implicit: false,
        };
        let registry = ConstructorRegistry::default();
        let mut fresh = FreshCounter::default();
        let out = Instantiation {
            target: &target,
            replacement: Replacement::Predicate(&p),
            fresh: &mut fresh,
            registry: &registry,
        }
        .liquid(&l)
        .unwrap();
        assert_eq!(
            out,
            app(
                Name::new("<", 0),
                vec![Liquid::variable(y.clone()), Liquid::variable(x.clone())]
            )
        );
        let i = Type::builtin("Int");
        let sort = abstraction(
            x.clone(),
            i.clone(),
            abstraction(y.clone(), i.clone(), Type::builtin("Bool")),
        );
        let nested = app(target.clone(), vec![l.clone(), Liquid::variable(x)]);
        let out = Instantiation {
            target: &target,
            replacement: Replacement::Horn {
                sort: &sort,
                name: &h,
            },
            fresh: &mut fresh,
            registry: &registry,
        }
        .liquid(&nested)
        .unwrap();
        let LiquidNode::Horn { argtypes, .. } = &*out.node else {
            panic!()
        };
        assert_eq!(argtypes[0], (l, i));
    }
}
