//! Core normalization and liquid conversion shared by parsing, datatype
//! predicate lowering and subsequent verification. Registry evidence allows
//! guarded recursor projections; it does not assert constructor equations.
use crate::{
    ast::{
        AstError, Liquid, LiquidNode, Literal, Predicate, Term, TermNode, Type, TypeNode,
        default_location,
    },
    inductives::ConstructorRegistry,
    name::Name,
};
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum CoreLiquidError {
    Assertion,
    ValueError(String),
    UnableToLiquefy,
    ResourceLimit,
}
impl From<AstError> for CoreLiquidError {
    fn from(e: AstError) -> Self {
        match e {
            AstError::AssertionError => Self::Assertion,
            AstError::ValueError => Self::ValueError("Invalid predicate".into()),
        }
    }
}
pub type Result<T, E = CoreLiquidError> = std::result::Result<T, E>;
struct Budget(std::cell::Cell<usize>);
impl Budget {
    fn new() -> Self {
        Self(std::cell::Cell::new(100_000))
    }
    fn tick(&self, depth: usize) -> Result<()> {
        if depth > 512 || self.0.get() == 0 {
            return Err(CoreLiquidError::ResourceLimit);
        }
        self.0.set(self.0.get() - 1);
        Ok(())
    }
}

fn substitute(
    t: &Term,
    replacement: &Term,
    target: &Name,
    depth: usize,
    budget: &Budget,
) -> Result<Term, CoreLiquidError> {
    budget.tick(depth)?;
    use TermNode::*;
    let go = |x: &Term| substitute(x, replacement, target, depth + 1, budget);
    let n = match &*t.node {
        Var { name } | Hole { name } => {
            return Ok(if name == target {
                replacement.clone()
            } else {
                t.clone()
            });
        }
        Literal { .. } | ImplicitRefinementHole { .. } => return Ok(t.clone()),
        Application { fun, arg } => Application {
            fun: go(fun)?,
            arg: go(arg)?,
        },
        Abstraction { var_name, body } => {
            if var_name == target {
                return Ok(t.clone());
            } else {
                Abstraction {
                    var_name: var_name.clone(),
                    body: go(body)?,
                }
            }
        }
        Let {
            var_name,
            var_value,
            body,
            multiplicity,
        } => {
            let (value, b) = if var_name == target {
                (var_value.clone(), body.clone())
            } else {
                (go(var_value)?, go(body)?)
            };
            Let {
                var_name: var_name.clone(),
                var_value: value,
                body: b,
                multiplicity: *multiplicity,
            }
        }
        Rec {
            var_name,
            var_type,
            var_value,
            body,
            decreasing_by,
            multiplicity,
            mutual_group_id,
            companions,
        } => {
            let (value, b) = if var_name == target {
                (var_value.clone(), body.clone())
            } else {
                (go(var_value)?, go(body)?)
            };
            Rec {
                var_name: var_name.clone(),
                var_type: var_type.clone(),
                var_value: value,
                body: b,
                decreasing_by: decreasing_by.clone(),
                multiplicity: *multiplicity,
                mutual_group_id: mutual_group_id.clone(),
                companions: companions.clone(),
            }
        }
        Annotation { expr, ty } => Annotation {
            expr: go(expr)?,
            ty: ty.clone(),
        },
        If {
            cond,
            then,
            otherwise,
        } => If {
            cond: go(cond)?,
            then: go(then)?,
            otherwise: go(otherwise)?,
        },
        TypeApplication { body, ty } => TypeApplication {
            body: go(body)?,
            ty: ty.clone(),
        },
        TypeAbstraction { name, kind, body } => TypeAbstraction {
            name: name.clone(),
            kind: kind.clone(),
            body: go(body)?,
        },
        RefinementAbstraction { name, sort, body } => RefinementAbstraction {
            name: name.clone(),
            sort: sort.clone(),
            body: go(body)?,
        },
        RefinementApplication { body, refinement } => RefinementApplication {
            body: go(body)?,
            refinement: go(refinement)?,
        },
    };
    Ok(Term::new(n, t.loc.clone()))
}
fn inline(t: &Term, depth: usize, budget: &Budget) -> Result<Term, CoreLiquidError> {
    budget.tick(depth)?;
    use TermNode::*;
    let go = |x: &Term| inline(x, depth + 1, budget);
    let n = match &*t.node {
        Let {
            var_name,
            var_value,
            body,
            ..
        }
        | Rec {
            var_name,
            var_value,
            body,
            ..
        } => return go(&substitute(body, var_value, var_name, depth + 1, budget)?),
        Application { fun, arg } => {
            let f = if let Annotation { expr, .. } = &*fun.node {
                expr
            } else {
                fun
            };
            if let Abstraction { var_name, body } = &*f.node {
                return go(&substitute(body, arg, var_name, depth + 1, budget)?);
            }
            Application {
                fun: go(fun)?,
                arg: go(arg)?,
            }
        }
        Abstraction { var_name, body } => Abstraction {
            var_name: var_name.clone(),
            body: go(body)?,
        },
        If {
            cond,
            then,
            otherwise,
        } => If {
            cond: go(cond)?,
            then: go(then)?,
            otherwise: go(otherwise)?,
        },
        TypeApplication { body, ty } => {
            if let TypeAbstraction { name, body, .. } = &*body.node {
                return go(&substitute_type_in_term(body, ty, name, depth + 1, budget)?);
            }
            TypeApplication {
                body: go(body)?,
                ty: ty.clone(),
            }
        }
        _ => return Ok(t.clone()),
    };
    Ok(Term::new(n, t.loc.clone()))
}
fn substitute_type(
    t: &Type,
    rep: &Type,
    name: &Name,
    depth: usize,
    budget: &Budget,
) -> Result<Type, CoreLiquidError> {
    budget.tick(depth)?;
    use TypeNode::*;
    let go = |x: &Type| substitute_type(x, rep, name, depth + 1, budget);
    let n = match &*t.node {
        Var { name: n } => {
            if matches!(n.pretty(), "Int" | "Bool") {
                return Err(CoreLiquidError::Assertion);
            }
            return Ok(if n == name { rep.clone() } else { t.clone() });
        }
        Refined {
            name,
            base,
            refinement,
        } => Refined {
            name: name.clone(),
            base: go(base)?,
            refinement: refinement.clone(),
        },
        Abstraction {
            var_name,
            var_type,
            result,
            multiplicity,
        } => Abstraction {
            var_name: var_name.clone(),
            var_type: go(var_type)?,
            result: go(result)?,
            multiplicity: *multiplicity,
        },
        Existential { binders, body } => {
            if matches!(&*body.node, Existential { .. }) {
                return Err(CoreLiquidError::Assertion);
            }
            let binders = binders
                .iter()
                .map(|(n, t)| Ok((n.clone(), go(t)?)))
                .collect::<Result<_>>()?;
            let body = go(body)?;
            if matches!(&*body.node, Existential { .. }) {
                return Err(CoreLiquidError::Assertion);
            }
            Existential { binders, body }
        }
        Polymorphism {
            name: n,
            kind,
            body,
        } => {
            if n == name {
                return Ok(t.clone());
            } else {
                Polymorphism {
                    name: n.clone(),
                    kind: kind.clone(),
                    body: go(body)?,
                }
            }
        }
        RefinementPolymorphism {
            name: n,
            sort,
            body,
        } => RefinementPolymorphism {
            name: n.clone(),
            sort: go(sort)?,
            body: go(body)?,
        },
        Constructor {
            name: n,
            args,
            refinements,
        } => {
            let mut new_args = args.iter().map(go).collect::<Result<Vec<_>, _>>()?;
            let n = if n == name {
                let actual = rep.base();
                match &*actual.node {
                    Constructor { name, args, .. } => {
                        let mut prefix = args.clone();
                        prefix.append(&mut new_args);
                        new_args = prefix;
                        name.clone()
                    }
                    Var { name } => name.clone(),
                    _ => {
                        return Err(CoreLiquidError::ValueError(format!(
                            "Cannot apply type arguments to {actual}"
                        )));
                    }
                }
            } else {
                n.clone()
            };
            let refinements = if let TypeNode::Constructor { name: old, .. } = &*t.node {
                if old == name {
                    refinements.clone()
                } else {
                    refinements
                        .iter()
                        .map(|p| {
                            Ok(Predicate {
                                parameters: p.parameters.clone(),
                                body: map_predicate_types(&p.body, rep, name, depth + 1, budget)?,
                                implicit: p.implicit,
                            })
                        })
                        .collect::<Result<_, CoreLiquidError>>()?
                }
            } else {
                unreachable!()
            };
            Constructor {
                name: n,
                args: new_args,
                refinements,
            }
        }
        Top => return Err(CoreLiquidError::Assertion),
    };
    Ok(Type::new(n, t.loc.clone()))
}
fn substitute_type_in_term(
    t: &Term,
    rep: &Type,
    name: &Name,
    depth: usize,
    budget: &Budget,
) -> Result<Term, CoreLiquidError> {
    budget.tick(depth)?;
    use TermNode::*;
    let go = |x: &Term| substitute_type_in_term(x, rep, name, depth + 1, budget);
    let typ = |x: &Type| substitute_type(x, rep, name, depth + 1, budget);
    let n = match &*t.node {
        Literal { .. } | Var { .. } | Hole { .. } | ImplicitRefinementHole { .. } => {
            return Ok(t.clone());
        }
        Application { fun, arg } => Application {
            fun: go(fun)?,
            arg: go(arg)?,
        },
        Abstraction { var_name, body } => Abstraction {
            var_name: var_name.clone(),
            body: go(body)?,
        },
        Let {
            var_name,
            var_value,
            body,
            multiplicity,
        } => Let {
            var_name: var_name.clone(),
            var_value: go(var_value)?,
            body: go(body)?,
            multiplicity: *multiplicity,
        },
        Rec {
            var_name,
            var_type,
            var_value,
            body,
            decreasing_by,
            multiplicity,
            mutual_group_id,
            companions,
        } => Rec {
            var_name: var_name.clone(),
            var_type: typ(var_type)?,
            var_value: go(var_value)?,
            body: go(body)?,
            decreasing_by: decreasing_by.clone(),
            multiplicity: *multiplicity,
            mutual_group_id: mutual_group_id.clone(),
            companions: companions.clone(),
        },
        Annotation { expr, ty } => Annotation {
            expr: go(expr)?,
            ty: typ(ty)?,
        },
        If {
            cond,
            then,
            otherwise,
        } => If {
            cond: go(cond)?,
            then: go(then)?,
            otherwise: go(otherwise)?,
        },
        TypeAbstraction {
            name: n,
            kind,
            body,
        } => TypeAbstraction {
            name: n.clone(),
            kind: kind.clone(),
            body: go(body)?,
        },
        TypeApplication { body, ty } => TypeApplication {
            body: go(body)?,
            ty: typ(ty)?,
        },
        RefinementApplication { body, refinement } => RefinementApplication {
            body: go(body)?,
            refinement: go(refinement)?,
        },
        RefinementAbstraction { name, sort, body } => RefinementAbstraction {
            name: name.clone(),
            sort: typ(sort)?,
            body: go(body)?,
        },
    };
    Ok(Term::new(n, t.loc.clone()))
}
fn map_predicate_types(
    l: &Liquid,
    rep: &Type,
    name: &Name,
    depth: usize,
    budget: &Budget,
) -> Result<Liquid> {
    budget.tick(depth)?;
    let rec = |l: &Liquid| map_predicate_types(l, rep, name, depth + 1, budget);
    let node = match &*l.node {
        LiquidNode::Horn { name: n, argtypes } => {
            let mut out = vec![];
            for (a, t) in argtypes {
                let t = substitute_type(t, rep, name, depth + 1, budget)?;
                out.push((rec(a)?, t.base().clone()));
            }
            LiquidNode::Horn {
                name: n.clone(),
                argtypes: out,
            }
        }
        LiquidNode::App { fun, args } => LiquidNode::App {
            fun: fun.clone(),
            args: args.iter().map(rec).collect::<Result<_>>()?,
        },
        _ => return Ok(l.clone()),
    };
    Ok(Liquid::new(node, l.loc.clone()))
}
pub fn inline_lets(t: &Term) -> Result<Term> {
    inline(t, 0, &Budget::new())
}
pub fn substitute_term(t: &Term, replacement: &Term, target: &Name) -> Result<Term> {
    substitute(t, replacement, target, 0, &Budget::new())
}
pub fn substitute_vartype(t: &Type, replacement: &Type, target: &Name) -> Result<Type> {
    substitute_type(t, replacement, target, 0, &Budget::new())
}
pub fn substitute_vartype_in_term(t: &Term, replacement: &Type, target: &Name) -> Result<Term> {
    substitute_type_in_term(t, replacement, target, 0, &Budget::new())
}
pub fn liquefy(t: &Term, registry: &ConstructorRegistry) -> Result<Option<Liquid>> {
    Liquefier {
        registry,
        budget: Budget::new(),
    }
    .liquefy_at(t, 0)
}
pub fn predicate_from_term(t: &Term, registry: &ConstructorRegistry) -> Result<Predicate> {
    if let TermNode::ImplicitRefinementHole { name } = &*t.node {
        return Ok(Predicate {
            parameters: vec![],
            body: Liquid::variable(name.clone()),
            implicit: true,
        });
    }
    let mut parameters = vec![];
    let mut t = t;
    while let TermNode::Abstraction { var_name, body } = &*t.node {
        parameters.push(var_name.clone());
        t = body;
    }
    let body = liquefy(&inline_lets(t)?, registry)?.ok_or_else(|| {
        CoreLiquidError::ValueError("Datatype arguments must be logical predicates".into())
    })?;
    Ok(Predicate {
        parameters,
        body,
        implicit: false,
    })
}
/// Internal datatype operation parser mirrors the reference's qualified
/// constructor index encoding. Invalid strings are explicitly rejected.
pub fn datatype_operation(name: &Name) -> Result<Option<(&str, &str, num_bigint::BigInt)>> {
    let parts = name.pretty().split(':').collect::<Vec<_>>();
    if name.id() == &0.into() && parts.len() == 3 && matches!(parts[0], "$is" | "$field") {
        let i = parts[2]
            .trim()
            .parse()
            .map_err(|_| CoreLiquidError::ValueError("Invalid datatype operation index".into()))?;
        Ok(Some((parts[0], parts[1], i)))
    } else {
        Ok(None)
    }
}
struct Liquefier<'a> {
    registry: &'a ConstructorRegistry,
    budget: Budget,
}
impl Liquefier<'_> {
    fn tick(&self, depth: usize) -> Result<()> {
        self.budget.tick(depth)
    }
    fn liquefy_at(&mut self, t: &Term, depth: usize) -> Result<Option<Liquid>> {
        self.tick(depth)?;
        let t = inline(t, depth + 1, &self.budget)?;
        use TermNode::*;
        let loc = Some(t.loc.clone());
        let node = match &*t.node {
            Literal { literal, ty } => {
                let TypeNode::Constructor { name, .. } = &*ty.node else {
                    return Err(CoreLiquidError::UnableToLiquefy);
                };
                if name.pretty() == "Array" {
                    return Ok(None);
                }
                if name.id() != &0.into() {
                    return Err(CoreLiquidError::UnableToLiquefy);
                }
                let literal = if name.pretty() == "Unit" {
                    crate::ast::Literal::Unit
                } else {
                    checked_literal(
                        name.pretty(),
                        &literal.scalar().ok_or_else(|| match name.pretty() {
                            "Int" | "Float" | "Bool" | "String" => CoreLiquidError::Assertion,
                            _ => CoreLiquidError::UnableToLiquefy,
                        })?,
                    )?
                };
                LiquidNode::Literal { literal }
            }
            Var { name } => LiquidNode::Var { name: name.clone() },
            Hole { name } => LiquidNode::Horn {
                name: name.clone(),
                argtypes: vec![],
            },
            Application { .. } => {
                if let Some(l) = self.eliminator(&t, depth + 1)? {
                    return Ok(Some(l));
                }
                return self.uncurry(&t, depth + 1);
            }
            TypeAbstraction { body, .. }
            | RefinementAbstraction { body, .. }
            | TypeApplication { body, .. }
            | RefinementApplication { body, .. } => return self.liquefy_at(body, depth + 1),
            Annotation { expr, .. } => return self.liquefy_at(expr, depth + 1),
            Let {
                var_name,
                var_value,
                body,
                ..
            }
            | Rec {
                var_name,
                var_value,
                body,
                ..
            } => {
                let v = self.liquefy_at(var_value, depth + 1)?;
                let b = self.liquefy_at(body, depth + 1)?;
                return if let (Some(v), Some(b)) = (v, b) {
                    Ok(Some(b.substitute(&v, var_name)?))
                } else {
                    Ok(None)
                };
            }
            If {
                cond,
                then,
                otherwise,
            } => {
                let c = self.liquefy_at(cond, depth + 1)?;
                let a = self.liquefy_at(then, depth + 1)?;
                let b = self.liquefy_at(otherwise, depth + 1)?;
                let (Some(c), Some(a), Some(b)) = (c, a, b) else {
                    return Ok(None);
                };
                LiquidNode::App {
                    fun: Name::new("ite", 0),
                    args: vec![c, a, b],
                }
            }
            Abstraction { .. } => return Ok(None),
            ImplicitRefinementHole { .. } => return Err(CoreLiquidError::UnableToLiquefy),
        };
        Ok(Some(Liquid::new(node, loc)))
    }
    fn uncurry(&mut self, t: &Term, depth: usize) -> Result<Option<Liquid>> {
        let mut args = vec![];
        let mut head = t;
        loop {
            self.tick(depth)?;
            match &*head.node {
                TermNode::Application { fun, arg } => {
                    let Some(a) = self.liquefy_at(arg, depth + 1)? else {
                        return Ok(None);
                    };
                    args.push(a);
                    head = fun;
                }
                TermNode::TypeApplication { body, .. }
                | TermNode::RefinementApplication { body, .. } => head = body,
                _ => break,
            }
        }
        args.reverse();
        let Some(l) = self.liquefy_at(head, depth + 1)? else {
            return Ok(None);
        };
        if let LiquidNode::Var { name } = &*l.node {
            Ok(Some(Liquid::new(
                LiquidNode::App {
                    fun: name.clone(),
                    args,
                },
                l.loc.clone(),
            )))
        } else {
            Ok(None)
        }
    }
    /// Registry-driven guarded datatype eliminator conversion. Project only
    /// the actual declared fields, never apply a function-valued selector.
    fn eliminator(&mut self, t: &Term, depth: usize) -> Result<Option<Liquid>> {
        let mut args = vec![];
        let mut head = t;
        loop {
            self.tick(depth)?;
            match &*head.node {
                TermNode::Application { fun, arg } => {
                    args.push(arg);
                    head = fun;
                }
                TermNode::TypeApplication { body, .. }
                | TermNode::RefinementApplication { body, .. } => head = body,
                TermNode::Annotation { expr, .. } => head = expr,
                _ => break,
            }
        }
        let TermNode::Var { name } = &*head.node else {
            return Ok(None);
        };
        let Some(datatype) = name.pretty().strip_suffix("_rec") else {
            return Ok(None);
        };
        let Some(ctors) = self.registry.constructor_order(datatype) else {
            return Ok(None);
        };
        if args.len() != ctors.len() + 1 {
            return Ok(None);
        }
        args.reverse();
        let Some(scrutinee) = self.liquefy_at(args[0], depth + 1)? else {
            return Ok(None);
        };
        let mut branches = vec![];
        for (ctor, handler) in ctors.iter().zip(&args[1..]) {
            let mut handler = *handler;
            let fields = self.registry.constructor_fields(ctor).unwrap_or_default();
            let mut binders = vec![];
            for _ in fields {
                while let TermNode::Annotation { expr, .. } = &*handler.node {
                    handler = expr
                }
                let TermNode::Abstraction { var_name, body } = &*handler.node else {
                    return Ok(None);
                };
                binders.push(var_name.clone());
                handler = body;
            }
            let Some(mut body) = self.liquefy_at(handler, depth + 1)? else {
                return Ok(None);
            };
            let mut queue = vec![&body];
            while let Some(node) = queue.pop() {
                self.tick(depth)?;
                if let LiquidNode::App { fun, args } = &*node.node {
                    if binders.contains(fun) {
                        return Ok(None);
                    }
                    queue.extend(args.iter());
                }
            }
            for (i, binder) in binders.iter().enumerate() {
                let selector = app(
                    Name::new(&format!("$field:{ctor}:{i}"), 0),
                    vec![scrutinee.clone()],
                );
                body = body.substitute(&selector, binder)?;
            }
            branches.push((
                app(
                    Name::new(&format!("$is:{ctor}:0"), 0),
                    vec![scrutinee.clone()],
                ),
                body,
            ));
        }
        let Some((_, mut result)) = branches.pop() else {
            return Ok(None);
        };
        for (guard, body) in branches.into_iter().rev() {
            result = app(Name::new("ite", 0), vec![guard, body, result]);
        }
        Ok(Some(result))
    }
}
fn app(fun: Name, args: Vec<Liquid>) -> Liquid {
    Liquid::new(LiquidNode::App { fun, args }, Some(default_location()))
}
pub(crate) fn checked_literal(kind: &str, literal: &Literal) -> Result<Literal> {
    match (kind, literal) {
        ("Unit", _) => Ok(Literal::Unit),
        ("Bool", Literal::Bool(_))
        | ("Int", Literal::Int(_) | Literal::Bool(_))
        | ("Float", Literal::Float(_))
        | ("String", Literal::String(_)) => Ok(literal.clone()),
        ("Bool" | "Int" | "Float" | "String", _) => Err(CoreLiquidError::Assertion),
        _ => Err(CoreLiquidError::UnableToLiquefy),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::core_parser::parse_term;
    #[test]
    fn constructor_eliminator_respects_guard_and_field_order() {
        let mut r = ConstructorRegistry::default();
        r.groups
            .insert("Box".into(), vec!["Box_none".into(), "Box_some".into()]);
        r.fields.insert("Box_none".into(), vec![]);
        r.fields.insert("Box_some".into(), vec!["Int".into()]);
        let t = parse_term("Box_rec b 0 (fun x => x + 1)").unwrap();
        let result = liquefy(&t, &r).unwrap().unwrap();
        let LiquidNode::App { fun, args } = &*result.node else {
            panic!("eliminator")
        };
        assert_eq!(fun.pretty(), "ite");
        assert!(matches!(&*args[0].node,LiquidNode::App{fun,..} if fun.pretty()=="$is:Box_none:0"));
        let LiquidNode::App { args: plus, .. } = &*args[2].node else {
            panic!("branch")
        };
        assert!(
            matches!(&*plus[0].node,LiquidNode::App{fun,..} if fun.pretty()=="$field:Box_some:0")
        );
        let bad = parse_term("Box_rec b 0 (fun x => x 1)").unwrap();
        assert!(liquefy(&bad, &r).unwrap().is_none());
    }
    #[test]
    fn type_substitution_updates_datatype_predicate_horn_slots() {
        let a = Name::unresolved("a");
        let p = Predicate {
            parameters: vec![],
            body: Liquid::new(
                LiquidNode::Horn {
                    name: Name::new("k", 1),
                    argtypes: vec![(
                        Liquid::variable(Name::unresolved("x")),
                        Type::new(TypeNode::Var { name: a.clone() }, default_location()),
                    )],
                },
                Some(default_location()),
            ),
            implicit: false,
        };
        let t = Type::new(
            TypeNode::Constructor {
                name: Name::unresolved("List"),
                args: vec![],
                refinements: vec![p],
            },
            default_location(),
        );
        let t = substitute_vartype(&t, &Type::builtin("Int"), &a).unwrap();
        let TypeNode::Constructor { refinements, .. } = &*t.node else {
            panic!("constructor")
        };
        let LiquidNode::Horn { argtypes, .. } = &*refinements[0].body.node else {
            panic!("horn")
        };
        assert!(argtypes[0].1.source_eq(&Type::builtin("Int")));
    }
    #[test]
    fn normalization_budget_reports_failure_not_a_predicate() {
        let mut t = Term::new(
            TermNode::Var {
                name: Name::unresolved("v0"),
            },
            default_location(),
        );
        // Build a small source tree whose let expansion doubles at each step.
        for i in 0..22 {
            let n = Name::unresolved(&format!("v{i}"));
            let v = Term::new(
                TermNode::Var {
                    name: Name::unresolved(&format!("v{}", i + 1)),
                },
                default_location(),
            );
            let pair = Term::new(
                TermNode::Application {
                    fun: v.clone(),
                    arg: v,
                },
                default_location(),
            );
            t = Term::new(
                TermNode::Let {
                    var_name: n,
                    var_value: pair,
                    body: t,
                    multiplicity: crate::multiplicity::Multiplicity::Omega,
                },
                default_location(),
            );
        }
        // A direct tiny budget makes this check independent of machine speed.
        let budget = Budget(std::cell::Cell::new(4));
        assert_eq!(inline(&t, 0, &budget), Err(CoreLiquidError::ResourceLimit));
    }
}
