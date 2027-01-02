//! Expand abstract set formulas at the canonical SMT boundary. This mirrors
//! the frozen source's deliberately limited type environment and its single
//! shared, typed skolem; it is not a quantified set-theory replacement.
use crate::{
    ast::{Liquid, LiquidNode, Literal, Type, TypeNode, default_location},
    name::Name,
    persistent::PersistentMap,
    smt_carriers::strip_id,
    smt_prepare::Scope,
};
use serde::Serialize;
use std::{collections::HashMap, sync::Arc};

type Result<T> = std::result::Result<T, String>;
#[derive(Clone, Debug)]
pub(crate) enum SetElement {
    Concrete,
    Abstract(Type),
}
fn base(mut ty: &Type) -> &Type {
    loop {
        match &*ty.node {
            TypeNode::Refined { base, .. } => ty = base,
            TypeNode::Polymorphism { body, .. } | TypeNode::RefinementPolymorphism { body, .. } => {
                ty = body
            }
            _ => return ty,
        }
    }
}
pub(crate) fn set_element(ty: &Type) -> Option<SetElement> {
    let TypeNode::Constructor { name, args, .. } = &*base(ty).node else {
        return None;
    };
    if name.pretty() != "Set" {
        return None;
    }
    let Some(element) = args.first() else {
        return Some(SetElement::Concrete);
    };
    let element = base(element);
    if matches!(&*element.node,TypeNode::Constructor{name,args,..} if args.is_empty()&&matches!(name.pretty(),"Int"|"Bool"))
    {
        Some(SetElement::Concrete)
    } else {
        Some(SetElement::Abstract(if element.is_base() {
            element.clone()
        } else {
            Type::builtin("Int")
        }))
    }
}
fn named(name: Name, args: Vec<Type>) -> Type {
    Type::new(
        TypeNode::Constructor {
            name,
            args,
            refinements: vec![],
        },
        default_location(),
    )
}
fn set_type(args: Vec<Type>) -> Type {
    named(Name::new("Set", 0), args)
}
fn lookup<'a>(map: &'a PersistentMap<String, Type>, name: &Name) -> Option<&'a Type> {
    let s = name.to_string();
    [&s, &strip_id(&s).to_owned(), &name.pretty().to_owned()]
        .into_iter()
        .find_map(|k| map.get(k))
}
struct Budget(usize);
impl Budget {
    fn tick(&mut self, depth: usize) -> Result<()> {
        if self.0 == 0 || depth > 512 {
            return Err("abstract set macro resource limit".into());
        }
        self.0 -= 1;
        Ok(())
    }
}
impl Default for Budget {
    fn default() -> Self {
        Self(1_000_000)
    }
}
fn substitute(
    ty: &Type,
    subst: &HashMap<Name, Type>,
    budget: &mut Budget,
    depth: usize,
) -> Result<Type> {
    budget.tick(depth)?;
    let ty = base(ty);
    Ok(match &*ty.node {
        TypeNode::Var { name } => subst.get(name).cloned().unwrap_or_else(|| ty.clone()),
        TypeNode::Constructor {
            name,
            args,
            refinements,
        } => Type::new(
            TypeNode::Constructor {
                name: name.clone(),
                args: args
                    .iter()
                    .map(|a| substitute(a, subst, budget, depth + 1))
                    .collect::<Result<_>>()?,
                refinements: refinements.clone(),
            },
            default_location(),
        ),
        _ => ty.clone(),
    })
}
fn unify(
    actual: &Type,
    expected: &Type,
    subst: &mut HashMap<Name, Type>,
    budget: &mut Budget,
    depth: usize,
) -> Result<()> {
    budget.tick(depth)?;
    let (a, e) = (base(actual), base(expected));
    if let TypeNode::Var { name } = &*e.node {
        subst.entry(name.clone()).or_insert_with(|| a.clone());
        return Ok(());
    }
    if let TypeNode::Var { name } = &*a.node {
        subst.entry(name.clone()).or_insert_with(|| e.clone());
        return Ok(());
    }
    if let (
        TypeNode::Constructor {
            name: an, args: aa, ..
        },
        TypeNode::Constructor {
            name: en, args: ea, ..
        },
    ) = (&*a.node, &*e.node)
        && an.pretty() == en.pretty()
        && aa.len() == ea.len()
    {
        for (a, e) in aa.iter().zip(ea) {
            unify(a, e, subst, budget, depth + 1)?;
        }
    }
    Ok(())
}
fn apply(fun: &Type, args: &[Type], budget: &mut Budget, depth: usize) -> Result<Option<Type>> {
    let mut ty = fun;
    let mut subst = HashMap::new();
    while let TypeNode::Polymorphism { body, .. } | TypeNode::RefinementPolymorphism { body, .. } =
        &*ty.node
    {
        budget.tick(depth)?;
        ty = body;
    }
    for a in args {
        budget.tick(depth)?;
        let TypeNode::Abstraction {
            var_type, result, ..
        } = &*ty.node
        else {
            return Ok(None);
        };
        unify(a, var_type, &mut subst, budget, depth + 1)?;
        ty = result;
    }
    if matches!(*ty.node, TypeNode::Abstraction { .. }) {
        return Ok(None);
    }
    Ok(Some(substitute(base(ty), &subst, budget, depth + 1)?))
}
struct Env<'a> {
    scope: &'a Scope,
    // Retain original nodes while memoized by identity; the type does not
    // depend on a node's location, and this map is local to one expansion.
    types: HashMap<usize, (Liquid, Option<Type>)>,
    budget: Budget,
}
impl<'a> Env<'a> {
    fn new(scope: &'a Scope) -> Self {
        Self {
            scope,
            types: HashMap::new(),
            budget: Budget::default(),
        }
    }
    fn ty(&mut self, term: &Liquid, depth: usize) -> Result<Option<Type>> {
        self.budget.tick(depth)?;
        let ptr = Arc::as_ptr(&term.node) as usize;
        if let Some((_, t)) = self.types.get(&ptr) {
            return Ok(t.clone());
        }
        let ty = match &*term.node {
            LiquidNode::Var { name } if name.pretty() == "Set_empty" => Some(set_type(vec![])),
            LiquidNode::Var { name } => {
                if let Some(t) = lookup(&self.scope.variables, name) {
                    Some(t.clone())
                } else if let Some(t) = lookup(&self.scope.functions, name) {
                    Some(apply(t, &[], &mut self.budget, depth + 1)?.unwrap_or_else(|| t.clone()))
                } else {
                    None
                }
            }
            LiquidNode::App { fun, args } => {
                let args = args
                    .iter()
                    .map(|a| self.ty(a, depth + 1))
                    .collect::<Result<Vec<_>>>()?;
                match fun.pretty() {
                    "Set_empty" => Some(set_type(vec![])),
                    "Set_sng" => Some(set_type(
                        args.first()
                            .and_then(Option::as_ref)
                            .map(|t| vec![base(t).clone()])
                            .unwrap_or_default(),
                    )),
                    "Set_cup" | "Set_cap" | "Set_dif" => {
                        let mut first = None;
                        for t in args.iter().flatten() {
                            match set_element(t) {
                                Some(SetElement::Abstract(_)) => {
                                    first = Some(t.clone());
                                    break;
                                }
                                Some(SetElement::Concrete) if first.is_none() => {
                                    first = Some(t.clone());
                                }
                                _ => {}
                            }
                        }
                        Some(first.unwrap_or_else(|| set_type(vec![])))
                    }
                    "Set_mem" => Some(Type::builtin("Bool")),
                    _ => {
                        if let Some(t) = lookup(&self.scope.functions, fun)
                            && let Some(args) = args.into_iter().collect::<Option<Vec<_>>>()
                        {
                            apply(t, &args, &mut self.budget, depth + 1)?
                        } else {
                            None
                        }
                    }
                }
            }
            // Source deliberately supplies no type for literal terms.
            _ => None,
        };
        self.types.insert(ptr, (term.clone(), ty.clone()));
        Ok(ty)
    }
    fn abstract_set(&mut self, t: &Liquid, depth: usize) -> Result<bool> {
        Ok(matches!(
            self.ty(t, depth)?.as_ref().and_then(set_element),
            Some(SetElement::Abstract(_))
        ))
    }
    fn element_of(&mut self, p: &Liquid, c: &Liquid) -> Result<Option<Type>> {
        let mut pending = vec![p, c];
        while let Some(t) = pending.pop() {
            self.budget.tick(0)?;
            if let Some(SetElement::Abstract(e)) = self.ty(t, 0)?.as_ref().and_then(set_element) {
                return Ok(Some(e));
            }
            if let LiquidNode::App { args, .. } = &*t.node {
                pending.extend(args);
            }
        }
        Ok(None)
    }
}
fn op(name: &str, args: Vec<Liquid>) -> Liquid {
    Liquid::new(
        LiquidNode::App {
            fun: Name::new(name, 0),
            args,
        },
        Some(default_location()),
    )
}
fn member(
    element: &Liquid,
    container: &Liquid,
    budget: &mut Budget,
    depth: usize,
) -> Result<Liquid> {
    budget.tick(depth)?;
    Ok(match &*container.node {
        LiquidNode::Var { name } if name.pretty() == "Set_empty" => {
            Liquid::literal(Literal::Bool(false))
        }
        LiquidNode::App { fun, .. } if fun.pretty() == "Set_empty" => {
            Liquid::literal(Literal::Bool(false))
        }
        LiquidNode::App { fun, args }
            if matches!(fun.pretty(), "Set_cup" | "Set_cap" | "Set_dif") && args.len() == 2 =>
        {
            let a = member(element, &args[0], budget, depth + 1)?;
            let b = member(element, &args[1], budget, depth + 1)?;
            match fun.pretty() {
                "Set_cup" => op("||", vec![a, b]),
                "Set_cap" => op("&&", vec![a, b]),
                _ => op("&&", vec![a, op("!", vec![b])]),
            }
        }
        LiquidNode::App { fun, args } if fun.pretty() == "Set_sng" && args.len() == 1 => {
            op("==", vec![element.clone(), args[0].clone()])
        }
        _ => op("Set_mem", vec![element.clone(), container.clone()]),
    })
}
fn expand(t: &Liquid, env: &mut Env<'_>, skolem: &Liquid, depth: usize) -> Result<(Liquid, bool)> {
    env.budget.tick(depth)?;
    let LiquidNode::App { fun, args } = &*t.node else {
        return Ok((t.clone(), false));
    };
    if matches!(fun.pretty(), "==" | "!=")
        && args.len() == 2
        && (env.abstract_set(&args[0], depth + 1)? || env.abstract_set(&args[1], depth + 1)?)
    {
        let left = member(skolem, &args[0], &mut env.budget, depth + 1)?;
        let right = member(skolem, &args[1], &mut env.budget, depth + 1)?;
        let same = op("==", vec![left, right]);
        return Ok((
            if fun.pretty() == "==" {
                same
            } else {
                op("!", vec![same])
            },
            true,
        ));
    }
    if fun.pretty() == "Set_mem" && args.len() == 2 && env.abstract_set(&args[1], depth + 1)? {
        return Ok((
            member(&args[0], &args[1], &mut env.budget, depth + 1)?,
            true,
        ));
    }
    let mut changed = false;
    let args = args
        .iter()
        .map(|a| {
            let (t, c) = expand(a, env, skolem, depth + 1)?;
            changed |= c;
            Ok(t)
        })
        .collect::<Result<Vec<_>>>()?;
    // The source returns the original object if every child is unchanged.
    Ok(if changed {
        (
            Liquid::new(
                LiquidNode::App {
                    fun: fun.clone(),
                    args,
                },
                t.loc.clone(),
            ),
            true,
        )
    } else {
        (t.clone(), false)
    })
}
#[derive(Clone, Debug, Serialize)]
pub struct Expanded {
    pub premise: Liquid,
    pub conclusion: Liquid,
    pub extra_vars: Vec<(String, Type)>,
}
pub fn expand_abstract_sets(
    premise: &Liquid,
    conclusion: &Liquid,
    scope: &Scope,
) -> Result<Expanded> {
    let mut env = Env::new(scope);
    let name = Name::new("__aeon_set_elem", 0);
    let skolem = Liquid::variable(name.clone());
    let (p, pc) = expand(premise, &mut env, &skolem, 0)?;
    let (c, cc) = expand(conclusion, &mut env, &skolem, 0)?;
    let extra_vars = if pc || cc {
        let e = env
            .element_of(premise, conclusion)?
            .unwrap_or_else(|| Type::builtin("Int"));
        let t = match &*base(&e).node {
            TypeNode::Var { name } => named(name.clone(), vec![]),
            TypeNode::Constructor { .. } => base(&e).clone(),
            _ => Type::builtin("Int"),
        };
        vec![(name.to_string(), t)]
    } else {
        vec![]
    };
    Ok(Expanded {
        premise: p,
        conclusion: c,
        extra_vars,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn shared_skolem_and_no_literal_type_inference() {
        let x = Name::new("x", 11);
        let s = Name::new("s", 12);
        let u = Type::builtin("a");
        let scope = Scope::default()
            .with_var(&x, u.clone())
            .with_var(&s, set_type(vec![u.clone()]));
        let xv = Liquid::variable(x);
        let sv = Liquid::variable(s);
        let singleton = op("Set_sng", vec![xv.clone()]);
        let empty = Liquid::variable(Name::new("Set_empty", 0));
        let premise = op("==", vec![sv.clone(), singleton.clone()]);
        let goal = op(
            "==",
            vec![op("Set_cup", vec![empty.clone(), sv.clone()]), sv.clone()],
        );
        let expanded = expand_abstract_sets(&premise, &goal, &scope).unwrap();
        let k = Liquid::variable(Name::new("__aeon_set_elem", 0));
        assert_eq!(expanded.extra_vars, vec![("__aeon_set_elem".into(), u)]);
        assert_eq!(
            expanded.premise,
            op(
                "==",
                vec![
                    op("Set_mem", vec![k.clone(), sv.clone()]),
                    op("==", vec![k.clone(), xv])
                ]
            )
        );
        assert_eq!(
            expanded.conclusion,
            op(
                "==",
                vec![
                    op(
                        "||",
                        vec![
                            Liquid::literal(Literal::Bool(false)),
                            op("Set_mem", vec![k.clone(), sv.clone()])
                        ]
                    ),
                    op("Set_mem", vec![k, sv])
                ]
            )
        );
        let literal = op("Set_sng", vec![Liquid::literal(Literal::from_float(0.1))]);
        let concrete = op("==", vec![literal.clone(), literal]);
        let out =
            expand_abstract_sets(&Liquid::literal(Literal::Bool(true)), &concrete, &scope).unwrap();
        assert!(Arc::ptr_eq(&out.conclusion.node, &concrete.node));
        assert!(out.extra_vars.is_empty());
    }
}
