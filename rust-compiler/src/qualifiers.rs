//! Finite qualifier extraction for predicate abstraction. These are candidate
//! atoms, not checked assumptions and not solver results.
use crate::{
    ast::{Liquid, LiquidNode, Literal, Term, TermNode, Type, TypeNode},
    bindings::BinderData,
    core_typing::{TypingContext, app},
    name::Name,
};
use std::{collections::HashSet, sync::Arc};

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum QualifierError {
    Unhashable,
    Index,
    ResourceLimit,
}
type Result<T> = std::result::Result<T, QualifierError>;

/// Ignore source locations and normalize floating signed zero, while keeping
/// full application arity. The legacy prefix comparator is inconsistent with
/// the Python application's hash; it is not safe as a Rust set key.
#[derive(Eq, PartialEq, Hash)]
pub(crate) enum Key {
    Scalar(Literal),
    Nan(usize),
    Var(Name),
    Horn(Name),
    App(Name, Vec<Key>),
    Unliquefiable,
}
pub(crate) fn candidate_key(atom: &Liquid) -> Result<Key> {
    Collector::new().key(atom, 0)
}
struct Collector {
    seen: HashSet<Key>,
    atoms: Vec<Liquid>,
    remaining: usize,
}
impl Collector {
    fn new() -> Self {
        Self {
            seen: HashSet::new(),
            atoms: vec![],
            remaining: 1_000_000,
        }
    }
    fn tick(&mut self, depth: usize) -> Result<()> {
        if self.remaining == 0 || depth > 512 {
            return Err(QualifierError::ResourceLimit);
        }
        self.remaining -= 1;
        Ok(())
    }
    fn key(&mut self, atom: &Liquid, depth: usize) -> Result<Key> {
        self.tick(depth)?;
        Ok(match &*atom.node {
            LiquidNode::Hole => return Err(QualifierError::Unhashable),
            LiquidNode::Unliquefiable => Key::Unliquefiable,
            LiquidNode::Literal {
                literal: Literal::Float(bits),
            } if f64::from_bits(*bits).is_nan() => Key::Nan(Arc::as_ptr(&atom.node) as usize),
            LiquidNode::Literal {
                literal: Literal::Float(bits),
            } if f64::from_bits(*bits) == 0.0 => Key::Scalar(Literal::Float(0)),
            LiquidNode::Literal { literal } => Key::Scalar(literal.clone()),
            LiquidNode::Var { name } => Key::Var(name.clone()),
            LiquidNode::Horn { name, .. } => Key::Horn(name.clone()),
            LiquidNode::App { fun, args } => Key::App(
                fun.clone(),
                args.iter()
                    .map(|a| self.key(a, depth + 1))
                    .collect::<Result<_>>()?,
            ),
        })
    }
    fn insert(&mut self, atom: &Liquid, depth: usize) -> Result<()> {
        let key = self.key(atom, depth)?;
        if self.seen.insert(key) {
            self.atoms.push(atom.clone());
        }
        Ok(())
    }
    fn predicate(&mut self, p: &Liquid, depth: usize) -> Result<()> {
        self.tick(depth)?;
        match &*p.node {
            LiquidNode::App { fun, args } if *fun == Name::new("&&", 0) => {
                self.predicate(args.first().ok_or(QualifierError::Index)?, depth + 1)?;
                self.predicate(args.get(1).ok_or(QualifierError::Index)?, depth + 1)?;
            }
            LiquidNode::Horn { .. }
            | LiquidNode::Literal {
                literal: Literal::Bool(true),
            } => {}
            _ => self.insert(p, depth + 1)?,
        }
        Ok(())
    }
    fn ty(&mut self, ty: &Type, depth: usize) -> Result<()> {
        self.tick(depth)?;
        match &*ty.node {
            TypeNode::Refined {
                base, refinement, ..
            } => {
                self.predicate(refinement, depth + 1)?;
                self.ty(base, depth + 1)?;
            }
            TypeNode::Abstraction {
                var_type, result, ..
            } => {
                self.ty(var_type, depth + 1)?;
                self.ty(result, depth + 1)?;
            }
            TypeNode::Polymorphism { body, .. } | TypeNode::RefinementPolymorphism { body, .. } => {
                self.ty(body, depth + 1)?
            }
            TypeNode::Constructor {
                args, refinements, ..
            } => {
                for arg in args {
                    self.ty(arg, depth + 1)?;
                }
                for p in refinements {
                    self.predicate(&p.body, depth + 1)?;
                }
            }
            // Source deliberately ignores types of existential binders/body.
            _ => {}
        }
        Ok(())
    }
    fn term(&mut self, t: &Term, depth: usize) -> Result<()> {
        self.tick(depth)?;
        match &*t.node {
            TermNode::Annotation { expr, ty } => {
                self.ty(ty, depth + 1)?;
                self.term(expr, depth + 1)?;
            }
            TermNode::Application { fun, arg } => {
                self.term(fun, depth + 1)?;
                self.term(arg, depth + 1)?;
            }
            TermNode::Abstraction { body, .. }
            | TermNode::TypeAbstraction { body, .. }
            | TermNode::RefinementApplication { body, .. } => self.term(body, depth + 1)?,
            TermNode::Let {
                var_value, body, ..
            } => {
                self.term(var_value, depth + 1)?;
                self.term(body, depth + 1)?;
            }
            TermNode::Rec {
                var_type,
                var_value,
                body,
                ..
            } => {
                self.ty(var_type, depth + 1)?;
                self.term(var_value, depth + 1)?;
                self.term(body, depth + 1)?;
            }
            TermNode::If {
                cond,
                then,
                otherwise,
            } => {
                self.term(cond, depth + 1)?;
                self.term(then, depth + 1)?;
                self.term(otherwise, depth + 1)?;
            }
            TermNode::TypeApplication { body, ty } => {
                self.term(body, depth + 1)?;
                self.ty(ty, depth + 1)?;
            }
            TermNode::Literal { ty, .. } => self.ty(ty, depth + 1)?,
            // Source skips refinement abstractions, erased refinement arguments,
            // recursion metrics and companion metadata.
            _ => {}
        }
        Ok(())
    }
}
fn base_of(mut ty: &Type) -> &Type {
    loop {
        ty = match &*ty.node {
            TypeNode::Refined { base, .. } => base,
            TypeNode::Polymorphism { body, .. } | TypeNode::RefinementPolymorphism { body, .. } => {
                body
            }
            _ => return ty,
        }
    }
}
fn unary_measure(mut ty: &Type) -> Option<(Type, Type)> {
    while let TypeNode::Polymorphism { body, .. } | TypeNode::RefinementPolymorphism { body, .. } =
        &*ty.node
    {
        ty = body;
    }
    let TypeNode::Abstraction {
        var_type, result, ..
    } = &*ty.node
    else {
        return None;
    };
    let TypeNode::Constructor { name, args, .. } = &*base_of(result).node else {
        return None;
    };
    if name.pretty() != "Set" {
        return None;
    }
    Some((base_of(var_type).clone(), base_of(args.first()?).clone()))
}
fn same(left: &Type, right: &Type, depth: usize, c: &mut Collector) -> Result<bool> {
    c.tick(depth)?;
    let left = base_of(left);
    let right = base_of(right);
    Ok(match (&*left.node, &*right.node) {
        (TypeNode::Var { name: a }, TypeNode::Var { name: b }) => a.pretty() == b.pretty(),
        (
            TypeNode::Constructor {
                name: a, args: xs, ..
            },
            TypeNode::Constructor {
                name: b, args: ys, ..
            },
        ) => {
            if a.pretty() != b.pretty() || xs.len() != ys.len() {
                return Ok(false);
            }
            for (x, y) in xs.iter().zip(ys) {
                if !same(x, y, depth + 1, c)? {
                    return Ok(false);
                }
            }
            true
        }
        _ => left.source_eq(right),
    })
}
fn membership(ctx: &TypingContext, collector: &mut Collector) -> Result<()> {
    let mut vars = vec![];
    let mut measures = vec![];
    for e in ctx.scope.entries() {
        collector.tick(0)?;
        let name = e.name().value();
        let data = e.data();
        if let BinderData::Variable(t) = &data {
            vars.push((name.clone(), base_of(t).clone()));
        }
        if let BinderData::Variable(t) | BinderData::Uninterpreted(t) = &data
            && !name.pretty().starts_with("Set_")
            && let Some((container, element)) = unary_measure(t)
        {
            measures.push((name, container, element));
        }
    }
    for (measure, ct, et) in measures {
        let mut containers = vec![];
        let mut elements = vec![];
        for (name, ty) in &vars {
            if same(ty, &ct, 0, collector)? {
                containers.push(name);
            }
            if same(ty, &et, 0, collector)? {
                elements.push(name);
            }
        }
        for container in containers {
            for element in &elements {
                collector.insert(
                    &app(
                        Name::new("Set_mem", 0),
                        vec![
                            Liquid::variable((*element).clone()),
                            app(measure.clone(), vec![Liquid::variable(container.clone())]),
                        ],
                    ),
                    0,
                )?;
            }
        }
    }
    Ok(())
}
/// Extract Q from lexical variable/uninterpreted signatures, optional goal
/// and term. Return a deterministic sequence representing the set; no
/// candidate is asserted as true. Source repr ties may be unordered.
pub fn extract_qualifier_atoms(
    ctx: &TypingContext,
    goal: Option<&Type>,
    term: Option<&Term>,
    max_atoms: Option<isize>,
) -> Result<Vec<Liquid>> {
    let mut collector = Collector::new();
    for entry in ctx.scope.entries() {
        collector.tick(0)?;
        if let BinderData::Variable(t) | BinderData::Uninterpreted(t) = entry.data() {
            collector.ty(&t, 0)?;
        }
    }
    if let Some(t) = goal {
        collector.ty(t, 0)?;
    }
    if let Some(t) = term {
        collector.term(t, 0)?;
    }
    membership(ctx, &mut collector)?;
    let mut atoms = collector.atoms;
    if let Some(max) = max_atoms {
        let limit = if max < 0 {
            atoms.len().saturating_sub(max.unsigned_abs())
        } else {
            max as usize
        };
        if atoms.len() > limit {
            atoms.sort_by_cached_key(|a| a.to_string());
            atoms.truncate(limit);
        }
    }
    Ok(atoms)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        ast::{TypeNode, default_location},
        core_typing::{abstraction, var},
        kind::Kind,
    };

    fn n(s: &str, id: u32) -> Name {
        Name::new(s, id)
    }
    fn ctor(name: Name, args: Vec<Type>) -> Type {
        Type::new(
            TypeNode::Constructor {
                name,
                args,
                refinements: vec![],
            },
            default_location(),
        )
    }
    fn refi(base: Type, name: Name, p: Liquid) -> Type {
        Type::new(
            TypeNode::Refined {
                name,
                base,
                refinement: p,
            },
            default_location(),
        )
    }

    #[test]
    fn membership_uses_only_bound_elements_and_containers() {
        let a = n("a", 10);
        let x = n("x", 20);
        let xs = n("xs", 21);
        let elems = n("elems", 22);
        let typ = var(a.clone());
        let list = ctor(n("List", 4), vec![typ.clone()]);
        let set = ctor(n("Set", 0), vec![typ.clone()]);
        let m = Type::new(
            TypeNode::Polymorphism {
                name: a,
                kind: Kind::Base,
                body: abstraction(n("arg", 30), list.clone(), set),
            },
            default_location(),
        );
        let ctx = TypingContext::new(vec![])
            .with_var(x.clone(), var(n("a", 99)))
            .with_var(xs.clone(), ctor(n("List", 42), vec![var(n("a", 99))]))
            .with_var(n("int", 23), Type::builtin("Int"))
            .with_binding(elems.clone(), BinderData::Uninterpreted(m));
        let atoms = extract_qualifier_atoms(&ctx, None, None, Some(512)).unwrap();
        assert_eq!(
            atoms,
            vec![app(
                n("Set_mem", 0),
                vec![Liquid::variable(x), app(elems, vec![Liquid::variable(xs)])]
            )]
        );
    }

    #[test]
    fn conjunct_extraction_deduplicates_but_rejects_unhashable_holes() {
        let x = n("x", 10);
        let pred = app(
            n(">", 0),
            vec![
                Liquid::variable(x.clone()),
                Liquid::literal(Literal::Int(crate::ast::DecimalInt(0.into()))),
            ],
        );
        let other = Liquid::new(
            (*pred.node).clone(),
            Some(crate::location::Location::Synthesized {
                reason: "other".into(),
            }),
        );
        let ty = refi(
            Type::builtin("Int"),
            x.clone(),
            app(n("&&", 0), vec![pred.clone(), other]),
        );
        let ctx = TypingContext::new(vec![]).with_var(x.clone(), ty);
        assert_eq!(
            extract_qualifier_atoms(&ctx, None, None, None).unwrap(),
            vec![pred]
        );
        let bad = refi(Type::builtin("Int"), x, Liquid::new(LiquidNode::Hole, None));
        assert_eq!(
            extract_qualifier_atoms(&ctx, Some(&bad), None, None),
            Err(QualifierError::Unhashable)
        );
    }
}
