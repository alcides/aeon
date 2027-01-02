//! Link actual core recursion spines and lexical contexts. This module
//! makes no trust decision from a module interface or from a copied signature.
use crate::{
    ast::{Term, TermNode, Type, default_location},
    bindings::{Binder, BinderData},
    core_typing::TypingContext,
    decorators::Metadata,
    name::Name,
};
use std::collections::{HashMap, HashSet};

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum LinkError {
    ResourceLimit,
    MissingDependency(String),
    StaleDependency(String),
    IncompleteDependencySet,
    CoreDecorator { category: String, message: String },
}

/// Replace only the terminal body, preserving the original values, types,
/// source locations, metrics, multiplicities and mutual companions.
pub fn graft_spine(outer: &Term, inner: Term) -> Term {
    let mut frames = vec![];
    let mut cursor = outer;
    while let TermNode::Rec { body, .. } = &*cursor.node {
        frames.push(cursor);
        cursor = body;
    }
    frames
        .into_iter()
        .rev()
        .fold(inner, |body, frame| rec_body(frame, body, None))
}
fn rec_body(frame: &Term, body: Term, value: Option<Term>) -> Term {
    let TermNode::Rec {
        var_name,
        var_type,
        var_value,
        decreasing_by,
        multiplicity,
        mutual_group_id,
        companions,
        ..
    } = &*frame.node
    else {
        unreachable!("rec frame");
    };
    Term::new(
        TermNode::Rec {
            var_name: var_name.clone(),
            var_type: var_type.clone(),
            var_value: value.unwrap_or_else(|| var_value.clone()),
            body,
            decreasing_by: decreasing_by.clone(),
            multiplicity: *multiplicity,
            mutual_group_id: mutual_group_id.clone(),
            companions: companions.clone(),
        },
        frame.loc.clone(),
    )
}
/// Providers appear outermost, before all their consumers.
pub fn link_rec_spines<'a>(
    units_in_order: impl IntoIterator<Item = &'a Term>,
    local: &Term,
) -> Term {
    let units: Vec<_> = units_in_order.into_iter().collect();
    units
        .into_iter()
        .rev()
        .fold(local.clone(), |inner, outer| graft_spine(outer, inner))
}

/// The source reconciles free runtime variable references by base spelling
/// against the final Rec spine. It deliberately does not rewrite types,
/// metrics, companions or erased refinement application arguments.
pub fn reconcile_linked_names(term: &Term) -> Result<Term, LinkError> {
    let mut spine = HashMap::new();
    let mut cursor = term;
    while let TermNode::Rec { var_name, body, .. } = &*cursor.node {
        spine.insert(var_name.pretty().to_owned(), var_name.clone());
        cursor = body;
    }
    if spine.is_empty() {
        return Ok(term.clone());
    }
    Reconciler {
        spine,
        remaining: 1_000_000,
    }
    .go(term, &mut HashSet::new(), 0)
}
struct Reconciler {
    spine: HashMap<String, Name>,
    remaining: usize,
}
impl Reconciler {
    fn tick(&mut self, depth: usize) -> Result<(), LinkError> {
        if self.remaining == 0 || depth > 512 {
            return Err(LinkError::ResourceLimit);
        }
        self.remaining -= 1;
        Ok(())
    }
    fn bound(
        &mut self,
        body: &Term,
        name: &Name,
        bound: &mut HashSet<String>,
        depth: usize,
    ) -> Result<Term, LinkError> {
        let inserted = bound.insert(name.pretty().into());
        let res = self.go(body, bound, depth + 1);
        if inserted {
            bound.remove(name.pretty());
        }
        res
    }
    fn go(
        &mut self,
        t: &Term,
        bound: &mut HashSet<String>,
        depth: usize,
    ) -> Result<Term, LinkError> {
        self.tick(depth)?;
        let d = depth + 1;
        use TermNode::*;
        let node = match &*t.node {
            Var { name } => {
                if !bound.contains(name.pretty())
                    && let Some(n) = self.spine.get(name.pretty())
                    && n != name
                {
                    return Ok(Term::new(Var { name: n.clone() }, default_location()));
                }
                return Ok(t.clone());
            }
            Rec { .. } => {
                // Iterative Rec chain traversal avoids consuming stack for
                // large linked standard libraries. Source bound scope does
                // not add Rec names, even within nested Rec values.
                let mut frames = vec![];
                let mut cursor = t;
                while let Rec {
                    var_value, body, ..
                } = &*cursor.node
                {
                    self.tick(depth)?;
                    frames.push((cursor, self.go(var_value, bound, d)?));
                    cursor = body;
                }
                let mut rest = self.go(cursor, bound, d)?;
                for (frame, value) in frames.into_iter().rev() {
                    rest = rec_body(frame, rest, Some(value));
                }
                return Ok(rest);
            }
            Abstraction { var_name, body } => Abstraction {
                var_name: var_name.clone(),
                body: self.bound(body, var_name, bound, depth)?,
            },
            Let {
                var_name,
                var_value,
                body,
                multiplicity,
            } => {
                return Ok(Term::new(
                    Let {
                        var_name: var_name.clone(),
                        var_value: self.go(var_value, bound, d)?,
                        body: self.bound(body, var_name, bound, depth)?,
                        multiplicity: *multiplicity,
                    },
                    t.loc.clone(),
                ));
            }
            Application { fun, arg } => Application {
                fun: self.go(fun, bound, d)?,
                arg: self.go(arg, bound, d)?,
            },
            If {
                cond,
                then,
                otherwise,
            } => If {
                cond: self.go(cond, bound, d)?,
                then: self.go(then, bound, d)?,
                otherwise: self.go(otherwise, bound, d)?,
            },
            Annotation { expr, ty } => Annotation {
                expr: self.go(expr, bound, d)?,
                ty: ty.clone(),
            },
            TypeApplication { body, ty } => TypeApplication {
                body: self.go(body, bound, d)?,
                ty: ty.clone(),
            },
            RefinementApplication { body, refinement } => RefinementApplication {
                body: self.go(body, bound, d)?,
                refinement: refinement.clone(),
            },
            TypeAbstraction { name, kind, body } => TypeAbstraction {
                name: name.clone(),
                kind: kind.clone(),
                body: self.go(body, bound, d)?,
            },
            RefinementAbstraction { name, sort, body } => RefinementAbstraction {
                name: name.clone(),
                sort: sort.clone(),
                body: self.go(body, bound, d)?,
            },
            Literal { .. } | Hole { .. } | ImplicitRefinementHole { .. } => return Ok(t.clone()),
        };
        // Source constructors of these wrappers do not pass through loc.
        Ok(Term::new(node, default_location()))
    }
}

fn binder_eq(a: &Binder<Type>, b: &Binder<Type>) -> bool {
    use BinderData::*;
    if a.same_identity(b) {
        return true;
    }
    if a.name().value() != b.name().value() {
        return false;
    }
    match (a.data(), b.data()) {
        (Variable(a), Variable(b))
        | (Uninterpreted(a), Uninterpreted(b))
        | (Refinement(a), Refinement(b)) => a.source_eq(&b),
        (TypeVariable(a), TypeVariable(b)) => a == b,
        (
            Reflected {
                ty: a,
                params: ap,
                body: ab,
            },
            Reflected {
                ty: b,
                params: bp,
                body: bb,
            },
        ) => {
            a.source_eq(&b)
                && ap.len() == bp.len()
                && ap
                    .iter()
                    .zip(bp.iter())
                    .all(|(a, b)| a.value() == b.value())
                && ab.source_eq(&bb)
        }
        (
            TypeConstructor {
                args: a,
                rforalls: ar,
                linear: al,
                arg_kinds: ak,
                is_typeclass: ac,
            },
            TypeConstructor {
                args: b,
                rforalls: br,
                linear: bl,
                arg_kinds: bk,
                is_typeclass: bc,
            },
        ) => {
            al == bl
                && ak == bk
                && ac == bc
                && a.len() == b.len()
                && a.iter().zip(b.iter()).all(|(a, b)| a.value() == b.value())
                && ar.len() == br.len()
                && ar
                    .iter()
                    .zip(br.iter())
                    .all(|((an, at), (bn, bt))| an.value() == bn.value() && at.source_eq(bt))
        }
        _ => false,
    }
}
/// Source keeps the first equal binder, not the first binder with a name.
/// Never deduplicate distinct types or binder categories. Immutable Name
/// grouping avoids quadratic scans over independent imported declarations.
pub fn merge_typing_contexts<'a>(
    contexts: impl IntoIterator<Item = &'a TypingContext>,
) -> TypingContext {
    let mut entries: Vec<Binder<Type>> = vec![];
    let mut names: HashMap<Name, Vec<usize>> = HashMap::new();
    for ctx in contexts {
        for b in ctx.scope.entries() {
            let indices = names.entry(b.name().value()).or_default();
            if indices.iter().any(|&i| binder_eq(&entries[i], &b)) {
                continue;
            }
            indices.push(entries.len());
            entries.push(b);
        }
    }
    // A linked declaration is not permission to skip verification. The
    // compiler may later attach proof evidence from checked source units.
    TypingContext::new(entries)
}
pub fn link_typing_context<'a>(
    dependencies: impl IntoIterator<Item = &'a TypingContext>,
    local: &TypingContext,
    dep_names: &HashSet<Name>,
) -> TypingContext {
    let local = TypingContext::new(
        local
            .scope
            .entries()
            .into_iter()
            .filter(|b| {
                matches!(b.data(), BinderData::TypeVariable(_))
                    || !dep_names.contains(&b.name().value())
            })
            .collect(),
    );
    let mut contexts: Vec<_> = dependencies.into_iter().collect();
    contexts.push(&local);
    merge_typing_contexts(contexts)
}
pub fn merge_metadata<'a>(parts: impl IntoIterator<Item = &'a Metadata>) -> Metadata {
    let mut out = Metadata::default();
    for m in parts {
        for (n, v) in &m.functions {
            *out.entry(n) = v.clone();
        }
        if let Some(q) = &m.core_queue {
            out.core_queue = Some(q.clone());
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::bindings::SharedName;
    #[test]
    fn context_merge_retains_first_equal_binder_and_distinct_same_name() {
        let name = Name::new("x", 77);
        let first = Binder::new(
            SharedName::new(name.clone()),
            BinderData::Variable(Type::builtin("Int")),
        );
        let duplicate = Binder::new(
            SharedName::new(name.clone()),
            BinderData::Variable(Type::builtin("Int")),
        );
        let second = Binder::new(
            SharedName::new(name.clone()),
            BinderData::Variable(Type::builtin("Bool")),
        );
        let a = TypingContext::new(vec![first.clone()]);
        let b = TypingContext::new(vec![duplicate, second.clone()]);
        let mut merged = merge_typing_contexts([&a, &b]);
        let items: Vec<_> = merged
            .scope
            .entries()
            .into_iter()
            .filter(|x| x.name().value() == name)
            .collect();
        assert_eq!(items.len(), 2);
        assert!(items[0].same_identity(&first));
        assert!(items[1].same_identity(&second));
        merged.scope.edit_entries(|e| e.clear());
        assert!(a.scope.entries().iter().any(|b| b.same_identity(&first)));
        assert!(b.scope.entries().iter().any(|b| b.same_identity(&second)));
        assert!(!a.is_trusted(&name));
    }
}
