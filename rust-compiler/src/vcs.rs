//! Native verification-condition data and source-compatible alpha keys.
//!
//! The legacy alpha key intentionally omits some fields (including locations,
//! quantity and refinement-declaration flags). It is not structural identity
//! or sufficient by itself to establish the validity of any proof.
use crate::{
    ast::{Liquid, LiquidNode, Literal, Predicate, Type, TypeNode},
    core_typing::{Result, TypingError},
    kind::Kind,
    location::Location,
    name::Name,
};
use serde::{Deserialize, Serialize};
use std::{collections::HashMap, sync::Arc};
#[path = "generated/vc_unicode.rs"]
mod unicode;

#[derive(Clone, Debug, Eq, PartialEq, Hash, Serialize, Deserialize)]
#[serde(transparent)]
pub struct Constraint(pub Arc<ConstraintNode>);
#[derive(Clone, Debug, Eq, PartialEq, Hash, Serialize, Deserialize)]
#[serde(tag = "tag", rename_all = "snake_case")]
pub enum ConstraintNode {
    Liquid {
        expr: Liquid,
        loc: Option<Location>,
    },
    Conjunction {
        left: Constraint,
        right: Constraint,
        loc: Option<Location>,
    },
    Uninterpreted {
        name: Name,
        ty: Type,
        seq: Constraint,
        is_refinement: bool,
    },
    Reflected {
        name: Name,
        ty: Type,
        params: Vec<Name>,
        body: Liquid,
        seq: Constraint,
    },
    Implication {
        name: Name,
        base: Type,
        pred: Liquid,
        seq: Constraint,
        loc: Option<Location>,
    },
    TypeVariable {
        name: Name,
        seq: Constraint,
    },
}
impl Constraint {
    pub fn new(node: ConstraintNode) -> Self {
        Self(Arc::new(node))
    }
    pub fn liquid(expr: Liquid, loc: Option<Location>) -> Self {
        Self::new(ConstraintNode::Liquid { expr, loc })
    }
    pub fn truth(value: bool) -> Self {
        Self::liquid(Liquid::literal(Literal::Bool(value)), None)
    }
    pub fn is_literal_true(&self) -> bool {
        matches!(&*self.0, ConstraintNode::Liquid{expr,..} if matches!(&*expr.node,LiquidNode::Literal{literal:Literal::Bool(true)}))
    }
    pub fn source_eq(&self, other: &Self) -> bool {
        use ConstraintNode::*;
        match (&*self.0, &*other.0) {
            (Liquid { expr: a, loc: x }, Liquid { expr: b, loc: y }) => x == y && a.source_eq(b),
            (
                Conjunction {
                    left: a,
                    right: b,
                    loc: x,
                },
                Conjunction {
                    left: c,
                    right: d,
                    loc: y,
                },
            ) => x == y && a.source_eq(c) && b.source_eq(d),
            (
                Uninterpreted {
                    name: a,
                    ty: t,
                    seq: s,
                    ..
                },
                Uninterpreted {
                    name: b,
                    ty: u,
                    seq: r,
                    ..
                },
            ) => a == b && t.source_eq(u) && s.source_eq(r),
            (
                Reflected {
                    name: a,
                    ty: t,
                    params: p,
                    body: l,
                    seq: s,
                },
                Reflected {
                    name: b,
                    ty: u,
                    params: q,
                    body: m,
                    seq: r,
                },
            ) => a == b && t.source_eq(u) && p == q && l.source_eq(m) && s.source_eq(r),
            (
                Implication {
                    name: a,
                    base: t,
                    pred: l,
                    seq: s,
                    loc: x,
                },
                Implication {
                    name: b,
                    base: u,
                    pred: m,
                    seq: r,
                    loc: y,
                },
            ) => a == b && x == y && t.source_eq(u) && l.source_eq(m) && s.source_eq(r),
            (TypeVariable { name: a, seq: s }, TypeVariable { name: b, seq: r }) => {
                a == b && s.source_eq(r)
            }
            _ => false,
        }
    }
}
pub fn conjoin(left: Constraint, right: Constraint) -> Constraint {
    if left.is_literal_true() {
        right
    } else if right.is_literal_true() {
        left
    } else {
        Constraint::new(ConstraintNode::Conjunction {
            left,
            right,
            loc: None,
        })
    }
}
#[derive(Default)]
struct Alpha {
    names: HashMap<Name, usize>,
    counter: usize,
}
type Saved = (Name, Option<usize>);
impl Alpha {
    fn name(&self, n: &Name) -> String {
        self.names
            .get(n)
            .map_or_else(|| n.to_string(), |i| format!("{}#{i}", n.pretty()))
    }
    fn enter(&mut self, n: &Name) -> (String, Saved) {
        let i = self.counter;
        self.counter += 1;
        let old = self.names.insert(n.clone(), i);
        (format!("{}#{i}", n.pretty()), (n.clone(), old))
    }
    fn restore(&mut self, (n, old): Saved) {
        if let Some(i) = old {
            self.names.insert(n, i);
        } else {
            self.names.remove(&n);
        }
    }
    fn liquid(&mut self, l: &Liquid, depth: usize) -> Result<String> {
        if depth > 512 {
            return Err(TypingError::ResourceLimit);
        }
        Ok(match &*l.node {
            LiquidNode::Literal {
                literal: Literal::String(s),
            } => python_string_repr(s),
            LiquidNode::Literal {
                literal: Literal::Unit,
            } => "()".into(),
            LiquidNode::Literal { literal } => literal.python_text(),
            LiquidNode::Var { name } => self.name(name),
            LiquidNode::App { fun, args } => {
                let name = self.name(fun);
                let mut args_s = vec![];
                for a in args {
                    args_s.push(self.liquid(a, depth + 1)?);
                }
                if args.len() == 2 && fun.pretty().chars().all(|c| !in_ranges(c, unicode::ALNUM)) {
                    format!("({} {name} {})", args_s[0], args_s[1])
                } else {
                    format!("{name}({})", args_s.join(","))
                }
            }
            // Source fallback uses repr rather than normalizing Horn slots.
            LiquidNode::Horn { .. } | LiquidNode::Unliquefiable => raw_liquid(l, depth + 1)?,
            LiquidNode::Hole => {
                return Err(TypingError::Value(
                    "unresolved liquid hole has process-specific source repr".into(),
                ));
            }
        })
    }
    fn ty(&mut self, t: &Type, depth: usize) -> Result<String> {
        if depth > 512 {
            return Err(TypingError::ResourceLimit);
        }
        Ok(match &*t.node {
            TypeNode::Top => "⊤".into(),
            TypeNode::Var { name } => self.name(name),
            TypeNode::Abstraction {
                var_name,
                var_type,
                result,
                ..
            } => {
                let (name, s) = self.enter(var_name);
                let a = self.ty(var_type, depth + 1)?;
                let b = self.ty(result, depth + 1)?;
                self.restore(s);
                format!("({name}:{a}) -> {b}")
            }
            TypeNode::Refined {
                name,
                base,
                refinement,
            } => {
                let (name, s) = self.enter(name);
                let b = self.ty(base, depth + 1)?;
                let r = self.liquid(refinement, depth + 1)?;
                self.restore(s);
                format!("{{{name}:{b} | {r}}}")
            }
            TypeNode::Constructor {
                name,
                args,
                refinements,
            } => {
                // Preserve original order: predicate binders are allocated
                // before type argument binders, even though displayed later.
                let mut ps = String::new();
                for p in refinements {
                    let mut names = vec![];
                    let mut saved = vec![];
                    for n in &p.parameters {
                        let (n, s) = self.enter(n);
                        names.push(n);
                        saved.push(s);
                    }
                    let body = self.liquid(&p.body, depth + 1)?;
                    for s in saved.into_iter().rev() {
                        self.restore(s)
                    }
                    ps.push_str(&format!("{{|{}:{body}|}}", names.join(",")));
                }
                let mut a = vec![];
                for t in args {
                    a.push(self.ty(t, depth + 1)?);
                }
                if a.is_empty() {
                    format!("{name}{ps}")
                } else {
                    format!("{name} {}{ps}", a.join(" "))
                }
            }
            TypeNode::Polymorphism { name, kind, body } => {
                let (name, s) = self.enter(name);
                let b = self.ty(body, depth + 1)?;
                self.restore(s);
                format!("forall {name}:{kind}, {b}")
            }
            TypeNode::RefinementPolymorphism { name, sort, body } => {
                let (name, s) = self.enter(name);
                let a = self.ty(sort, depth + 1)?;
                let b = self.ty(body, depth + 1)?;
                self.restore(s);
                format!("forall <{name}:{a} -> Bool>, {b}")
            }
            // Source falls back to dataclass repr, not display or a hypothetical
            // alpha-equivalence rule for existential binders.
            TypeNode::Existential { .. } => type_repr(t, depth + 1)?,
        })
    }
}
/// Python's identifier test used by the source forward type-application tactic.
pub(crate) fn source_identifier(s: &str) -> bool {
    let mut chars = s.chars();
    chars
        .next()
        .is_some_and(|c| in_ranges(c, unicode::IDENT_START))
        && chars.all(|c| in_ranges(c, unicode::IDENT_CONTINUE))
}
fn in_ranges(c: char, ranges: &[(u32, u32)]) -> bool {
    let cp = c as u32;
    ranges
        .binary_search_by(|(start, end)| {
            if *end < cp {
                std::cmp::Ordering::Less
            } else if *start > cp {
                std::cmp::Ordering::Greater
            } else {
                std::cmp::Ordering::Equal
            }
        })
        .is_ok()
}
pub(crate) fn python_is_upper(c: char) -> bool {
    in_ranges(c, unicode::UPPER)
}
pub(crate) fn python_is_lower(c: char) -> bool {
    in_ranges(c, unicode::LOWER)
}
pub(crate) fn python_is_alnum(c: char) -> bool {
    in_ranges(c, unicode::ALNUM)
}
pub fn python_string_repr(s: &str) -> String {
    let quote = if s.contains('\'') && !s.contains('"') {
        '"'
    } else {
        '\''
    };
    let mut result = String::from(quote);
    for c in s.chars() {
        match c {
            c if c == quote || c == '\\' => {
                result.push('\\');
                result.push(c);
            }
            '\n' => result.push_str("\\n"),
            '\t' => result.push_str("\\t"),
            '\r' => result.push_str("\\r"),
            c if !in_ranges(c, unicode::PRINTABLE) => {
                let v = c as u32;
                result.push_str(&if v <= 0xff {
                    format!("\\x{v:02x}")
                } else if v <= 0xffff {
                    format!("\\u{v:04x}")
                } else {
                    format!("\\U{v:08x}")
                });
            }
            _ => result.push(c),
        }
    }
    result.push(quote);
    result
}
fn tuple(items: Vec<String>) -> String {
    match items.len() {
        0 => "()".into(),
        1 => format!("({},)", items[0]),
        _ => format!("({})", items.join(", ")),
    }
}
fn loc_repr(l: &Location) -> String {
    match l {
        Location::Synthesized { reason } => {
            format!("SynthesizedLocation(reason={})", python_string_repr(reason))
        }
        Location::File { file, start, end } => format!(
            "FileLocation(file={}, start=({}, {}), end=({}, {}))",
            python_string_repr(file),
            start.line,
            start.column,
            end.line,
            end.column
        ),
    }
}
fn kind_repr(k: &Kind) -> String {
    match k {
        Kind::Base => "Kind.BASE".into(),
        Kind::Star => "Kind.STAR".into(),
        Kind::Arrow(a, b) => format!(
            "ArrowKind(domain={}, codomain={})",
            kind_repr(a),
            kind_repr(b)
        ),
    }
}
fn predicate_repr(p: &Predicate, depth: usize) -> Result<String> {
    Ok(format!(
        "LiquidPredicate(parameters={}, body={}, implicit={})",
        tuple(p.parameters.iter().map(ToString::to_string).collect()),
        raw_liquid(&p.body, depth + 1)?,
        if p.implicit { "True" } else { "False" }
    ))
}
fn type_repr(t: &Type, depth: usize) -> Result<String> {
    if depth > 512 {
        return Err(TypingError::ResourceLimit);
    }
    Ok(match &*t.node {
        TypeNode::Existential { binders, body } => {
            let mut bs = vec![];
            for (n, t) in binders {
                bs.push(format!("({n}, {})", type_repr(t, depth + 1)?));
            }
            format!(
                "ExistentialType(binders={}, body={}, loc={})",
                tuple(bs),
                type_repr(body, depth + 1)?,
                loc_repr(&t.loc)
            )
        }
        TypeNode::Constructor {
            name,
            args,
            refinements,
        } => {
            let a = args
                .iter()
                .map(|t| type_repr(t, depth + 1))
                .collect::<Result<Vec<_>>>()?;
            let p = refinements
                .iter()
                .map(|p| predicate_repr(p, depth + 1))
                .collect::<Result<Vec<_>>>()?;
            format!(
                "TypeConstructor(name={name}, args=[{}], loc={}, refinements=[{}])",
                a.join(", "),
                loc_repr(&t.loc),
                p.join(", ")
            )
        }
        TypeNode::Polymorphism { name, kind, body } => format!(
            "TypePolymorphism(name={name}, kind={}, body={}, loc={})",
            kind_repr(kind),
            type_repr(body, depth + 1)?,
            loc_repr(&t.loc)
        ),
        TypeNode::RefinementPolymorphism { name, sort, body } => format!(
            "RefinementPolymorphism(name={name}, sort={}, body={}, loc={})",
            type_repr(sort, depth + 1)?,
            type_repr(body, depth + 1)?,
            loc_repr(&t.loc)
        ),
        _ => type_display(t, depth + 1)?,
    })
}
fn type_display(t: &Type, depth: usize) -> Result<String> {
    if depth > 512 {
        return Err(TypingError::ResourceLimit);
    }
    use crate::multiplicity::Multiplicity;
    Ok(match &*t.node {
        TypeNode::Top => "⊤".into(),
        TypeNode::Var { name } => name.to_string(),
        TypeNode::Abstraction {
            var_name,
            var_type,
            result,
            multiplicity,
        } => format!(
            "({}{var_name}:{}) -> {}",
            if *multiplicity == Multiplicity::Omega {
                String::new()
            } else {
                format!("{multiplicity} ")
            },
            type_display(var_type, depth + 1)?,
            type_display(result, depth + 1)?
        ),
        TypeNode::Refined {
            name,
            base,
            refinement,
        } => format!(
            "{{ {name}:{} | {} }}",
            type_display(base, depth + 1)?,
            raw_liquid(refinement, depth + 1)?
        ),
        TypeNode::Polymorphism { name, kind, body } => {
            format!("forall {name}:{kind}, {}", type_display(body, depth + 1)?)
        }
        TypeNode::RefinementPolymorphism { name, sort, body } => format!(
            "forall <{name}:{}>, {}",
            type_display(sort, depth + 1)?,
            type_display(body, depth + 1)?
        ),
        TypeNode::Constructor {
            name,
            args,
            refinements,
        } => {
            let a = args
                .iter()
                .map(|t| type_display(t, depth + 1))
                .collect::<Result<Vec<_>>>()?;
            let mut out = format!("{name} {}", a.join(", "));
            for p in refinements {
                out.push_str("{|");
                for n in &p.parameters {
                    out.push_str(&format!("fun {n} => "));
                }
                out.push_str(&raw_liquid(&p.body, depth + 1)?);
                out.push_str("|}");
            }
            out
        }
        TypeNode::Existential { binders, body } => {
            let mut bs = vec![];
            for (n, t) in binders {
                bs.push(format!("{n}:{}", type_display(t, depth + 1)?));
            }
            format!("[{}] {}", bs.join("; "), type_display(body, depth + 1)?)
        }
    })
}
fn raw_liquid(l: &Liquid, depth: usize) -> Result<String> {
    if depth > 512 {
        return Err(TypingError::ResourceLimit);
    }
    Ok(match &*l.node {
        LiquidNode::Hole => {
            return Err(TypingError::Value(
                "unresolved liquid hole has process-specific source repr".into(),
            ));
        }
        LiquidNode::Unliquefiable => "None".into(),
        LiquidNode::Literal {
            literal: Literal::Unit,
        } => "()".into(),
        LiquidNode::Literal { literal } => literal.python_text(),
        LiquidNode::Var { name } => name.to_string(),
        LiquidNode::App { fun, args } => {
            let args = args
                .iter()
                .map(|a| raw_liquid(a, depth + 1))
                .collect::<Result<Vec<_>>>()?;
            if args.len() == 2 && fun.pretty().chars().all(|c| !in_ranges(c, unicode::ALNUM)) {
                format!("({} {fun} {})", args[0], args[1])
            } else {
                format!("{fun}({})", args.join(","))
            }
        }
        LiquidNode::Horn { name, argtypes } => {
            let mut args = vec![];
            for (a, t) in argtypes {
                args.push(format!(
                    "{}:{}",
                    raw_liquid(a, depth + 1)?,
                    type_display(t, depth + 1)?
                ));
            }
            format!("?{name}({})", args.join(", "))
        }
    })
}
/// The constraint spine is traversed iteratively (source uses a generator and
/// ExitStack), including correct restoration of shadowed names after a branch.
pub fn alpha_key(c: &Constraint) -> Result<String> {
    enum Pending<'a> {
        Node(&'a Constraint),
        Text(&'static str),
        Restore(Vec<Saved>),
    }
    let mut alpha = Alpha::default();
    let mut out = String::new();
    let mut pending = vec![Pending::Node(c)];
    while let Some(p) = pending.pop() {
        use ConstraintNode::*;
        match p {
            Pending::Text(t) => out.push_str(t),
            Pending::Restore(s) => {
                for s in s.into_iter().rev() {
                    alpha.restore(s)
                }
            }
            Pending::Node(c) => match &*c.0 {
                Liquid { expr, .. } => out.push_str(&alpha.liquid(expr, 0)?),
                Conjunction { left, right, .. } => {
                    pending.extend([
                        Pending::Text(")"),
                        Pending::Node(right),
                        Pending::Text(") ∧ ("),
                        Pending::Node(left),
                        Pending::Text("("),
                    ]);
                }
                Implication {
                    name,
                    base,
                    pred,
                    seq,
                    ..
                } => {
                    let (name, s) = alpha.enter(name);
                    out.push_str(&format!(
                        "∀{name}:{}, ({}) => ",
                        alpha.ty(base, 0)?,
                        alpha.liquid(pred, 0)?
                    ));
                    pending.extend([Pending::Restore(vec![s]), Pending::Node(seq)]);
                }
                Uninterpreted { name, ty, seq, .. } => {
                    let (name, s) = alpha.enter(name);
                    out.push_str(&format!("fun {name}:{} => ", alpha.ty(ty, 0)?));
                    pending.extend([Pending::Restore(vec![s]), Pending::Node(seq)]);
                }
                Reflected {
                    name,
                    ty,
                    params,
                    body,
                    seq,
                } => {
                    let (name, s) = alpha.enter(name);
                    let mut saved = vec![s];
                    let mut names = vec![];
                    for p in params {
                        let (n, s) = alpha.enter(p);
                        names.push(n);
                        saved.push(s);
                    }
                    out.push_str(&format!(
                        "reflected {name}({}):{} = {} => ",
                        names.join(", "),
                        alpha.ty(ty, 0)?,
                        alpha.liquid(body, 0)?
                    ));
                    pending.extend([Pending::Restore(saved), Pending::Node(seq)]);
                }
                TypeVariable { name, seq } => {
                    let (name, s) = alpha.enter(name);
                    out.push_str(&format!("type {name}, "));
                    pending.extend([Pending::Restore(vec![s]), Pending::Node(seq)]);
                }
            },
        }
    }
    Ok(out)
}
pub fn variables_in_liq(l: &Liquid) -> Vec<String> {
    l.free_vars().iter().map(ToString::to_string).collect()
}
/// Preserve the source legacy free-variable projection (str-vs-Name comparison
/// never removes an implication binder; uninterpreted and type decls omitted).
/// This is deliberately not a semantic free-variable analysis.
pub fn variables_free_in(c: &Constraint) -> Vec<String> {
    let mut out = vec![];
    let mut pending = vec![c];
    while let Some(c) = pending.pop() {
        match &*c.0 {
            ConstraintNode::Liquid { expr, .. } => out.extend(variables_in_liq(expr)),
            ConstraintNode::Conjunction { left, right, .. } => {
                pending.push(right);
                pending.push(left);
            }
            ConstraintNode::Implication { pred, seq, .. } => {
                out.extend(variables_in_liq(pred));
                pending.push(seq);
            }
            ConstraintNode::Reflected { body, seq, .. } => {
                out.extend(variables_in_liq(body));
                pending.push(seq);
            }
            _ => {}
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        ast::default_location,
        core_typing::{abstraction, app},
    };
    #[test]
    fn legacy_alpha_key_restores_shadowing_after_conjunction() {
        let x = Name::new("x", 77);
        let y = Name::new("y", 78);
        let int = Type::builtin("Int");
        let leaf = |n: &Name| Constraint::liquid(Liquid::variable(n.clone()), None);
        let imp = |n: &Name, seq| {
            Constraint::new(ConstraintNode::Implication {
                name: n.clone(),
                base: int.clone(),
                pred: Liquid::literal(Literal::Bool(true)),
                seq,
                loc: None,
            })
        };
        let c = imp(
            &x,
            conjoin(imp(&x, leaf(&x)), conjoin(imp(&y, leaf(&x)), leaf(&x))),
        );
        assert_eq!(
            alpha_key(&c).unwrap(),
            "∀x#0:Int, (true) => (∀x#1:Int, (true) => x#1) ∧ ((∀y#2:Int, (true) => x#0) ∧ (x#0))"
        );
        // Source legacy 'free' means the projected names, not semantic free names.
        assert_eq!(variables_free_in(&c), vec!["x⁷⁷", "x⁷⁷", "x⁷⁷"]);
    }
    #[test]
    fn alpha_key_and_source_comparison_do_not_define_structural_identity() {
        let a = Constraint::liquid(Liquid::literal(Literal::Bool(true)), None);
        let b = Constraint::liquid(
            Liquid::literal(Literal::Bool(true)),
            Some(default_location()),
        );
        assert_ne!(a, b);
        assert!(!a.source_eq(&b));
        assert_eq!(alpha_key(&a).unwrap(), alpha_key(&b).unwrap());
        let f = Name::new("f", 1);
        let ty = abstraction(
            Name::new("x", 1),
            Type::builtin("Int"),
            Type::builtin("Bool"),
        );
        let a = Constraint::new(ConstraintNode::Uninterpreted {
            name: f.clone(),
            ty: ty.clone(),
            seq: a,
            is_refinement: false,
        });
        let b = Constraint::new(ConstraintNode::Uninterpreted {
            name: f,
            ty,
            seq: Constraint::truth(true),
            is_refinement: true,
        });
        assert_ne!(a, b);
        assert!(a.source_eq(&b));
        assert_eq!(alpha_key(&a).unwrap(), alpha_key(&b).unwrap());
    }
    #[test]
    fn true_identity_does_not_discard_false_obligations() {
        let false_at = Constraint::liquid(
            Liquid::literal(Literal::Bool(false)),
            Some(default_location()),
        );
        assert_eq!(conjoin(Constraint::truth(true), false_at.clone()), false_at);
        let other = Constraint::liquid(
            app(
                Name::new(">", 0),
                vec![
                    Liquid::variable(Name::new("x", 1)),
                    Liquid::variable(Name::new("y", 1)),
                ],
            ),
            None,
        );
        assert!(matches!(
            &*conjoin(false_at, other).0,
            ConstraintNode::Conjunction { .. }
        ));
    }
    #[test]
    fn unicode_python_repr_preserves_escaping_and_quotes() {
        assert_eq!(python_string_repr("a'b"), "\"a'b\"");
        assert_eq!(
            python_string_repr("é😀\u{200b}\u{85}\u{f0000}\n"),
            "'é😀\\u200b\\x85\\U000f0000\\n'"
        );
    }
}
