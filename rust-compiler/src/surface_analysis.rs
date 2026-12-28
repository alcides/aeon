//! Surface type variables and the reference diagnostic rendering.
use crate::{ast::Literal, multiplicity::Multiplicity, surface_ast::*};
use std::fmt;

pub fn get_type_vars(ty: &SType) -> Vec<SType> {
    use STypeNode::*;
    fn union(out: &mut Vec<SType>, items: Vec<SType>) {
        for v in items {
            if !out.iter().any(|old| old.source_eq(&v)) {
                out.push(v);
            }
        }
    }
    match &*ty.node {
        STypeVar { .. } => vec![ty.clone()],
        SAbstractionType { var_type, ty, .. } => {
            let mut vars = get_type_vars(var_type);
            union(&mut vars, get_type_vars(ty));
            vars
        }
        SRefinedType { ty, .. } => get_type_vars(ty),
        STypePolymorphism { name, body, .. } => get_type_vars(body)
            .into_iter()
            .filter(|t| !matches!(&*t.node, STypeVar { name: n } if n == name))
            .collect(),
        SRefinementPolymorphism { body, .. } => get_type_vars(body),
        STypeConstructor { name, args, .. } => {
            let mut vars = if name.pretty().chars().next().is_some_and(char::is_lowercase) {
                vec![SType::var(name.clone())]
            } else {
                vec![]
            };
            for a in args {
                union(&mut vars, get_type_vars(a));
            }
            vars
        }
    }
}
fn quantity(m: Multiplicity) -> String {
    if m == Multiplicity::Omega {
        String::new()
    } else {
        format!("{} ", m.symbol())
    }
}
fn literal_text(v: &Literal) -> String {
    match v {
        Literal::Unit => "None".into(),
        Literal::Bool(true) => "True".into(),
        Literal::Bool(false) => "False".into(),
        Literal::String(s) => s.clone(),
        _ => v.python_text(),
    }
}
impl fmt::Display for SType {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        use STypeNode::*;
        match &*self.node {
            STypeVar { name } => write!(f, "'{name}"),
            SRefinedType {
                name,
                ty,
                refinement,
            } => write!(f, "{{{name} : {ty} | {refinement} }}"),
            SAbstractionType {
                var_name,
                var_type,
                ty,
                multiplicity,
                is_instance,
            } => {
                if *is_instance {
                    write!(f, "[{var_name} : {var_type}] -> {ty}")
                } else {
                    write!(
                        f,
                        "({}{var_name} : {var_type}) -> {ty}",
                        quantity(*multiplicity)
                    )
                }
            }
            STypePolymorphism { name, kind, body } => write!(f, "∀{name}:{kind}. {body}"),
            SRefinementPolymorphism { name, sort, body } => write!(f, "∀<{name}:{sort}>. {body}"),
            STypeConstructor {
                name,
                args,
                refinements,
            } => {
                write!(
                    f,
                    "{name} {}",
                    args.iter()
                        .map(ToString::to_string)
                        .collect::<Vec<_>>()
                        .join(", ")
                )?;
                for p in refinements {
                    write!(f, "{{|{p}|}}")?;
                }
                Ok(())
            }
        }
    }
}
impl fmt::Display for STerm {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        use STermNode::*;
        match &*self.node {
            SLiteral { value, ty } => {
                if ty.source_eq(&SType::builtin("String")) {
                    write!(f, "\"{}\"", literal_text(value))
                } else {
                    f.write_str(&literal_text(value))
                }
            }
            SVar { name } => write!(f, "{name}"),
            SQualifiedVar { qualifier, name } => write!(f, "{qualifier}.{name}"),
            SAnnotation { expr, ty } => write!(f, "({expr} : {ty})"),
            SHole { name } => write!(f, "?{name}"),
            SImplicitRefinementHole { name } => write!(f, "?ρ{name}"),
            SInstanceHole { class_type } => write!(f, "?inst[{class_type}]"),
            SBy { steps } => write!(f, "by {}", steps.join("; ")),
            SInduction { .. } => write!(f, "{self:?}"), // elaboration-only dataclass repr is not a source diagnostic seam
            SApplication { fun, arg } => write!(f, "({fun} {arg})"),
            SAbstraction { var_name, body } => write!(f, "(fun {var_name} => {body})"),
            SLet {
                var_name,
                var_value,
                body,
                multiplicity,
            } => write!(
                f,
                "(let {}{var_name} := {} in\n\t{body})",
                quantity(*multiplicity),
                var_value
                    .as_ref()
                    .map(ToString::to_string)
                    .unwrap_or_else(|| "None".into())
            ),
            SRec {
                var_name,
                var_type,
                var_value,
                body,
                multiplicity,
                ..
            } => write!(
                f,
                "(let {}{var_name} : {var_type} := {var_value} in\n\t{body})",
                quantity(*multiplicity)
            ),
            SIf {
                cond,
                then,
                otherwise,
            } => write!(f, "(if {cond} then {then} else {otherwise})"),
            SAnonConstructor { name } => write!(f, ".{name}"),
            SMethodSelector { method } => write!(f, ".{method}"),
            SMatch {
                scrutinee,
                branches,
            } => {
                writeln!(f, "(match {scrutinee} with")?;
                for (i, b) in branches.iter().enumerate() {
                    if i > 0 {
                        writeln!(f)?;
                    }
                    write!(f, "| ")?;
                    if let Some(q) = &b.qualifier
                        && !q.is_empty()
                    {
                        write!(f, "{q}.")?;
                    }
                    write!(f, "{}", b.constructor)?;
                    for n in &b.binders {
                        write!(f, " {n}")?;
                    }
                    write!(f, " => {}", b.body)?;
                }
                write!(f, ")")
            }
            STypeAbstraction { name, kind, body } => write!(f, "ƛ{name}:{kind}.({body})"),
            SRefinementAbstraction { name, sort, body } => write!(f, "Λ<{name}:{sort}>=> ({body})"),
            STypeApplication { body, ty } => write!(f, "({body}){{{ty}}}"),
            SRefinementApplication { body, refinement } => write!(f, "({body}){{|{refinement}|}}"),
        }
    }
}
