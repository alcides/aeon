//! Nonfatal source false-parameter and decidability scans. These are syntax
//! diagnostics, not proofs; strict rejection belongs to the checked driver.
use crate::{
    ast::{Liquid, LiquidNode, Literal, Term, TermNode, Type, TypeNode},
    core_typing::TypingError,
    location::Location,
    preconditions::resolve_source_path,
};
use serde::Serialize;
use std::collections::HashSet;
type Result<T> = std::result::Result<T, TypingError>;

#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct Warning {
    pub location: Location,
    pub construct: String,
    pub message: String,
}
fn authored(loc: &Location, path: Option<&str>) -> bool {
    match (loc, path) {
        (Location::File { file, .. }, Some(path)) => {
            file == path
                || (!file.is_empty()
                    && resolve_source_path(file)
                        .zip(resolve_source_path(path))
                        .is_some_and(|(a, b)| a == b))
        }
        (Location::File { .. }, None) => true,
        _ => false,
    }
}
struct Scan {
    remaining: usize,
}
impl Scan {
    fn new() -> Self {
        Self {
            remaining: 1_000_000,
        }
    }
    fn tick(&mut self, depth: usize) -> Result<()> {
        self.remaining = self
            .remaining
            .checked_sub(1)
            .ok_or(TypingError::ResourceLimit)?;
        if depth > 2048 {
            return Err(TypingError::ResourceLimit);
        }
        Ok(())
    }
    fn mentions_variable(&mut self, t: &Liquid, depth: usize) -> Result<bool> {
        self.tick(depth)?;
        Ok(match &*t.node {
            LiquidNode::Var { .. } | LiquidNode::Horn { .. } | LiquidNode::Hole => true,
            LiquidNode::App { args, .. } => {
                for a in args {
                    if self.mentions_variable(a, depth + 1)? {
                        return Ok(true);
                    }
                }
                false
            }
            _ => false,
        })
    }
    fn classify(&mut self, t: &Liquid, out: &mut Vec<Warning>, depth: usize) -> Result<()> {
        self.tick(depth)?;
        let LiquidNode::App { fun, args } = &*t.node else {
            return Ok(());
        };
        let name = fun.pretty();
        let kind=match (name,args.as_slice()){
            ("*"|"*.",[left,right]) if self.mentions_variable(left,depth+1)?&&self.mentions_variable(right,depth+1)?=>Some(("nonlinear multiplication".to_owned(),"multiplication of two non-constant terms (variable × variable) is nonlinear arithmetic, which is outside the decidable fragment Liquid Types rely on; Z3 may return 'unknown' or time out. Keep at least one factor constant, or encode the relation with an uninterpreted function.".into())),
            ("/"|"/."|"%"|"%." , [_,right]) if self.mentions_variable(right,depth+1)?=>{
                let op=if matches!(name,"%"|"%."){"modulo"}else{"division"};
                Some((format!("non-constant {op}"),format!("{op} by a non-constant divisor is nonlinear arithmetic, which is outside the decidable fragment Liquid Types rely on; Z3 may return 'unknown' or time out. Divide by a constant, or encode the relation with an uninterpreted function.")))
            },
            ("**"|"^",[_,_])=>Some(("exponentiation".into(),"exponentiation has no native Z3 theory and is outside the decidable fragment Liquid Types rely on; Z3 may return 'unknown' or time out.".into())),
            ("forall"|"exists",_)=>Some(("quantifier".into(),format!("the quantifier '{name}' takes the predicate outside the quantifier-free fragment Liquid Types rely on; Z3 may return 'unknown' or time out."))),
            _=>None,
        };
        if let Some((construct, message)) = kind
            && let Some(location) = &t.loc
        {
            out.push(Warning {
                location: location.clone(),
                construct,
                message,
            });
        }
        for a in args {
            self.classify(a, out, depth + 1)?;
        }
        Ok(())
    }
    fn decidability_type(&mut self, t: &Type, out: &mut Vec<Warning>, depth: usize) -> Result<()> {
        self.tick(depth)?;
        match &*t.node {
            TypeNode::Refined {
                base, refinement, ..
            } => {
                self.classify(refinement, out, depth + 1)?;
                self.decidability_type(base, out, depth + 1)?;
            }
            TypeNode::Abstraction {
                var_type, result, ..
            } => {
                self.decidability_type(var_type, out, depth + 1)?;
                self.decidability_type(result, out, depth + 1)?;
            }
            TypeNode::Polymorphism { body, .. } => self.decidability_type(body, out, depth + 1)?,
            TypeNode::RefinementPolymorphism { sort, body, .. } => {
                self.decidability_type(sort, out, depth + 1)?;
                self.decidability_type(body, out, depth + 1)?;
            }
            TypeNode::Constructor { args, .. } => {
                for a in args {
                    self.decidability_type(a, out, depth + 1)?;
                }
            }
            TypeNode::Existential { binders, body } => {
                for (_, a) in binders {
                    self.decidability_type(a, out, depth + 1)?;
                }
                self.decidability_type(body, out, depth + 1)?;
            }
            _ => {}
        }
        Ok(())
    }
    fn false_type(
        &mut self,
        t: &Type,
        owner: &Location,
        path: Option<&str>,
        out: &mut Vec<Warning>,
        seen: &mut HashSet<(Location, String)>,
        depth: usize,
    ) -> Result<()> {
        self.tick(depth)?;
        match &*t.node {
            TypeNode::Abstraction {
                var_name,
                var_type,
                result,
                ..
            } => {
                if matches!(&*var_type.node,TypeNode::Refined{refinement,..} if matches!(*refinement.node,LiquidNode::Literal{literal:Literal::Bool(false)}))
                {
                    let loc = if authored(&var_type.loc, path) {
                        &var_type.loc
                    } else {
                        owner
                    };
                    let name = var_name.pretty();
                    if authored(loc, path) && seen.insert((loc.clone(), name.into())) {
                        out.push(Warning{location:loc.clone(),construct:"false parameter refinement".into(),message:format!("Parameter '{name}' has refinement false: no value can satisfy it. The function body is checked under an impossible assumption.")});
                    }
                }
                self.false_type(var_type, owner, path, out, seen, depth + 1)?;
                self.false_type(result, owner, path, out, seen, depth + 1)?;
            }
            TypeNode::Polymorphism { body, .. } | TypeNode::RefinementPolymorphism { body, .. } => {
                self.false_type(body, owner, path, out, seen, depth + 1)?
            }
            _ => {}
        }
        Ok(())
    }
}
/// Source type-bearing immediate fields. False-parameter traversal follows
/// dataclass field order (annotation expression / type-application body
/// before type); decidability explicitly visits the embedded type first.
/// Do not inspect metric/companion lists or constructor predicate arguments.
enum Field<'a> {
    Term(&'a Term),
    Type(&'a Type),
}
fn fields(term: &Term, decidability: bool) -> Vec<Field<'_>> {
    use Field::{Term as T, Type as Y};
    match &*term.node {
        TermNode::Literal { ty, .. } => vec![Y(ty)],
        TermNode::Annotation { expr, ty } | TermNode::TypeApplication { body: expr, ty } => {
            if decidability {
                vec![Y(ty), T(expr)]
            } else {
                vec![T(expr), Y(ty)]
            }
        }
        TermNode::Application { fun, arg } => vec![T(fun), T(arg)],
        TermNode::Abstraction { body, .. } | TermNode::TypeAbstraction { body, .. } => {
            vec![T(body)]
        }
        TermNode::Let {
            var_value, body, ..
        } => vec![T(var_value), T(body)],
        TermNode::Rec {
            var_type,
            var_value,
            body,
            ..
        } => vec![Y(var_type), T(var_value), T(body)],
        TermNode::If {
            cond,
            then,
            otherwise,
        } => vec![T(cond), T(then), T(otherwise)],
        TermNode::RefinementAbstraction { sort, body, .. } => vec![Y(sort), T(body)],
        TermNode::RefinementApplication { body, refinement } => vec![T(body), T(refinement)],
        _ => vec![],
    }
}
pub fn classify_refinement(t: &Liquid) -> Result<Vec<Warning>> {
    let mut out = vec![];
    Scan::new().classify(t, &mut out, 0)?;
    Ok(out)
}
pub fn collect_decidability_warnings(term: &Term, path: Option<&str>) -> Result<Vec<Warning>> {
    let mut scan = Scan::new();
    let mut work = vec![(Field::Term(term), 0)];
    let mut out = vec![];
    while let Some((f, depth)) = work.pop() {
        scan.tick(depth)?;
        match f {
            Field::Term(t) => {
                work.extend(fields(t, true).into_iter().rev().map(|f| (f, depth + 1)))
            }
            Field::Type(ty) => scan.decidability_type(ty, &mut out, depth + 1)?,
        }
    }
    let mut seen = HashSet::new();
    out.retain(|w| {
        authored(&w.location, path)
            && seen.insert((w.location.start(), w.location.end(), w.construct.clone()))
    });
    Ok(out)
}
pub fn collect_false_parameter_warnings(term: &Term, path: Option<&str>) -> Result<Vec<Warning>> {
    let mut scan = Scan::new();
    let mut work = vec![(Field::Term(term), &term.loc, 0)];
    let mut out = vec![];
    let mut seen = HashSet::new();
    while let Some((f, owner, depth)) = work.pop() {
        scan.tick(depth)?;
        match f {
            Field::Term(t) => {
                let owner = if authored(&t.loc, path) {
                    &t.loc
                } else {
                    owner
                };
                work.extend(
                    fields(t, false)
                        .into_iter()
                        .rev()
                        .map(|f| (f, owner, depth + 1)),
                );
            }
            Field::Type(ty) => scan.false_type(ty, owner, path, &mut out, &mut seen, depth + 1)?,
        }
    }
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        ast::{DecimalInt, default_location},
        core_typing::app,
        name::Name,
    };
    // Direct defensive constructs that cannot be parsed from surface syntax.
    #[test]
    fn exact_names_variable_bearing_and_source_order() {
        let x = Liquid::variable(Name::new("x", 2));
        let one = Liquid::literal(Literal::Int(DecimalInt(1.into())));
        let nested = app(Name::new("/", 3), vec![x.clone(), x.clone()]);
        let pow = app(Name::new("^", 0), vec![one.clone(), one.clone()]);
        let linear = app(Name::new("*", 9), vec![x.clone(), one]);
        let outer = app(
            Name::new("forall", 8),
            vec![app(Name::new("*", 7), vec![x, nested]), pow, linear],
        );
        assert_eq!(
            classify_refinement(&outer)
                .unwrap()
                .iter()
                .map(|w| w.construct.as_str())
                .collect::<Vec<_>>(),
            [
                "quantifier",
                "nonlinear multiplication",
                "non-constant division",
                "exponentiation"
            ]
        );
        assert!(
            classify_refinement(&Liquid::new(LiquidNode::Hole, Some(default_location())))
                .unwrap()
                .is_empty()
        );
    }
}
