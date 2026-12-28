//! Expand structural induction into ordinary recursive calls and match
//! expressions. This transformation does not prove termination or the theorem.
use crate::{location::Location, multiplicity::Multiplicity, surface_ast::*};
#[derive(Clone, Debug, Eq, PartialEq, serde::Serialize)]
pub struct ProofElaborationError {
    pub message: String,
    pub loc: Location,
}
type Result<T> = std::result::Result<T, ProofElaborationError>;
fn error(message: impl Into<String>, loc: &Location) -> ProofElaborationError {
    ProofElaborationError {
        message: message.into(),
        loc: loc.clone(),
    }
}
fn carrier(mut ty: &SType) -> &SType {
    while let STypeNode::SRefinedType { ty: base, .. } = &*ty.node {
        ty = base;
    }
    ty
}
struct Expansion<'a> {
    def: &'a Definition,
    datatypes: Vec<&'a InductiveDecl>,
    metrics: Vec<STerm>,
}
impl Expansion<'_> {
    fn branch(&mut self, b: &SMatchBranch) -> Result<SMatchBranch> {
        Ok(SMatchBranch {
            body: self.term(&b.body)?,
            ..b.clone()
        })
    }
    fn term(&mut self, t: &STerm) -> Result<STerm> {
        use STermNode::*;
        let node = match &*t.node {
            SInduction {
                scrutinee,
                branches,
            } => {
                let target = self
                    .def
                    .args
                    .iter()
                    .find(|(n, _)| n.pretty() == scrutinee.pretty())
                    .map(|(_, t)| carrier(t));
                let Some(STypeNode::STypeConstructor { name, .. }) = target.map(|t| &*t.node)
                else {
                    return Err(error(
                        "induction requires a named datatype parameter.",
                        &t.loc,
                    ));
                };
                let Some(datatype) = self
                    .datatypes
                    .iter()
                    .find(|d| d.name.pretty() == name.pretty())
                    .copied()
                else {
                    return Err(error(
                        format!("No inductive declaration found for {}.", name.pretty()),
                        &t.loc,
                    ));
                };
                let mut result = Vec::new();
                for b in branches {
                    let Some(c) = datatype
                        .constructors
                        .iter()
                        .find(|c| c.name.pretty() == b.constructor.pretty())
                    else {
                        return Err(error(
                            format!("Unknown induction constructor {}.", b.constructor),
                            &b.loc,
                        ));
                    };
                    let recursive:Vec<_>=c.args.iter().enumerate().filter_map(|(i,(_,ty))|{
                        matches!(&*carrier(ty).node,STypeNode::STypeConstructor{name,..} if name.pretty()==datatype.name.pretty()).then_some(i)
                    }).collect();
                    let arity = c.args.len();
                    if b.binders.len() != arity + recursive.len() {
                        return Err(error(
                            format!(
                                "Induction case {} expects {arity} fields and {} induction hypotheses.",
                                b.constructor,
                                recursive.len()
                            ),
                            &b.loc,
                        ));
                    }
                    let mut facts = Vec::new();
                    for (i, ih) in recursive.into_iter().zip(&b.binders[arity..]) {
                        let mut call = STerm::var(self.def.name.clone(), b.loc.clone());
                        for (name, _) in &self.def.args {
                            let arg = if name.pretty() == scrutinee.pretty() {
                                &b.binders[i]
                            } else {
                                name
                            };
                            call = STerm::app(
                                call,
                                STerm::var(arg.clone(), b.loc.clone()),
                                b.loc.clone(),
                            );
                        }
                        facts.push((ih.clone(), call));
                    }
                    let mut body = self.term(&b.body)?;
                    for (name, proof) in facts.into_iter().rev() {
                        body = STerm::let_(
                            name,
                            Some(proof),
                            body,
                            Multiplicity::Omega,
                            b.loc.clone(),
                        );
                    }
                    result.push(SMatchBranch {
                        binders: b.binders[..arity].to_vec(),
                        body,
                        ..b.clone()
                    });
                }
                if self.metrics.is_empty() {
                    let Some(measure) = datatype
                        .measures
                        .iter()
                        .find(|m| m.name.pretty() == "structuralRank")
                    else {
                        return Err(error(
                            "Provide decreasing_by [...] for induction on this datatype.",
                            &t.loc,
                        ));
                    };
                    self.metrics.push(STerm::app(
                        STerm::new(
                            SQualifiedVar {
                                qualifier: datatype.name.pretty().into(),
                                name: measure.name.clone(),
                            },
                            t.loc.clone(),
                        ),
                        STerm::var(scrutinee.clone(), t.loc.clone()),
                        t.loc.clone(),
                    ));
                }
                SMatch {
                    scrutinee: STerm::var(scrutinee.clone(), t.loc.clone()),
                    branches: result,
                }
            }
            // Source dataclass traversal visits direct STerm fields and lists
            // of match branches, not types or arbitrary tuples of metrics.
            SAnnotation { expr, ty } => SAnnotation {
                expr: self.term(expr)?,
                ty: ty.clone(),
            },
            SApplication { fun, arg } => SApplication {
                fun: self.term(fun)?,
                arg: self.term(arg)?,
            },
            SAbstraction { var_name, body } => SAbstraction {
                var_name: var_name.clone(),
                body: self.term(body)?,
            },
            SLet {
                var_name,
                var_value,
                body,
                multiplicity,
            } => SLet {
                var_name: var_name.clone(),
                var_value: var_value.as_ref().map(|v| self.term(v)).transpose()?,
                body: self.term(body)?,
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
            } => SRec {
                var_name: var_name.clone(),
                var_type: var_type.clone(),
                var_value: self.term(var_value)?,
                body: self.term(body)?,
                decreasing_by: decreasing_by.clone(),
                multiplicity: *multiplicity,
                mutual_group_id: mutual_group_id.clone(),
                companions: companions.clone(),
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
            SMatch {
                scrutinee,
                branches,
            } => SMatch {
                scrutinee: self.term(scrutinee)?,
                branches: branches
                    .iter()
                    .map(|b| self.branch(b))
                    .collect::<Result<_>>()?,
            },
            STypeAbstraction { name, kind, body } => STypeAbstraction {
                name: name.clone(),
                kind: kind.clone(),
                body: self.term(body)?,
            },
            SRefinementAbstraction { name, sort, body } => SRefinementAbstraction {
                name: name.clone(),
                sort: sort.clone(),
                body: self.term(body)?,
            },
            STypeApplication { body, ty } => STypeApplication {
                body: self.term(body)?,
                ty: ty.clone(),
            },
            SRefinementApplication { body, refinement } => SRefinementApplication {
                body: self.term(body)?,
                refinement: self.term(refinement)?,
            },
            _ => return Ok(t.clone()),
        };
        Ok(STerm::new(node, t.loc.clone()))
    }
}
pub fn expand_induction(p: &Program, imported: &[InductiveDecl]) -> Result<Program> {
    let datatypes: Vec<_> = p.inductive_decls.iter().chain(imported).collect();
    let mut definitions = Vec::new();
    for d in &p.definitions {
        let mut expansion = Expansion {
            def: d,
            datatypes: datatypes.clone(),
            metrics: d.decreasing_by.clone(),
        };
        let body = expansion.term(&d.body)?;
        definitions.push(Definition {
            body,
            decreasing_by: expansion.metrics,
            ..d.clone()
        });
    }
    Ok(Program {
        definitions,
        ..p.clone()
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{name::FreshCounter, surface_transform::parse_program};
    #[test]
    fn induction_produces_checked_recursive_call_and_metric_not_an_axiom() {
        let source = "inductive Nat a |zero:Nat a |succ(n:Nat a):Nat a + structuralRank(n:Nat a):Int\ntheorem self(n:Nat Int):n=n:=by\n  induction n with\n  |zero => smt\n  |succ x ih => smt\n";
        let p = parse_program(source, "test.ae", &mut FreshCounter::default()).unwrap();
        let p = expand_induction(&p, &[]).unwrap();
        let d = &p.definitions[0];
        assert_eq!(d.decreasing_by.len(), 1);
        assert!(d.decreasing_by[0].to_string().contains("structuralRank"));
        let STermNode::SMatch { branches, .. } = &*d.body.node else {
            panic!("match")
        };
        assert_eq!(branches[1].binders.len(), 1);
        let STermNode::SLet {
            var_name,
            var_value: Some(value),
            ..
        } = &*branches[1].body.node
        else {
            panic!("checked hypothesis")
        };
        assert_eq!(var_name.pretty(), "ih");
        assert!(value.to_string().contains("self"));
        assert!(value.to_string().contains("x"));
    }
}
