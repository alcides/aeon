//! Independent structural bounded Boolean CNF contract. Solver-generated
//! templates are proposals, not evidence that the actual program is CNF.
use crate::{
    ast::{CoreValue, DecimalInt, Term, TermNode, Type, TypeNode},
    decorators::Metadata,
    multiplicity::Multiplicity,
    name::Name,
};
use serde::Serialize;
use std::{
    cmp::Ordering,
    collections::{HashMap, HashSet},
};

pub type LiteralKey = (Name, bool);
pub type Clause = Vec<LiteralKey>;
pub type Cnf = Vec<Clause>;
#[derive(Clone, Debug, Eq, PartialEq, Serialize)]
#[serde(tag = "status", rename_all = "snake_case")]
pub enum CnfError {
    InvalidSyntax { reason: String },
    ResourceLimit,
}
type Result<T> = std::result::Result<T, CnfError>;
const MAX_NODES: usize = 10_000;
const MAX_DEPTH: usize = 512;

fn invalid(reason: impl Into<String>) -> CnfError {
    CnfError::InvalidSyntax {
        reason: reason.into(),
    }
}
fn base(ty: &Type) -> &Type {
    match &*ty.node {
        TypeNode::Refined { base, .. } => base,
        _ => ty,
    }
}
fn unannotate(mut term: &Term) -> Result<&Term> {
    for _ in 0..MAX_NODES {
        term = match &*term.node {
            TermNode::Annotation { expr, .. } => expr,
            TermNode::TypeApplication { body, .. } => body,
            _ => return Ok(term),
        };
    }
    Err(CnfError::ResourceLimit)
}
fn application(mut term: &Term) -> Result<(&Term, Vec<&Term>)> {
    let mut args = vec![];
    term = unannotate(term)?;
    while let TermNode::Application { fun, arg } = &*term.node {
        if args.len() == MAX_NODES {
            return Err(CnfError::ResourceLimit);
        }
        args.push(arg);
        term = unannotate(fun)?;
    }
    args.reverse();
    Ok((term, args))
}
fn literal_cmp(a: &LiteralKey, b: &LiteralKey) -> Ordering {
    a.0.pretty()
        .cmp(b.0.pretty())
        .then_with(|| a.0.id().cmp(b.0.id()))
        .then_with(|| a.1.cmp(&b.1))
}
fn clause_cmp(a: &Clause, b: &Clause) -> Ordering {
    for (x, y) in a.iter().zip(b) {
        let cmp = literal_cmp(x, y);
        if cmp != Ordering::Equal {
            return cmp;
        }
    }
    a.len().cmp(&b.len())
}

// Immutable lexical alias chain: each initializer sees the environment
// at its definition, not the environment at the eventual use.
struct Alias<'a> {
    name: &'a Name,
    value: &'a Term,
    parent: Option<&'a Alias<'a>>,
}
fn lookup<'a>(
    mut env: Option<&'a Alias<'a>>,
    name: &Name,
) -> Option<(&'a Term, Option<&'a Alias<'a>>)> {
    while let Some(alias) = env {
        if alias.name == name {
            return Some((alias.value, alias.parent));
        }
        env = alias.parent;
    }
    None
}
enum Fragment {
    Clauses(Cnf),
    Clause(HashSet<LiteralKey>),
    Constant(bool),
}
impl Fragment {
    fn clauses(self) -> Result<Cnf> {
        match self {
            Fragment::Clauses(xs) => Ok(xs),
            _ => Err(invalid("unexpected conjunction shape")),
        }
    }
    fn disjunction(self) -> Result<Option<HashSet<LiteralKey>>> {
        match self {
            Fragment::Constant(true) => Ok(None),
            Fragment::Constant(false) => Ok(Some(HashSet::new())),
            Fragment::Clause(xs) => Ok(Some(xs)),
            _ => Err(invalid("unexpected disjunction shape")),
        }
    }
}
struct Normalizer<'a> {
    allowed: &'a HashSet<Name>,
    remaining: usize,
}
impl Normalizer<'_> {
    fn visit<'a>(
        &mut self,
        term: &'a Term,
        env: Option<&'a Alias<'a>>,
        conjunction: bool,
        negative: bool,
        depth: usize,
    ) -> Result<Fragment> {
        self.remaining = self
            .remaining
            .checked_sub(1)
            .ok_or(CnfError::ResourceLimit)?;
        if depth > MAX_DEPTH {
            return Err(CnfError::ResourceLimit);
        }
        let term = unannotate(term)?;
        if let TermNode::Let {
            var_name,
            var_value,
            body,
            multiplicity,
        } = &*term.node
        {
            if *multiplicity != Multiplicity::Omega {
                return Err(invalid("CNF requires unrestricted bindings"));
            }
            // Source validates even a never-used initializer.
            self.visit(var_value, env, true, false, depth + 1)?;
            let alias = Alias {
                name: var_name,
                value: var_value,
                parent: env,
            };
            return self.visit(body, Some(&alias), conjunction, negative, depth + 1);
        }
        if let TermNode::Var { name } = &*term.node
            && let Some((value, captured)) = lookup(env, name)
        {
            return self.visit(value, captured, conjunction, negative, depth + 1);
        }
        let (head, args) = application(term)?;
        let op = match &*head.node {
            TermNode::Var { name } if name.id() == &0.into() => name.pretty(),
            _ => "",
        };
        if conjunction {
            if op == "&&" && args.len() == 2 {
                let mut left = self
                    .visit(args[0], env, true, false, depth + 1)?
                    .clauses()?;
                left.extend(
                    self.visit(args[1], env, true, false, depth + 1)?
                        .clauses()?,
                );
                return Ok(Fragment::Clauses(left));
            }
            let clause = self
                .visit(term, env, false, false, depth + 1)?
                .disjunction()?;
            return Ok(Fragment::Clauses(match clause {
                None => vec![],
                Some(xs) => {
                    let mut xs = xs.into_iter().collect::<Vec<_>>();
                    xs.sort_by(literal_cmp);
                    vec![xs]
                }
            }));
        }
        if op == "||" && args.len() == 2 && !negative {
            let left = self
                .visit(args[0], env, false, false, depth + 1)?
                .disjunction()?;
            let right = self
                .visit(args[1], env, false, false, depth + 1)?
                .disjunction()?;
            let (Some(mut left), Some(right)) = (left, right) else {
                return Ok(Fragment::Constant(true));
            };
            left.extend(right);
            if left.iter().any(|(n, p)| left.contains(&(n.clone(), !p))) {
                return Ok(Fragment::Constant(true));
            }
            return Ok(Fragment::Clause(left));
        }
        if op == "!" && args.len() == 1 {
            return self.visit(args[0], env, false, !negative, depth + 1);
        }
        if let TermNode::Literal {
            literal: CoreValue::Bool(value),
            ty,
        } = &*term.node
            && ty.source_eq(&Type::builtin("Bool"))
        {
            return Ok(Fragment::Constant(*value != negative));
        }
        if let TermNode::Var { name } = &*term.node
            && self.allowed.contains(name)
        {
            return Ok(Fragment::Clause(HashSet::from([(name.clone(), !negative)])));
        }
        Err(invalid(
            "CNF clauses must contain only Boolean input literals; helper calls and non-CNF syntax are unsupported",
        ))
    }
}
/// Source normalization deliberately does NOT distribute arbitrary syntax.
pub fn normalize(term: &Term, allowed: &HashSet<Name>, max_nodes: usize) -> Result<Cnf> {
    let mut clauses = Normalizer {
        allowed,
        remaining: max_nodes,
    }
    .visit(term, None, true, false, 0)?
    .clauses()?;
    if clauses.iter().any(Vec::is_empty) {
        return Ok(vec![vec![]]);
    }
    clauses.sort_by(clause_cmp);
    clauses.dedup();
    Ok(clauses)
}

#[derive(Clone, Debug, Serialize)]
pub struct DefinitionEvidence {
    pub function: Name,
    pub limit: DecimalInt,
    pub clauses: Cnf,
}
#[derive(Clone, Debug, Serialize)]
#[serde(tag = "status", rename_all = "snake_case")]
pub enum CnfCheckEnd {
    Passed,
    Rejected { function: Name, reason: String },
    ResourceLimit { function: Option<Name> },
    Skipped { reason: String },
}
#[derive(Clone, Debug, Serialize)]
pub struct CnfCheck {
    pub end: CnfCheckEnd,
    pub definitions: Vec<DefinitionEvidence>,
}
impl CnfCheck {
    pub fn passed(&self) -> bool {
        matches!(self.end, CnfCheckEnd::Passed)
    }
    pub fn skipped(reason: impl Into<String>) -> Self {
        Self {
            end: CnfCheckEnd::Skipped {
                reason: reason.into(),
            },
            definitions: vec![],
        }
    }
}
fn definition(ty: &Type, value: &Term) -> Result<Cnf> {
    let mut allowed = HashSet::new();
    let mut ty = ty;
    let mut body = unannotate(value)?;
    let mut count = 0;
    while let TypeNode::Abstraction {
        var_type,
        result,
        multiplicity,
        ..
    } = &*ty.node
    {
        count += 1;
        if count > MAX_DEPTH {
            return Err(CnfError::ResourceLimit);
        }
        if !base(var_type).source_eq(&Type::builtin("Bool")) || *multiplicity != Multiplicity::Omega
        {
            return Err(invalid("CNF requires unrestricted Boolean parameters"));
        }
        let TermNode::Abstraction {
            var_name,
            body: next,
        } = &*body.node
        else {
            return Err(invalid("CNF requires one abstraction per parameter"));
        };
        allowed.insert(var_name.clone());
        ty = result;
        body = unannotate(next)?;
    }
    if !base(ty).source_eq(&Type::builtin("Bool")) {
        return Err(invalid("CNF requires Boolean result"));
    }
    normalize(body, &allowed, MAX_NODES)
}
/// Check every declared bound against the *completed* whole program, not
/// only the synthesized hole, and retain counts and rejection categories.
pub fn check_program(mut program: &Term, metadata: &Metadata) -> CnfCheck {
    let mut pending = metadata
        .functions
        .iter()
        .filter_map(|(n, e)| {
            e.bounded_cnf
                .as_ref()
                .map(|limit| (n.clone(), limit.clone()))
        })
        .collect::<HashMap<_, _>>();
    let mut definitions = vec![];
    let mut steps = 0;
    let end = loop {
        if pending.is_empty() {
            break CnfCheckEnd::Passed;
        }
        steps += 1;
        if steps > MAX_NODES {
            break CnfCheckEnd::ResourceLimit { function: None };
        }
        let (name, body, rec) = match &*program.node {
            TermNode::Rec {
                var_name,
                var_type,
                var_value,
                body,
                ..
            } => (var_name, body, Some((var_type, var_value))),
            TermNode::Let { var_name, body, .. } => (var_name, body, None),
            _ => {
                let function = pending
                    .keys()
                    .min_by(|a, b| a.pretty().cmp(b.pretty()).then_with(|| a.id().cmp(b.id())))
                    .expect("pending nonempty")
                    .clone();
                break CnfCheckEnd::Rejected {
                    function,
                    reason: "missing bounded-CNF definition".into(),
                };
            }
        };
        if let Some(limit) = pending.remove(name) {
            let Some((ty, value)) = rec else {
                break CnfCheckEnd::Rejected {
                    function: name.clone(),
                    reason: "bounded-CNF requires a typed Rec definition".into(),
                };
            };
            if limit.0 < 0.into() {
                break CnfCheckEnd::Rejected {
                    function: name.clone(),
                    reason: "negative bounded-CNF limit".into(),
                };
            }
            match definition(ty, value) {
                Ok(clauses) => {
                    let too_many = num_bigint::BigInt::from(clauses.len()) > limit.0;
                    definitions.push(DefinitionEvidence {
                        function: name.clone(),
                        limit,
                        clauses,
                    });
                    if too_many {
                        break CnfCheckEnd::Rejected {
                            function: name.clone(),
                            reason: "CNF exceeds declared clause bound".into(),
                        };
                    }
                }
                Err(CnfError::ResourceLimit) => {
                    break CnfCheckEnd::ResourceLimit {
                        function: Some(name.clone()),
                    };
                }
                Err(CnfError::InvalidSyntax { reason }) => {
                    break CnfCheckEnd::Rejected {
                        function: name.clone(),
                        reason,
                    };
                }
            }
        }
        program = body;
    };
    CnfCheck { end, definitions }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        ast::{TermNode, default_location},
        multiplicity::Multiplicity,
    };
    fn term(node: TermNode) -> Term {
        Term::new(node, default_location())
    }
    fn var(n: &Name) -> Term {
        term(TermNode::Var { name: n.clone() })
    }
    fn boolean(value: bool) -> Term {
        term(TermNode::Literal {
            literal: CoreValue::Bool(value),
            ty: Type::builtin("Bool"),
        })
    }
    fn app(op: &str, a: Term, b: Term) -> Term {
        let fun = term(TermNode::Application {
            fun: var(&Name::new(op, 0)),
            arg: a,
        });
        term(TermNode::Application { fun, arg: b })
    }
    #[test]
    fn exact_alias_capture_and_unused_initializer_guard() {
        let x = Name::new("x", 1);
        let x2 = Name::new("x", 2);
        let alias = Name::new("alias", 3);
        let allowed = HashSet::from([x.clone(), x2.clone()]);
        let body = term(TermNode::Let {
            var_name: x.clone(),
            var_value: var(&x2),
            body: var(&alias),
            multiplicity: Multiplicity::Omega,
        });
        let whole = term(TermNode::Let {
            var_name: alias.clone(),
            var_value: var(&x),
            body,
            multiplicity: Multiplicity::Omega,
        });
        assert_eq!(
            normalize(&whole, &allowed, 10000).unwrap(),
            vec![vec![(x.clone(), true)]]
        );
        let bad = term(TermNode::Let {
            var_name: alias,
            var_value: app("==", var(&x), var(&x2)),
            body: boolean(true),
            multiplicity: Multiplicity::Omega,
        });
        assert!(matches!(
            normalize(&bad, &allowed, 10000),
            Err(CnfError::InvalidSyntax { .. })
        ));
        assert_eq!(
            normalize(&boolean(true), &allowed, 1),
            Err(CnfError::ResourceLimit)
        );
    }

    #[test]
    fn false_conjunction_still_checks_all_syntax_and_canonicalizes_empty_clause() {
        let x = Name::new("x", 1);
        let allowed = HashSet::from([x.clone()]);
        assert_eq!(
            normalize(&app("&&", boolean(false), var(&x)), &allowed, 1000).unwrap(),
            vec![vec![]]
        );
        assert!(matches!(
            normalize(
                &app("&&", boolean(false), app("==", var(&x), var(&x))),
                &allowed,
                1000
            ),
            Err(CnfError::InvalidSyntax { .. })
        ));
        assert_eq!(
            normalize(&app("&&", var(&x), var(&x)), &allowed, 1000).unwrap(),
            vec![vec![(x, true)]]
        );
    }
}
