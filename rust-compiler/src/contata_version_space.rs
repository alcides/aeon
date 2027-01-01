//! Contata's actual bottom-up CATA candidate space. This slice supports unary
//! Int/Bool members. Keep the source's List bank (nil/head/tail/isEmpty) even
//! for scalar signatures: it contributes both concrete and symbolic syntax.
//! A candidate here is not a solved program; SMT constraints and source
//! adapter binding/validation are separate subsequent phases.
use num_bigint::BigInt;
use serde::{Deserialize, Serialize};
use std::{
    collections::{BTreeSet, HashSet, VecDeque},
    sync::Arc,
    time::{Duration, Instant},
};

const MAX_ROUNDS: usize = 4;
const MAX_INPUTS: usize = 4096;
const MAX_MEMBERS: usize = 32;
const MAX_OPS: usize = 3_000_000;
const MAX_KEYS: usize = 1_000_000;
const MAX_SYNTAX: usize = 32_768;
const MAX_KEY_BYTES: usize = 128 * 1024 * 1024;

#[derive(Clone, Copy, Debug, Deserialize, Serialize, PartialEq, Eq)]
pub enum DslType {
    Int,
    Bool,
    List,
}
impl DslType {
    const ALL: [Self; 3] = [Self::Int, Self::Bool, Self::List];
    fn index(self) -> usize {
        match self {
            Self::Int => 0,
            Self::Bool => 1,
            Self::List => 2,
        }
    }
}

#[derive(Clone, Debug, Deserialize)]
pub struct MemberSig {
    pub name: String,
    pub arg_type: DslType,
    pub ret_type: DslType,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ScalarInput {
    Int(BigInt),
    Bool(bool),
}
impl ScalarInput {
    fn as_int(&self) -> BigInt {
        match self {
            Self::Int(v) => v.clone(),
            Self::Bool(v) => BigInt::from(u8::from(*v)),
        }
    }
}

/// Source _synthesize_group uses example Int inputs and their nonnegative
/// predecessors, excluding Bool even though Python Bool is an Int subclass.
pub fn scalar_observation_inputs(inputs: &[ScalarInput]) -> Vec<ScalarInput> {
    let values = inputs
        .iter()
        .filter_map(|v| match v {
            ScalarInput::Int(n) => Some(n.clone()),
            ScalarInput::Bool(_) => None,
        })
        .collect::<BTreeSet<_>>();
    let mut result = values.clone();
    for value in values {
        let pred: BigInt = value - 1;
        if pred >= BigInt::from(0) {
            result.insert(pred);
        }
    }
    result.into_iter().map(ScalarInput::Int).collect()
}

#[derive(Clone, Debug)]
pub enum BodyNode {
    Var(String),
    Int(BigInt),
    Bool(bool),
    /// A fully applied, curried source transition; size includes its head
    /// Var but not the Application constructors.
    App(String, Vec<Body>),
    If(Body, Body, Body),
}

#[derive(Clone, Debug)]
pub struct Body(Arc<BodyData>);
#[derive(Debug)]
struct BodyData {
    node: BodyNode,
    syntax: String,
    size: usize,
    recursive: bool,
}
impl Body {
    fn new(node: BodyNode, members: &HashSet<String>) -> Result<Self, SpaceError> {
        let (syntax, size, recursive) = match &node {
            BodyNode::Var(name) => (name.clone(), 1, members.contains(name)),
            BodyNode::Int(n) => (n.to_string(), 1, false),
            BodyNode::Bool(b) => (b.to_string(), 1, false),
            BodyNode::App(name, args) => {
                let mut syntax = name.clone();
                let mut size = 1usize;
                for arg in args {
                    size = size.saturating_add(arg.size());
                    syntax = format!("({syntax} {})", arg.syntax());
                }
                (
                    syntax,
                    size,
                    members.contains(name) || args.iter().any(Self::recursive),
                )
            }
            BodyNode::If(c, t, e) => (
                format!(
                    "(if {} then {} else {})",
                    c.syntax(),
                    t.syntax(),
                    e.syntax()
                ),
                1usize
                    .saturating_add(c.size())
                    .saturating_add(t.size())
                    .saturating_add(e.size()),
                c.recursive() || t.recursive() || e.recursive(),
            ),
        };
        if syntax.len() > MAX_SYNTAX {
            return Err(SpaceError::ResourceLimit);
        }
        Ok(Self(Arc::new(BodyData {
            node,
            syntax,
            size,
            recursive,
        })))
    }
    pub fn node(&self) -> &BodyNode {
        &self.0.node
    }
    pub fn syntax(&self) -> &str {
        &self.0.syntax
    }
    pub fn size(&self) -> usize {
        self.0.size
    }
    pub fn recursive(&self) -> bool {
        self.0.recursive
    }
    fn same_object(&self, other: &Self) -> bool {
        Arc::ptr_eq(&self.0, &other.0)
    }

    /// The source concrete evaluator does NOT fold If and deliberately has
    /// no Bool-parameter case in _concrete_bool. A Bool input passed to
    /// _concrete_int's x case is a Python Int for numeric equality/arithmetic.
    pub fn concrete_int(&self, input: &ScalarInput) -> Option<BigInt> {
        match self.node() {
            BodyNode::Int(n) => Some(n.clone()),
            BodyNode::Var(n) if n == "x" => Some(input.as_int()),
            BodyNode::App(n, a) if a.len() == 2 && (n == "-" || n == "+") => {
                let l = a[0].concrete_int(input)?;
                let r = a[1].concrete_int(input)?;
                Some(if n == "-" { l - r } else { l + r })
            }
            // In the scalar-input fragment the only concrete List is nil;
            // head of nil is undefined. No list constructors are injected.
            _ => None,
        }
    }
    pub fn concrete_bool(&self, input: &ScalarInput) -> Option<bool> {
        match self.node() {
            BodyNode::Bool(b) => Some(*b),
            BodyNode::App(n, a) if n == "isEmpty" && a.len() == 1 => {
                a[0].concrete_empty_list().then_some(true)
            }
            BodyNode::App(n, a) if a.len() == 2 => {
                let l = a[0].concrete_int(input)?;
                let r = a[1].concrete_int(input)?;
                match n.as_str() {
                    "==" => Some(l == r),
                    "<" => Some(l < r),
                    "<=" => Some(l <= r),
                    ">" => Some(l > r),
                    ">=" => Some(l >= r),
                    _ => None,
                }
            }
            _ => None,
        }
    }
    fn concrete_empty_list(&self) -> bool {
        matches!(self.node(), BodyNode::Var(n) if n == "nil")
    }
    fn key(&self, ty: DslType, inputs: &[ScalarInput], merge: bool) -> Key {
        if merge {
            // Vectors are equivalent by Python equality: represent booleans
            // as 0/1 within the type-indexed bank. Empty vectors are concrete
            // even for symbolic terms, exactly as the source loop behaves.
            let v: Option<Vec<BigInt>> = inputs
                .iter()
                .map(|x| match ty {
                    DslType::Int => self.concrete_int(x),
                    DslType::Bool => self.concrete_bool(x).map(|b| BigInt::from(u8::from(b))),
                    DslType::List => self.concrete_empty_list().then(|| BigInt::from(0)),
                })
                .collect();
            if let Some(v) = v {
                return Key::Observed(v);
            }
        }
        Key::Syntax(self.syntax().to_owned())
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
enum Key {
    Syntax(String),
    Observed(Vec<BigInt>),
}

#[derive(Clone, Copy, Debug, Deserialize)]
pub struct SpaceOptions {
    pub max_size: usize,
    pub max_bank: usize,
    pub cond_head: usize,
    pub rec_head: usize,
    pub rec_keep: usize,
    pub merge_observations: bool,
}
impl Default for SpaceOptions {
    fn default() -> Self {
        Self {
            max_size: 4,
            max_bank: 48,
            cond_head: 16,
            rec_head: 64,
            rec_keep: 64,
            merge_observations: true,
        }
    }
}

#[derive(Clone, Copy, Debug, Serialize, PartialEq, Eq)]
#[serde(rename_all = "snake_case")]
pub enum SpaceError {
    UnsupportedSignature,
    InvalidMembers,
    ResourceLimit,
    Timeout,
}
type Bank = [Vec<Body>; 3];
fn ordered(terms: &[Body]) -> Vec<Body> {
    let mut terms = terms.to_vec();
    terms.sort_by_key(Body::size); // stable source insertion order among ties
    terms
}
fn cap(terms: &[Body], options: SpaceOptions) -> Vec<Body> {
    let sorted = ordered(terms);
    let primary = sorted.len().min(options.max_bank);
    sorted[..primary]
        .iter()
        .chain(
            sorted[primary..]
                .iter()
                .filter(|t| t.recursive())
                .take(options.rec_keep),
        )
        .cloned()
        .collect()
}
const SCALAR_AND_LIST_OPS: [(&str, &[DslType], DslType); 9] = [
    ("-", &[DslType::Int, DslType::Int], DslType::Int),
    ("+", &[DslType::Int, DslType::Int], DslType::Int),
    ("==", &[DslType::Int, DslType::Int], DslType::Bool),
    ("<", &[DslType::Int, DslType::Int], DslType::Bool),
    ("<=", &[DslType::Int, DslType::Int], DslType::Bool),
    (">", &[DslType::Int, DslType::Int], DslType::Bool),
    ("isEmpty", &[DslType::List], DslType::Bool),
    ("head", &[DslType::List], DslType::Int),
    ("tail", &[DslType::List], DslType::List),
];

/// Lazy at the source's round boundary: a client can accept a candidate
/// before any subsequent depth is generated. Budget/resource failures are
/// explicit and distinct from exhaustion. Seen keys persist across cap
/// evictions, while terminal conditional results never re-enter the bank.
pub struct VersionSpace {
    members: Vec<MemberSig>,
    names: HashSet<String>,
    goal: DslType,
    inputs: Vec<ScalarInput>,
    options: SpaceOptions,
    bank: Bank,
    seen: [HashSet<Key>; 3],
    results: Bank,
    result_seen: [HashSet<String>; 3],
    emitted: HashSet<String>,
    pending: VecDeque<Body>,
    round: usize,
    operations: usize,
    keys: usize,
    key_bytes: usize,
    failure: Option<SpaceError>,
    deadline: Instant,
}
impl VersionSpace {
    pub fn new(
        members: Vec<MemberSig>,
        goal: DslType,
        inputs: Vec<ScalarInput>,
        options: SpaceOptions,
        timeout: Duration,
    ) -> Result<Self, SpaceError> {
        if members.is_empty()
            || members
                .iter()
                .any(|m| m.name.is_empty() || m.name.trim() != m.name)
        {
            return Err(SpaceError::InvalidMembers);
        }
        if goal == DslType::List
            || members
                .iter()
                .any(|m| m.arg_type == DslType::List || m.ret_type == DslType::List)
        {
            return Err(SpaceError::UnsupportedSignature);
        }
        if members.len() > MAX_MEMBERS
            || inputs.len() > MAX_INPUTS
            || inputs
                .iter()
                .any(|v| matches!(v, ScalarInput::Int(n) if n.bits() > 16_384))
            || options.max_size > MAX_ROUNDS
            || options.max_bank > 48
            || options.cond_head > 16
            || options.rec_head > 64
            || options.rec_keep > 64
        {
            return Err(SpaceError::ResourceLimit);
        }
        let names = members
            .iter()
            .map(|m| m.name.clone())
            .collect::<HashSet<_>>();
        let mut bank: Bank = Default::default();
        bank[members[0].arg_type.index()].push(Body::new(BodyNode::Var("x".into()), &names)?);
        for n in [0, 1] {
            bank[DslType::Int.index()].push(Body::new(BodyNode::Int(n.into()), &names)?);
        }
        for b in [true, false] {
            bank[DslType::Bool.index()].push(Body::new(BodyNode::Bool(b), &names)?);
        }
        bank[DslType::List.index()].push(Body::new(BodyNode::Var("nil".into()), &names)?);
        let seen = std::array::from_fn(|i| {
            bank[i]
                .iter()
                .map(|t| t.key(DslType::ALL[i], &inputs, options.merge_observations))
                .collect()
        });
        let keys = bank.iter().map(Vec::len).sum();
        let key_bytes = bank
            .iter()
            .flatten()
            .map(|t| t.syntax().len() * 3 + 128)
            .sum();
        let mut result = Self {
            members,
            names,
            goal,
            inputs,
            options,
            bank,
            seen,
            results: Default::default(),
            result_seen: Default::default(),
            emitted: HashSet::new(),
            pending: VecDeque::new(),
            round: 0,
            operations: 0,
            keys,
            key_bytes,
            failure: None,
            deadline: Instant::now()
                .checked_add(timeout)
                .ok_or(SpaceError::ResourceLimit)?,
        };
        // Atoms survive even if their observed keys collide.
        result.emit();
        Ok(result)
    }
    fn tick(&mut self) -> Result<(), SpaceError> {
        if Instant::now() >= self.deadline {
            return Err(SpaceError::Timeout);
        }
        self.operations += 1;
        if self.operations > MAX_OPS || self.keys > MAX_KEYS {
            Err(SpaceError::ResourceLimit)
        } else {
            Ok(())
        }
    }
    fn reserve(&mut self, weight: usize) -> Result<(), SpaceError> {
        self.keys = self.keys.saturating_add(1);
        self.key_bytes = self.key_bytes.saturating_add(weight);
        if self.keys > MAX_KEYS || self.key_bytes > MAX_KEY_BYTES {
            Err(SpaceError::ResourceLimit)
        } else {
            Ok(())
        }
    }
    fn add(&mut self, ty: DslType, candidate: Body) -> Result<(), SpaceError> {
        let i = ty.index();
        let key = candidate.key(ty, &self.inputs, self.options.merge_observations);
        if !self.seen[i].contains(&key) {
            let weight = match &key {
                Key::Syntax(s) => s.len(),
                Key::Observed(values) => values
                    .iter()
                    .map(|v| 32usize.saturating_add((v.bits() / 8) as usize))
                    .sum(),
            };
            self.reserve(
                candidate
                    .syntax()
                    .len()
                    .saturating_mul(3)
                    .saturating_add(weight)
                    .saturating_add(128),
            )?;
            self.seen[i].insert(key);
            self.bank[i].push(candidate);
        }
        Ok(())
    }
    fn add_result(&mut self, ty: DslType, candidate: Body) -> Result<(), SpaceError> {
        let i = ty.index();
        if !self.result_seen[i].contains(candidate.syntax()) {
            self.reserve(
                candidate
                    .syntax()
                    .len()
                    .saturating_mul(3)
                    .saturating_add(128),
            )?;
            self.result_seen[i].insert(candidate.syntax().to_owned());
            self.results[i].push(candidate);
        }
        Ok(())
    }
    fn emit(&mut self) {
        let i = self.goal.index();
        let mut candidates = self.bank[i].clone();
        candidates.extend(self.results[i].iter().cloned());
        candidates.sort_by_key(Body::size);
        for term in candidates {
            if self.emitted.insert(term.syntax().to_owned()) {
                self.pending.push_back(term);
            }
        }
    }
    fn app(&mut self, name: &str, args: Vec<Body>, ret: DslType) -> Result<(), SpaceError> {
        self.tick()?;
        let body = Body::new(BodyNode::App(name.into(), args), &self.names)?;
        self.add(ret, body)
    }
    fn transition(
        &mut self,
        snap: &Bank,
        name: &str,
        args: &[DslType],
        ret: DslType,
    ) -> Result<(), SpaceError> {
        match args {
            [a] => {
                for x in &snap[a.index()] {
                    self.app(name, vec![x.clone()], ret)?;
                }
            }
            [a, b] => {
                for x in &snap[a.index()] {
                    for y in &snap[b.index()] {
                        self.app(name, vec![x.clone(), y.clone()], ret)?;
                    }
                }
            }
            _ => unreachable!("only unary and binary transitions"),
        }
        Ok(())
    }
    fn grow(&mut self) -> Result<(), SpaceError> {
        let snap = std::array::from_fn(|i| cap(&self.bank[i], self.options));
        for (name, args, ret) in SCALAR_AND_LIST_OPS {
            self.transition(&snap, name, args, ret)?;
        }
        for member in self.members.clone() {
            self.transition(&snap, &member.name, &[member.arg_type], member.ret_type)?;
        }
        let conds = ordered(&snap[DslType::Bool.index()])
            .into_iter()
            .take(self.options.cond_head)
            .collect::<Vec<_>>();
        for ty in DslType::ALL {
            let i = ty.index();
            let bases = ordered(&snap[i])
                .into_iter()
                .take(self.options.cond_head)
                .chain(
                    ordered(&self.results[i])
                        .into_iter()
                        .take(self.options.cond_head),
                )
                .collect::<Vec<_>>();
            let recs = ordered(&self.bank[i])
                .into_iter()
                .filter(Body::recursive)
                .take(self.options.rec_head)
                .collect::<Vec<_>>();
            for cond in &conds {
                for base in &bases {
                    for rec in &recs {
                        self.tick()?;
                        if !base.same_object(rec) {
                            for (yes, no) in [(base, rec), (rec, base)] {
                                let term = Body::new(
                                    BodyNode::If(cond.clone(), yes.clone(), no.clone()),
                                    &self.names,
                                )?;
                                self.add_result(ty, term)?;
                            }
                        }
                    }
                }
            }
        }
        self.bank = std::array::from_fn(|i| cap(&self.bank[i], self.options));
        self.round += 1;
        self.emit();
        Ok(())
    }
    pub fn next_body(&mut self) -> Result<Option<Body>, SpaceError> {
        if let Some(error) = self.failure {
            return Err(error);
        }
        loop {
            if let Some(term) = self.pending.pop_front() {
                return Ok(Some(term));
            }
            if self.round == self.options.max_size {
                return Ok(None);
            }
            if let Err(error) = self.grow() {
                self.failure = Some(error);
                return Err(error);
            }
        }
    }
    pub fn round(&self) -> usize {
        self.round
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    fn member(name: &str, arg: DslType, ret: DslType) -> MemberSig {
        MemberSig {
            name: name.into(),
            arg_type: arg,
            ret_type: ret,
        }
    }
    #[test]
    fn source_observation_closure_omits_booleans_and_negative_predecessors() {
        let input = vec![
            ScalarInput::Bool(true),
            ScalarInput::Int((-2).into()),
            ScalarInput::Int(0.into()),
            ScalarInput::Int(3.into()),
            ScalarInput::Int(3.into()),
            ScalarInput::Bool(false),
        ];
        assert_eq!(
            scalar_observation_inputs(&input),
            [-2, 0, 2, 3]
                .into_iter()
                .map(|n| ScalarInput::Int(n.into()))
                .collect::<Vec<_>>()
        );
    }
    #[test]
    fn zero_deadline_does_not_generate_next_round_or_hide_timeout() {
        let mut space = VersionSpace::new(
            vec![member("f", DslType::Int, DslType::Int)],
            DslType::Int,
            vec![ScalarInput::Int(0.into())],
            SpaceOptions::default(),
            Duration::ZERO,
        )
        .unwrap();
        for atom in ["x", "0", "1"] {
            assert_eq!(space.next_body().unwrap().unwrap().syntax(), atom);
            assert_eq!(space.round(), 0);
        }
        assert!(matches!(space.next_body(), Err(SpaceError::Timeout)));
        assert!(matches!(space.next_body(), Err(SpaceError::Timeout)));
        assert_eq!(space.round(), 0);
    }
    #[test]
    fn empty_observations_keep_atoms_but_merge_symbolic_candidates() {
        let mut space = VersionSpace::new(
            vec![member("f", DslType::Int, DslType::Bool)],
            DslType::Bool,
            vec![],
            SpaceOptions {
                max_size: 1,
                ..Default::default()
            },
            Duration::from_secs(2),
        )
        .unwrap();
        assert_eq!(space.next_body().unwrap().unwrap().syntax(), "true");
        assert_eq!(space.next_body().unwrap().unwrap().syntax(), "false");
        assert!(space.next_body().unwrap().is_none());
    }
    #[test]
    fn list_signature_is_explicit_guard_not_dropped() {
        assert!(matches!(
            VersionSpace::new(
                vec![member("length", DslType::List, DslType::Int)],
                DslType::Int,
                vec![],
                SpaceOptions::default(),
                Duration::from_secs(1)
            ),
            Err(SpaceError::UnsupportedSignature)
        ));
    }
}
