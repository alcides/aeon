//! Runtime refinement contracts. This is separate from the authoritative
//! static checker and shares the actual evaluator, not a proof oracle.
use super::*;
use crate::{
    ast::{Liquid, LiquidNode, Literal, Type, TypeNode},
    bindings::BinderData,
    core_typing::TypingContext,
    location::Location,
};
use std::collections::{HashMap, HashSet};

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Blame {
    Caller,
    Callee,
}
impl std::fmt::Display for Blame {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(match self {
            Self::Caller => "caller",
            Self::Callee => "callee",
        })
    }
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ContractViolation {
    pub blame: Blame,
    pub binding: Name,
    pub predicate: Liquid,
    pub location: Location,
}
impl std::fmt::Display for ContractViolation {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(
            f,
            "Contract violation (blame: {}): binding '{}' does not satisfy refinement `{}`.",
            self.blame,
            self.binding.pretty(),
            self.predicate
        )
    }
}

#[derive(Debug)]
pub(super) struct ContractState {
    uninterpreted: HashSet<Name>,
    runtime: HashMap<Name, Value>,
}
#[derive(Clone, Debug)]
pub struct ContractClosure {
    inner: Value,
    ty: Type,
    callee: Name,
    loc: Location,
    captured: Bindings,
    positive: Blame,
    negative: Blame,
    // Source ordinary Rec closes over its own wrapped value. Callback
    // wrappers do not replace the self identity of an existing function.
    tie_recursive: bool,
}
fn strip(mut ty: &Type) -> &Type {
    while let TypeNode::Polymorphism { body, .. } | TypeNode::RefinementPolymorphism { body, .. } =
        &*ty.node
    {
        ty = body;
    }
    ty
}
fn find(env: &Bindings, name: &Name) -> Option<Value> {
    env.iter().find(|(n, _)| n == name).map(|(_, v)| v.clone())
}

#[derive(Debug)]
enum LiquidError {
    Unevaluable,
    Runtime(RuntimeError),
}
impl From<RuntimeError> for LiquidError {
    fn from(e: RuntimeError) -> Self {
        match e {
            // These are the source eval_liquid_bool's deliberately skipped
            // arithmetic/type cases. Unported native/runtime resources and
            // actual nested contract violations must never become success.
            RuntimeError::TypeError | RuntimeError::ZeroDivision | RuntimeError::Overflow => {
                Self::Unevaluable
            }
            e => Self::Runtime(e),
        }
    }
}
type LiquidResult<T> = std::result::Result<T, LiquidError>;

fn bounded_predicate(root: &Liquid) -> Result<()> {
    let mut pending = vec![(root, 0usize)];
    let mut work = 1_000_000usize;
    while let Some((term, depth)) = pending.pop() {
        work = work.checked_sub(1).ok_or(RuntimeError::ResourceLimit)?;
        if depth > 128 {
            return Err(RuntimeError::ResourceLimit);
        }
        match &*term.node {
            LiquidNode::App { args, .. } => pending.extend(args.iter().map(|a| (a, depth + 1))),
            LiquidNode::Horn { argtypes, .. } => {
                pending.extend(argtypes.iter().map(|(a, _)| (a, depth + 1)))
            }
            _ => {}
        }
        if pending.len() > work {
            return Err(RuntimeError::ResourceLimit);
        }
    }
    Ok(())
}

impl Evaluator<'_> {
    fn charge_contract_capture(&mut self, n: usize) -> Result<()> {
        self.binding_budget = self
            .binding_budget
            .checked_sub(n.saturating_add(1))
            .ok_or(RuntimeError::ResourceLimit)?;
        Ok(())
    }
    pub fn enable_contracts(&mut self, context: &TypingContext) {
        let uninterpreted = context
            .scope
            .entries()
            .iter()
            .filter_map(|b| {
                if matches!(b.data(), BinderData::Uninterpreted(_)) {
                    Some(b.name().value())
                } else {
                    None
                }
            })
            .collect();
        let runtime = self.envs[0]
            .iter()
            .filter(|(_, v)| matches!(&**v, RuntimeValue::Callable(_)))
            .cloned()
            .collect();
        self.contracts = Some(ContractState {
            uninterpreted,
            runtime,
        });
    }
    pub(super) fn register_contract_callable(&mut self, name: &Name, value: &Value) {
        if let Some(state) = self.contracts.as_mut()
            && matches!(&**value, RuntimeValue::Callable(_))
        {
            state.runtime.insert(name.clone(), value.clone());
        }
    }
    pub(super) fn wrap_rec_contract(
        &mut self,
        value: Value,
        ty: &Type,
        name: &Name,
        loc: &Location,
        env: Env,
        tie_recursive: bool,
    ) -> Result<Value> {
        if self.contracts.is_none() {
            return Ok(value);
        }
        self.charge_contract_capture(self.envs[env].len())?;
        Ok(val(RuntimeValue::Callable(Callable::Contract(
            ContractClosure {
                inner: value,
                ty: ty.clone(),
                callee: name.clone(),
                loc: loc.clone(),
                captured: self.envs[env].clone(),
                positive: Blame::Callee,
                negative: Blame::Caller,
                tie_recursive,
            },
        ))))
    }
    pub(super) fn check_binding_contract(
        &mut self,
        value: &Value,
        ty: &Type,
        name: &Name,
        loc: &Location,
        env: Env,
        depth: usize,
    ) -> Result<()> {
        if self.contracts.is_none() || !matches!(&*strip(ty).node, TypeNode::Refined { .. }) {
            return Ok(());
        }
        self.charge_contract_capture(self.envs[env].len())?;
        let captured = self.envs[env].clone();
        self.check_return_contract(value, ty, name, loc, captured, Blame::Callee, env, depth)
    }

    fn liquid(
        &mut self,
        term: &Liquid,
        env: &Bindings,
        caller: Env,
        depth: usize,
    ) -> LiquidResult<Value> {
        self.tick(depth)?;
        match &*term.node {
            LiquidNode::Var { name } => find(env, name).ok_or(LiquidError::Unevaluable),
            LiquidNode::Literal { literal } => Ok(match literal {
                Literal::Unit => return Err(LiquidError::Unevaluable),
                Literal::Bool(b) => boolean(*b),
                Literal::Int(n) => int(n.0.clone()),
                Literal::Float(f) => val(RuntimeValue::Float(f64::from_bits(*f))),
                Literal::String(s) => val(RuntimeValue::String(s.clone())),
            }),
            LiquidNode::App { fun, args } => {
                let state = self.contracts.as_ref().expect("active contract state");
                if state.uninterpreted.contains(fun) {
                    return Err(LiquidError::Unevaluable);
                }
                let head = fun.pretty();
                let builtin = *fun == Name::new(head, 0);
                if builtin && head == "!" && args.len() == 1 {
                    return Ok(boolean(
                        !self.liquid(&args[0], env, caller, depth + 1)?.truth()?,
                    ));
                }
                if builtin
                    && args.len() == 2
                    && matches!(
                        head,
                        "==" | "!="
                            | "<"
                            | "<="
                            | ">"
                            | ">="
                            | "+"
                            | "-"
                            | "*"
                            | "&&"
                            | "||"
                            | "-->"
                            | "/"
                            | "%"
                    )
                {
                    let a = self.liquid(&args[0], env, caller, depth + 1)?;
                    let b = self.liquid(&args[1], env, caller, depth + 1)?;
                    return Ok(match head {
                        "&&" => boolean(a.truth()? && b.truth()?),
                        "||" => boolean(a.truth()? || b.truth()?),
                        "-->" => boolean(!a.truth()? || b.truth()?),
                        "/" | "%" => {
                            if !matches!(a.number(), Some(HostNumber::Int(_)))
                                || !matches!(b.number(), Some(HostNumber::Int(n)) if n.sign() != Sign::NoSign)
                            {
                                return Err(LiquidError::Unevaluable);
                            }
                            numeric(head, &a, &b)?
                        }
                        _ => self.primitive(head, &[a, b], caller, depth + 1)?,
                    });
                }
                // Lexical captured values take priority over registrations
                // from later calls. The source driver registers exact Name
                // keys, never a base-name fallback for resolved identifiers.
                let mut callee = find(env, fun)
                    .or_else(|| {
                        self.contracts
                            .as_ref()
                            .and_then(|s| s.runtime.get(fun).cloned())
                    })
                    .filter(|v| !matches!(&**v, RuntimeValue::Unit))
                    .ok_or(LiquidError::Unevaluable)?;
                let values = args
                    .iter()
                    .map(|arg| self.liquid(arg, env, caller, depth + 1))
                    .collect::<LiquidResult<Vec<_>>>()?;
                for value in values {
                    callee = self.apply(callee, value, caller, depth + 1)?;
                }
                Ok(callee)
            }
            _ => Err(LiquidError::Unevaluable),
        }
    }
    #[allow(clippy::too_many_arguments)]
    fn check_liquid_contract(
        &mut self,
        predicate: &Liquid,
        env: &Bindings,
        name: &Name,
        loc: &Location,
        blame: Blame,
        caller: Env,
        depth: usize,
    ) -> Result<()> {
        if matches!(
            &*predicate.node,
            LiquidNode::Literal {
                literal: Literal::Bool(true)
            }
        ) {
            return Ok(());
        }
        bounded_predicate(predicate)?;
        match self.liquid(predicate, env, caller, depth + 1) {
            Ok(v) if v.truth()? => Ok(()),
            Err(LiquidError::Unevaluable) => Ok(()),
            Err(LiquidError::Runtime(e)) => Err(e),
            Ok(_) => Err(RuntimeError::ContractViolation(Box::new(
                ContractViolation {
                    blame,
                    binding: name.clone(),
                    predicate: predicate.clone(),
                    location: loc.clone(),
                },
            ))),
        }
    }
    #[allow(clippy::too_many_arguments)]
    fn check_return_contract(
        &mut self,
        value: &Value,
        ty: &Type,
        name: &Name,
        loc: &Location,
        mut env: Bindings,
        blame: Blame,
        caller: Env,
        depth: usize,
    ) -> Result<()> {
        if let TypeNode::Refined {
            name: binder,
            refinement,
            ..
        } = &*strip(ty).node
        {
            put(&mut env, binder.clone(), value.clone());
            self.check_liquid_contract(refinement, &env, name, loc, blame, caller, depth)?;
        }
        Ok(())
    }
    pub(super) fn apply_contract(
        &mut self,
        wrapper: Value,
        contract: &ContractClosure,
        mut arg: Value,
        caller: Env,
        depth: usize,
    ) -> Result<Value> {
        let ty = strip(&contract.ty);
        self.charge_contract_capture(contract.captured.len())?;
        let mut env = contract.captured.clone();
        if let TypeNode::Abstraction {
            var_name,
            var_type,
            result,
            ..
        } = &*ty.node
        {
            put(&mut env, var_name.clone(), arg.clone());
            let argument_type = strip(var_type);
            if let TypeNode::Refined {
                name: binder,
                refinement,
                ..
            } = &*argument_type.node
            {
                bounded_predicate(refinement)?;
                let opened = refinement
                    .substitute(&Liquid::variable(var_name.clone()), binder)
                    .map_err(|_| RuntimeError::Assertion)?;
                self.check_liquid_contract(
                    &opened,
                    &env,
                    &contract.callee,
                    &contract.loc,
                    contract.negative,
                    caller,
                    depth,
                )?;
            }
            if matches!(&*argument_type.node, TypeNode::Abstraction { .. }) {
                // A callback moves in the opposite direction through the
                // boundary, so the positive/negative blame sides flip.
                self.charge_contract_capture(env.len())?;
                arg = val(RuntimeValue::Callable(Callable::Contract(
                    ContractClosure {
                        inner: arg,
                        ty: argument_type.clone(),
                        callee: contract.callee.clone(),
                        loc: contract.loc.clone(),
                        captured: env.clone(),
                        positive: contract.negative,
                        negative: contract.positive,
                        tie_recursive: false,
                    },
                )));
                put(&mut env, var_name.clone(), arg.clone());
            }
            let value = self.apply_with_self(
                contract.inner.clone(),
                arg,
                caller,
                depth + 1,
                contract.tie_recursive.then_some(wrapper),
            )?;
            let rest = strip(result);
            if matches!(&*rest.node, TypeNode::Abstraction { .. }) {
                return Ok(val(RuntimeValue::Callable(Callable::Contract(
                    ContractClosure {
                        inner: value,
                        ty: rest.clone(),
                        callee: contract.callee.clone(),
                        loc: contract.loc.clone(),
                        captured: env,
                        positive: contract.positive,
                        negative: contract.negative,
                        tie_recursive: false,
                    },
                ))));
            }
            self.check_return_contract(
                &value,
                rest,
                &contract.callee,
                &contract.loc,
                env,
                contract.positive,
                caller,
                depth,
            )?;
            Ok(value)
        } else {
            let value = self.apply_with_self(
                contract.inner.clone(),
                arg,
                caller,
                depth + 1,
                contract.tie_recursive.then_some(wrapper),
            )?;
            self.check_return_contract(
                &value,
                ty,
                &contract.callee,
                &contract.loc,
                env,
                contract.positive,
                caller,
                depth,
            )?;
            Ok(value)
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn contract_capture_and_expanded_predicate_fail_explicitly() {
        let reg = ConstructorRegistry::default();
        let mut evaluator = Evaluator::new(&reg);
        evaluator.enable_contracts(&TypingContext::new(vec![]));
        evaluator.binding_budget = 2;
        assert_eq!(
            evaluator.charge_contract_capture(3),
            Err(RuntimeError::ResourceLimit)
        );
        let mut term = Liquid::literal(Literal::Bool(true));
        for _ in 0..129 {
            term = Liquid::new(
                LiquidNode::App {
                    fun: Name::new("!", 0),
                    args: vec![term],
                },
                Some(crate::ast::default_location()),
            );
        }
        assert_eq!(bounded_predicate(&term), Err(RuntimeError::ResourceLimit));
    }
}
