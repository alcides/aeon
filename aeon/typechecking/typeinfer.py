from __future__ import annotations
from dataclasses import replace
from contextvars import ContextVar
from contextlib import contextmanager
from typing import Iterable

from loguru import logger

import aeon.logger.logger  # noqa: F401  — registers custom levels (SYNTH_TYPE etc.) at import.

from aeon.core.instantiation import type_substitution
from aeon.core.liquid import LiquidApp, LiquidTerm, liquid_free_vars
from aeon.core.types import Kinding, kind_compatible
from aeon.core.types import LiquidHornApplication, RefinementPolymorphism
from aeon.core.liquid import LiquidLiteralBool
from aeon.core.liquid import LiquidLiteralFloat
from aeon.core.liquid import LiquidLiteralInt
from aeon.core.liquid import LiquidLiteralString
from aeon.core.liquid import LiquidLiteralUnit
from aeon.core.liquid import LiquidVar
from aeon.core.liquid_ops import ops
from aeon.core.substitutions import (
    instantiate_refinement_in_type,
    instantiate_refinement_with_horn_in_type,
    liquefy,
    substitution_in_liquid,
    substitute_vartype,
    substitution_liquid_in_term,
    substitution_liquid_in_type,
)
from aeon.core.substitutions import substitution_in_type
from aeon.core.terms import Abstraction, RefinementAbstraction, RefinementApplication
from aeon.core.terms import Annotation
from aeon.core.terms import Application
from aeon.core.terms import Hole
from aeon.core.terms import ImplicitRefinementHole
from aeon.core.terms import If
from aeon.core.terms import Let
from aeon.core.terms import Literal
from aeon.core.terms import Rec
from aeon.core.terms import Term
from aeon.core.terms import TypeAbstraction
from aeon.core.terms import TypeApplication
from aeon.core.terms import Var
from aeon.core.types import AbstractionType, Kind, is_bare
from aeon.core.types import as_predicate_type
from aeon.core.types import ExistentialType, with_binders
from aeon.core.types import TypeConstructor
from aeon.core.types import RefinedType
from aeon.core.types import Type
from aeon.core.types import TypePolymorphism
from aeon.core.types import TypeVar
from aeon.core.types import t_bool
from aeon.core.types import t_float
from aeon.core.types import t_int
from aeon.core.types import t_string
from aeon.core.types import t_unit
from aeon.core.types import top
from aeon.core.types import type_free_term_vars
from aeon.errors import (
    AeonError,
    CoreInvalidApplicationError,
    CoreSubtypingError,
    CoreTypeApplicationRequiresBareTypesError,
    CoreTypeCheckingError,
    CoreVariableNotInContext,
    CoreWellformnessError,
    CoreWrongKindInTypeApplicationError,
    LiquidTypeCheckingFailedRelation,
    UnreachablePatternError,
)
from aeon.typechecking.context import RefinementBinder, TypingContext, UninterpretedBinder, VariableBinder
from aeon.typechecking.branch_evidence import (
    match_branch_evidence,
    match_refinement_obligation,
    stored_match_predicate,
)
from aeon.typechecking.entailment import entailment, entailment_context
from aeon.typechecking.termination import termination_metric_constraints
from aeon.typechecking.qualifiers import extract_qualifier_atoms
from aeon.typechecking.well_formed import wellformed
from aeon.verification.horn import fresh
from aeon.verification.sub import ensure_refined
from aeon.verification.sub import implication_constraint
from aeon.verification.sub import is_first_order_function
from aeon.verification.sub import sub
from aeon.verification.array_logic import ARRAY_CONSTRUCTORS, ARRAY_OPERATIONS, array_logical_body
from aeon.verification.vcs import conjoin, UninterpretedFunctionDeclaration
from aeon.verification.vcs import Constraint
from aeon.verification.vcs import LiquidConstraint
from aeon.verification.horn import solve
from aeon.verification.horn import apply_constraint
from aeon.verification.horn import contains_horn_constraint
from aeon.verification.horn import horn_assignment
from aeon.utils.location import FileLocation, Location
from aeon.utils.name import Name, fresh_counter
from aeon.verification.helpers import (
    constraint_location,
    conjunctive_normal_form,
    is_implication_true,
    prepare_vc_for_display,
    split_and_in_conclusion,
)

ctrue = LiquidConstraint(LiquidLiteralBool(True))


def _and(a: LiquidTerm, b: "LiquidTerm | None") -> LiquidTerm:
    """``a && b`` when ``b`` is present, otherwise just ``a``."""
    if b is None:
        return a
    return LiquidApp(Name("&&", 0), [a, b])


def _liquid_conjuncts(term: LiquidTerm) -> list[LiquidTerm]:
    if isinstance(term, LiquidApp) and term.fun.name == "&&" and len(term.args) == 2:
        return _liquid_conjuncts(term.args[0]) + _liquid_conjuncts(term.args[1])
    return [term]


def _obvious_refinement_contradiction(left: LiquidTerm, right: LiquidTerm) -> bool:
    """Recognise simple contradictory scalar facts without losing soundness.

    Datatype measures are declared in the full recursor VC, so a standalone
    reachability query cannot always be sent to Z3 with the right specialized
    sort.  This fallback is deliberately narrow; failure to recognize a pair
    leaves the normal SMT constraint path untouched.
    """

    facts = _liquid_conjuncts(left) + _liquid_conjuncts(right)
    for a in facts:
        if not isinstance(a, LiquidApp) or len(a.args) != 2 or a.fun.name not in {"==", ">", "<"}:
            continue
        for b in facts:
            if not isinstance(b, LiquidApp) or len(b.args) != 2 or a is b:
                continue
            if a.args[0] != b.args[0]:
                continue
            if a.args[1].__class__ is not LiquidLiteralInt or b.args[1].__class__ is not LiquidLiteralInt:
                continue
            av = a.args[1].value
            bv = b.args[1].value
            if a.fun.name == "==" and b.fun.name == ">" and av <= bv:
                return True
            if b.fun.name == "==" and a.fun.name == ">" and bv <= av:
                return True
            if a.fun.name == "==" and b.fun.name == "<" and av >= bv:
                return True
            if b.fun.name == "==" and a.fun.name == "<" and bv >= av:
                return True
    return False


def _strip_type_level_wrappers(t: Term) -> Term:
    while isinstance(t, TypeAbstraction) or isinstance(t, RefinementAbstraction) or isinstance(t, Annotation):
        if isinstance(t, TypeAbstraction):
            t = t.body
        elif isinstance(t, RefinementAbstraction):
            t = t.body
        else:
            t = t.expr
    return t


def _erase_return_refinement(ty: Type) -> Type:
    """Weaken ``ty``'s final codomain to its bare carrier type.

    Walks the function-type spine (type/refinement polymorphism and arrow
    binders) down to the return type; if that return type is a ``RefinedType``,
    drop the refinement, keeping only the underlying ``TypeConstructor``/
    ``TypeVar``.

    Used to weaken the *inductive hypothesis* of a recursive binding that has no
    well-founded termination metric. Typing a recursive call at the declared
    refined return type is only sound when the function provably terminates;
    without a metric, a non-terminating definition could otherwise "prove" an
    absurd codomain such as ``{r:Int | r > r}`` and poison downstream proofs.
    Argument refinements are left intact — they constrain how the function is
    *called*, not what it may *assume* about its own result.
    """
    if isinstance(ty, TypePolymorphism):
        return replace(ty, body=_erase_return_refinement(ty.body))
    if isinstance(ty, RefinementPolymorphism):
        return replace(ty, body=_erase_return_refinement(ty.body))
    if isinstance(ty, AbstractionType):
        return replace(ty, type=_erase_return_refinement(ty.type))
    if isinstance(ty, RefinedType):
        return _erase_return_refinement(ty.type)
    if isinstance(ty, TypeConstructor):
        return replace(ty, args=[_erase_return_refinement(a) for a in ty.args], refinements=[])
    return ty


_TRUSTED_NATIVE_HEADS = frozenset(Name(name, 0) for name in ("native", "native_import", "uninterpreted"))


def _is_trusted_native_value(t: Term) -> bool:
    """Whether a binding's value is a ``native``/``uninterpreted`` builtin.

    Such a definition is *trusted*: its declared type is an axiom (no body is
    checked), so the return refinement may be assumed at every call site
    (issue #378). Peels the abstraction/annotation wrappers a def body carries,
    then the application/type-application spine down to the head variable.
    """
    while True:
        match t:
            case Abstraction(_, body, _) | TypeAbstraction(_, _, body, _) | RefinementAbstraction(_, _, body, _):
                t = body
            case Annotation(expr, _, _):
                t = expr
            case _:
                break
    while True:
        match t:
            case Application(fun, _, _):
                t = fun
            case TypeApplication(body, _, _) | RefinementApplication(body, _, _):
                t = body
            case _:
                break
    return isinstance(t, Var) and t.name in _TRUSTED_NATIVE_HEADS


def _reflected_impl_for(
    name: Name,
    ty: Type,
    impl: Term,
    *,
    has_termination_metric: bool = False,
    context: TypingContext | None = None,
) -> tuple[tuple[Name, ...], LiquidTerm] | None:
    def has_horn(t: LiquidTerm) -> bool:
        if isinstance(t, LiquidHornApplication):
            return True
        if isinstance(t, LiquidApp):
            return any(has_horn(a) for a in t.args)
        return False

    if not isinstance(ty, AbstractionType):
        if not isinstance(ty, (TypePolymorphism, RefinementPolymorphism)):
            return None
    if not isinstance(impl, Term):
        return None
    current = _strip_type_level_wrappers(impl)
    impl_params: list[Name] = []
    while isinstance(current, Abstraction):
        impl_params.append(current.var_name)
        current = current.body
    ty_params: list[Name] = []
    ty_args: list[Type] = []
    cur_ty: Type = ty
    refinement_params: set[Name] = set()
    while isinstance(cur_ty, TypePolymorphism) or isinstance(cur_ty, RefinementPolymorphism):
        if isinstance(cur_ty, TypePolymorphism):
            cur_ty = cur_ty.body
        else:
            refinement_params.add(cur_ty.name)
            cur_ty = cur_ty.body
    while isinstance(cur_ty, AbstractionType):
        ty_params.append(cur_ty.var_name)
        ty_args.append(cur_ty.var_type)
        cur_ty = cur_ty.type
    # The Array size measure is declared as an uninterpreted function value,
    # without runtime lambdas. Its parameters still come from its signature.
    if not impl_params and name.name == "Array_size":
        impl_params = ty_params
    if not impl_params or len(ty_params) != len(impl_params):
        return None
    array_body = array_logical_body(name, impl_params, ty_args, cur_ty, current)
    if array_body is not None:
        for src, dst in zip(impl_params, ty_params):
            array_body = substitution_in_liquid(array_body, LiquidVar(dst), src)
        return (tuple(ty_params), array_body)
    liq = liquefy(current)
    if liq is None:
        return None
    if has_horn(liq):
        return None
    for src, dst in zip(impl_params, ty_params):
        if src != dst:
            liq = substitution_in_liquid(liq, LiquidVar(dst), src)
    if any(v in {Name("native", 0), Name("native_import", 0)} for v in liquid_free_vars(liq)):
        return None
    allowed = set(ty_params) | {name}
    # ``liquefy_if`` lowers a pure conditional to the SMT builtin ``ite``.
    # It is not an external free function and must not disable reflection.
    op_names = {op.name for op in ops} | {"ite"} | ARRAY_CONSTRUCTORS
    from aeon.core.reflection import datatype_operation
    from aeon.verification.constructor_registry import get_constructor_groups, is_registered_measure
    from aeon.verification.sub import is_first_order_function

    constructors = {ctor for group in get_constructor_groups().values() for ctor in group}

    # Structured `_` reflection exposes r == f(formals). Do not mistake a
    # manually stated recurrence mentioning f(smaller_arguments) for this
    # opt-in: unfolding every such helper adds substantial, unnecessary work
    # to proofs that already use their checked contracts.
    def reflected_identity(predicate: LiquidTerm) -> bool:
        if not isinstance(predicate, LiquidApp) or not isinstance(cur_ty, RefinedType):
            return False
        if predicate.fun.name == "&&":
            return any(reflected_identity(arg) for arg in predicate.args)
        if predicate.fun.name != "==" or len(predicate.args) != 2:
            return False
        for result, call in (predicate.args, list(reversed(predicate.args))):
            if (
                result == LiquidVar(cur_ty.name)
                and isinstance(call, LiquidApp)
                and call.fun == name
                and len(call.args) == len(ty_params)
                and all(arg == LiquidVar(param) for arg, param in zip(call.args, ty_params))
            ):
                return True
        return False

    extended_reflection = isinstance(cur_ty, RefinedType) and reflected_identity(cur_ty.refinement)
    for v in liquid_free_vars(liq):
        if v in allowed or v.name in op_names:
            continue
        if not extended_reflection:
            return None
        if datatype_operation(v) or v.name in constructors or is_registered_measure(v.name):
            continue
        external_type = context.type_of(v) if context is not None else None
        while isinstance(external_type, (TypePolymorphism, RefinementPolymorphism)):
            external_type = external_type.body
        if not isinstance(external_type, AbstractionType) or not is_first_order_function(external_type):
            return None
    is_recursive_body = any(v == name for v in liquid_free_vars(liq))
    if is_recursive_body and not has_termination_metric:
        # Recursive reflection is only enabled when we have explicit termination evidence.
        return None
    if any(v in refinement_params for v in liquid_free_vars(liq)):
        # Current reflection pipeline only supports refinement-polymorphic functions
        # whose runtime body is independent of the refinement predicate symbol.
        return None
    return (tuple(ty_params), liq)


_exact_application_identities: ContextVar[bool] = ContextVar("exact_application_identities", default=False)
_reflection_call_identities: ContextVar[bool] = ContextVar("reflection_call_identities", default=False)


@contextmanager
def _checking_reflected_result(name: Name, ty: Type):
    while isinstance(ty, (TypePolymorphism, RefinementPolymorphism, AbstractionType)):
        ty = ty.type if isinstance(ty, AbstractionType) else ty.body
    reflected = isinstance(ty, RefinedType) and name in liquid_free_vars(ty.refinement)
    token = _reflection_call_identities.set(reflected)
    try:
        yield
    finally:
        _reflection_call_identities.reset(token)


@contextmanager
def exact_application_identities():
    """Retain call equations when VCs define a synthesis problem.

    Ordinary checking can conservatively discard large singleton equalities.
    Synthesis cannot: making a contract harder can turn a feasible problem into
    a false UNSAT claim. Callers must contain this exact work with a deadline.
    """
    token = _exact_application_identities.set(True)
    try:
        yield
    finally:
        _exact_application_identities.reset(token)


def _selfification_liquid(ctx: TypingContext, t: Term, *, skip_primitives: bool = False) -> LiquidTerm | None:
    """Liquid encoding of an application term for selfification (issue #378).

    Returns the ``LiquidTerm`` for ``t`` when the whole term is expressible in
    the liquid fragment and every applied symbol will exist on the SMT side:
    a primitive operator, or a context-bound function that
    ``implication_constraint`` / ``entailment_context`` declares (first-order,
    and for polymorphic functions, with a concrete base result). Otherwise
    ``None`` — the caller simply skips selfification.

    Note: encoding an application as an SMT function term identifies
    syntactically equal calls (congruence). This is the purity assumption the
    liquid fragment already makes everywhere applications appear in
    refinements and termination metrics; selfification adds no new trust.
    """
    # A primitive with a refined result already has an exact contract. Skip
    # identity construction before visiting its arguments: generated Boolean
    # formulas can contain millions of nodes, making repeated traversal quadratic.
    head = t
    while isinstance(head, (Application, TypeApplication, RefinementApplication)):
        head = head.fun if isinstance(head, Application) else head.body
    if skip_primitives and isinstance(head, Var) and head.name.name in {op.name for op in ops}:
        return None

    # Identity is optional evidence. Bound its size before liquefaction so a
    # large constructor tree does not get copied into every ancestor's type.
    pending = [t]
    visited = 0
    while pending:
        node = pending.pop()
        visited += 1
        if visited > 64 and not _exact_application_identities.get():
            return None
        if isinstance(node, Application):
            pending.extend((node.fun, node.arg))
        elif isinstance(node, (TypeApplication, RefinementApplication)):
            pending.append(node.body)
        elif isinstance(node, Annotation):
            pending.append(node.expr)
    liq = liquefy(t)
    if liq is None:
        return None
    # A lexical variable may shadow a builtin's spelling. Only the primitive
    # binding is opaque; dropping a local loses its singleton equality and can
    # make otherwise satisfiable synthesis obligations inconsistent.
    if any(v in {Name("native", 0), Name("native_import", 0), Name("uninterpreted", 0)} for v in liquid_free_vars(liq)):
        return None

    op_names = {op.name for op in ops} | {"ite"}

    def heads_declarable(lt: LiquidTerm) -> bool:
        match lt:
            case LiquidHornApplication():
                return False
            case LiquidApp(fun, args):
                if fun.name not in op_names:
                    # First-order monomorphic functions and registered datatype
                    # constructors have SMT declarations. Other polymorphic
                    # functions can have bare type-variable results and are
                    # not guaranteed to be declared.
                    fun_ty = ctx.type_of(fun)
                    if isinstance(fun_ty, (TypePolymorphism, RefinementPolymorphism)):
                        from aeon.verification.constructor_registry import get_constructor_groups
                        from aeon.verification.sub import _has_concrete_base_result

                        if (
                            not (_reflection_call_identities.get() and _has_concrete_base_result(fun_ty))
                            and fun.name not in ARRAY_OPERATIONS
                            and not any(fun.name in group for group in get_constructor_groups().values())
                        ):
                            return False
                    while isinstance(fun_ty, (TypePolymorphism, RefinementPolymorphism)):
                        fun_ty = fun_ty.body
                    if not (isinstance(fun_ty, AbstractionType) and is_first_order_function(fun_ty)):
                        return False
                return all(heads_declarable(a) for a in args)
            case LiquidVar(name):
                # A leaf variable is only safe to embed if it will be declared
                # on the SMT side. Both ``implication_constraint`` (let-chain
                # binders) and ``entailment_context`` (context binders) declare
                # value binders of base/refined type. Registered nullary
                # constructors are also safe: translation instantiates them at
                # the expected datatype sort.
                var_ty = ctx.type_of(name)
                if isinstance(var_ty, (TypePolymorphism, RefinementPolymorphism)):
                    from aeon.verification.constructor_registry import get_constructor_groups

                    return any(name.name in group for group in get_constructor_groups().values())
                return True
            case _:
                return True

    if not heads_declarable(liq):
        return None
    return liq


def _selfify_application_type(ctx: TypingContext, t: Term, ty: Type) -> Type:
    """Strengthen an application's synthesised type with ``v == ⟦t⟧``.

    Preserve existing refinements as well as the application's identity: a
    return contract need not uniquely characterize its result. This connects
    equational proof steps about a call to facts about its returned value.
    Primitive operators already specify their exact result and need no extra
    equality.
    """

    def selfifiable_base(base: Type) -> bool:
        # Parametric datatypes retain their concrete arguments in SMT sorts.
        # Unit carries no useful equality information.
        return isinstance(base, TypeConstructor) and base.name.name != "Unit"

    match ty:
        case TypeConstructor(_, _) if selfifiable_base(ty):
            liq = _selfification_liquid(ctx, t)
            if liq is None:
                return ty
            v = Name("_self", fresh_counter.fresh())
            return RefinedType(v, ty, LiquidApp(Name("==", 0), [LiquidVar(v), liq]))
        case RefinedType(name, base, refinement) if selfifiable_base(base):
            liq = _selfification_liquid(ctx, t, skip_primitives=True)
            if liq is None or (isinstance(liq, LiquidApp) and liq.fun.name in {op.name for op in ops}):
                return ty
            return RefinedType(name, base, _and(refinement, LiquidApp(Name("==", 0), [LiquidVar(name), liq])))
        case _:
            return ty


def is_compatible(a: Kinding, b: Kinding):
    """Returns whether kind a is a subkind of kind b"""
    return kind_compatible(a, b)


def argument_is_typevar(ty: Type):
    return (
        isinstance(ty, TypeVar)
        or isinstance(
            ty,
            RefinedType,
        )
        and isinstance(ty.type, TypeVar)
    )


def prim_litbool(t: bool) -> RefinedType:
    vname = Name("v", fresh_counter.fresh())
    if t:
        return RefinedType(vname, t_bool, LiquidVar(vname))
    else:
        return RefinedType(vname, t_bool, LiquidApp(Name("!", 0), [LiquidVar(vname)]))


def prim_litunit() -> RefinedType:
    """Type of the Unit literal ``()``.

    Unit has a single inhabitant, so the refinement pins ``v`` to the
    sole ``LiquidLiteralUnit`` value. The SMT layer maps ``Unit`` to a
    dedicated sort (see ``aeon.verification.smt.get_sort``) rather than
    re-using ``Bool``.
    """
    vname = Name("v", fresh_counter.fresh())
    return RefinedType(
        vname,
        t_unit,
        LiquidApp(Name("==", 0), [LiquidVar(vname), LiquidLiteralUnit()]),
    )


def prim_litint(t: int) -> RefinedType:
    vname = Name("v", fresh_counter.fresh())
    return RefinedType(
        vname,
        t_int,
        LiquidApp(Name("==", 0), [LiquidVar(vname), LiquidLiteralInt(t)]),
    )


def prim_litfloat(t: float) -> RefinedType:
    vname = Name("v", fresh_counter.fresh())
    return RefinedType(
        vname,
        t_float,
        LiquidApp(Name("==", 0), [LiquidVar(vname), LiquidLiteralFloat(t)]),
    )


def prim_litstring(t: str) -> RefinedType:
    vname = Name("v", fresh_counter.fresh())
    return RefinedType(
        vname,
        t_string,
        LiquidApp(Name("==", 0), [LiquidVar(vname), LiquidLiteralString(t)]),
    )


def nonzero_refined(ty: TypeConstructor | TypeVar) -> RefinedType:
    """Wraps ``ty`` in the refinement ``{v : ty | v != 0}``.

    Used for the divisor parameter of ``/`` and ``%`` so that division by a
    statically-zero value is rejected at typechecking. The literal ``0`` is an
    ``Int``; when ``ty`` is ``Float`` (or a base type variable instantiated to
    it) Z3 coerces the numeral into its sort, so the same refinement discharges
    for both ``Int`` and ``Float`` divisors (see the Int/Float coercion in
    ``aeon.typechecking.liquid._unify``)."""
    vname = Name("v", fresh_counter.fresh())
    return RefinedType(
        vname,
        ty,
        LiquidApp(Name("!=", 0), [LiquidVar(vname), LiquidLiteralInt(0)]),
    )


def make_binary_app_type(
    t: Name,
    ity: TypeConstructor | TypeVar,
    oty: TypeConstructor | TypeVar,
    nonzero_divisor: bool = False,
) -> Type:
    """Creates the type of a binary operator.

    When ``nonzero_divisor`` is set, the second parameter (the divisor) carries
    a ``v != 0`` refinement so division/modulo by a statically-zero value is
    rejected."""
    xname = Name("x", fresh_counter.fresh())
    yname = Name("y", fresh_counter.fresh())
    zname = Name("z", fresh_counter.fresh())
    yty: Type = nonzero_refined(ity) if nonzero_divisor else ity
    output = RefinedType(
        zname,
        oty,
        LiquidApp(
            Name("==", 0),
            [
                LiquidVar(zname),
                LiquidApp(
                    t,
                    [LiquidVar(xname), LiquidVar(yname)],
                ),
            ],
        ),
    )
    appt2 = AbstractionType(yname, yty, output)
    appt1 = AbstractionType(xname, ity, appt2)
    return appt1


def prim_op(t: Name) -> Type:
    match t.name:
        case "%":
            return make_binary_app_type(t, t_int, t_int, nonzero_divisor=True)
        case "+" | "-" | "*" | "/":
            name_a = Name("a", fresh_counter.fresh())
            return TypePolymorphism(
                name_a,
                Kind.BASE,
                make_binary_app_type(t, TypeVar(name_a), TypeVar(name_a), nonzero_divisor=t.name == "/"),
            )
        case "==" | "!=" | ">" | ">=" | "<" | "<=":
            name_a = Name("a", fresh_counter.fresh())
            return TypePolymorphism(name_a, Kind.BASE, make_binary_app_type(t, TypeVar(name_a), t_bool))
        case "&&" | "||":
            return make_binary_app_type(t, t_bool, t_bool)
        case "!":
            name = Name("fresh", fresh_counter.fresh())
            return AbstractionType(name, t_bool, t_bool)
        case "-->":
            return make_binary_app_type(t, t_bool, t_bool)
        case "Set_sng" | "Set_cup" | "Set_cap" | "Set_dif" | "Set_mem" | "Set_sub":
            element_name = Name("_set_a", fresh_counter.fresh())
            element = TypeVar(element_name)
            set_type = TypeConstructor(Name("Set", 0), [element])
            match t.name:
                case "Set_sng":
                    body: Type = AbstractionType(Name("x", fresh_counter.fresh()), element, set_type)
                case "Set_mem":
                    body = AbstractionType(
                        Name("x", fresh_counter.fresh()),
                        element,
                        AbstractionType(Name("s", fresh_counter.fresh()), set_type, t_bool),
                    )
                case "Set_sub":
                    body = make_binary_app_type(t, set_type, t_bool)
                case _:
                    body = make_binary_app_type(t, set_type, set_type)
            return TypePolymorphism(element_name, Kind.BASE, body)
        case _:
            assert False, f"Unknown selfication of {t}"


def rename_liquid_term(refinement: LiquidTerm, old_name: Name, new_name: Name):
    if isinstance(refinement, LiquidVar):
        if refinement.name == old_name:
            return LiquidVar(new_name)
        else:
            return refinement
    elif isinstance(refinement, LiquidLiteralBool):
        return refinement
    elif isinstance(refinement, LiquidLiteralInt):
        return refinement
    elif isinstance(refinement, LiquidLiteralFloat):
        return refinement
    elif isinstance(refinement, LiquidApp):
        return LiquidApp(
            refinement.fun,
            [rename_liquid_term(x, old_name, new_name) for x in refinement.args],
        )
    elif isinstance(refinement, LiquidHornApplication):
        if refinement.name == old_name:
            return LiquidHornApplication(
                new_name,
                [(rename_liquid_term(x, old_name, new_name), t) for (x, t) in refinement.argtypes],
            )
        else:
            return LiquidHornApplication(
                refinement.name,
                [(rename_liquid_term(x, old_name, new_name), t) for (x, t) in refinement.argtypes],
            )
    else:
        assert False


def renamed_refined_type(ty: RefinedType) -> RefinedType:
    old_name = ty.name
    new_name = Name("_inner_" + old_name.name, fresh_counter.fresh())

    refinement = rename_liquid_term(ty.refinement, old_name, new_name)
    return RefinedType(new_name, ty.type, refinement)


_argument_inference: ContextVar[tuple[TypingContext, Term, list[tuple[Constraint, Type]]] | None] = ContextVar(
    "argument_inference", default=None
)


def synth(ctx: TypingContext, t: Term) -> tuple[Constraint, Type]:
    capture = _argument_inference.get()
    matches = capture is not None and capture[0] is ctx and capture[1] is t
    if matches and capture is not None and capture[2]:
        return capture[2][0]
    result = _synth(ctx, t)
    if matches and capture is not None:
        capture[2].append(result)
    return result


def _synth_array_literal(ctx: TypingContext, literal: Literal, ty: TypeConstructor) -> tuple[Constraint, Type]:
    """Type native array values returned by solvers, including their length.

    A declared element type is checked against every actual value; it is never
    trusted as a cast. Only the Array library's size measure is known here.
    Arbitrary content predicates remain obligations of the ordinary checker.
    """
    values = literal.value
    if not isinstance(values, list) or len(ty.args) != 1 or not wellformed(ctx, ty):
        raise CoreSubtypingError(ctx, literal, top, ty)
    element = ty.args[0]
    base = element.type if isinstance(element, RefinedType) else element
    scalar_types = {bool: t_bool, int: t_int, float: t_float, str: t_string}
    constraint: Constraint = ctrue
    for value in values:
        actual = scalar_types.get(type(value))
        if isinstance(value, list) and isinstance(base, TypeConstructor) and base.name.name == "Array":
            actual = base
        if actual is None:
            raise CoreSubtypingError(ctx, literal, top, element)
        constraint = conjoin(constraint, check(ctx, Literal(value, actual, literal.loc), element))
    binder = Name("array_literal", fresh_counter.fresh())
    for declaration in reversed(ctx.entries):
        if not isinstance(declaration, UninterpretedBinder) or declaration.name.name != "Array_size":
            continue
        signature = declaration.type
        while isinstance(signature, TypePolymorphism):
            signature = signature.body
        if (
            isinstance(signature, AbstractionType)
            and isinstance(signature.var_type, TypeConstructor)
            and signature.var_type.name == ty.name
            and signature.type == t_int
        ):
            length = LiquidApp(declaration.name, [LiquidVar(binder)])
            predicate = LiquidApp(Name("==", 0), [length, LiquidLiteralInt(len(values))])
            return constraint, RefinedType(binder, ty, predicate)
    return constraint, ty


def _synth_condition(ctx: TypingContext, condition: Term) -> tuple[Constraint, Type]:
    # An open guard has a known Boolean type. Do not infer the hole's generic
    # placeholder schema and treat it as an implicit polymorphic cast.
    if isinstance(condition, Hole):
        return ctrue, t_bool
    return synth(ctx, condition)


def _synth(ctx: TypingContext, t: Term) -> tuple[Constraint, Type]:
    match t:
        case Literal(_, TypeConstructor(Name("Unit", _))):
            return (ctrue, prim_litunit())
        case Literal(vb, TypeConstructor(Name("Bool", _))):
            assert isinstance(vb, bool)
            return (ctrue, prim_litbool(vb))
        case Literal(vi, TypeConstructor(Name("Int", _))):
            assert isinstance(vi, int)
            return (ctrue, prim_litint(vi))
        case Literal(vf, TypeConstructor(Name("Float", _))):
            assert isinstance(vf, float)
            return (ctrue, prim_litfloat(vf))
        case Literal(vs, TypeConstructor(Name("String", _))):
            assert isinstance(vs, str)
            return (ctrue, prim_litstring(vs))
        case Literal(_, TypeConstructor(Name("Array", _)) as array_type):
            return _synth_array_literal(ctx, t, array_type)
        case Var(name):
            if name in ops:
                return (ctrue, prim_op(name))
            ty = ctx.type_of(name)
            if not ty:
                raise CoreVariableNotInContext(ctx, t)
            if isinstance(ty, TypeConstructor) or isinstance(ty, RefinedType) or isinstance(ty, TypeVar):
                ty = ensure_refined(ty)
                assert isinstance(ty, RefinedType)
                if ty.name == t.name:
                    ty = renamed_refined_type(ty)
                ty = RefinedType(
                    ty.name,
                    ty.type,
                    LiquidApp(
                        Name("&&", 0),
                        [
                            ty.refinement,
                            LiquidApp(
                                Name("==", 0),
                                [
                                    LiquidVar(ty.name),
                                    LiquidVar(t.name),
                                ],
                            ),
                        ],
                    ),
                )
            return (ctrue, ty)
        case Application(fun, arg):
            (c, ty) = synth(ctx, fun)
            # Lift any binders from the function's type to the outer scope so
            # the body underneath can be matched as an AbstractionType.
            fun_binders: tuple[tuple[Name, Type], ...] = ()
            if isinstance(ty, ExistentialType):
                fun_binders = ty.binders
                ty = ty.body
            # Binders just lifted from the function's type are in scope for
            # the argument check and any inner synth: atype may reference
            # them (e.g. dependent parameter types like {t:Float | t >= y}).
            ctx_inner = ctx
            for bn, bt in fun_binders:
                ctx_inner = ctx_inner.with_var(bn, bt)
            match ty:
                case AbstractionType(aname, atype, rtype):
                    outer_binders: tuple[tuple[Name, Type], ...] = fun_binders
                    # Checking normally infers this argument already. Capture
                    # that exact inference for existential introduction instead
                    # of recursively inferring the whole subtree a second time
                    # (exponential on nested constructor applications). The
                    # capture is local to this argument and identical context;
                    # expected-type-directed checks still run unchanged.
                    inferred: list[tuple[Constraint, Type]] = []
                    token = _argument_inference.set((ctx_inner, arg, inferred))
                    try:
                        cp = check(ctx_inner, arg, atype)
                    finally:
                        _argument_inference.reset(token)
                    # Abstractions can't be synthesised on their own (no
                    # annotation), and Var/Literal liquefy directly. In all
                    # three cases the existing direct substitution path is
                    # what we want — the type system either preserves the
                    # equation (Var, Literal, liquefiable App) or silently
                    # passes the body through (Abstraction).
                    if isinstance(arg, (Var, Literal, Abstraction)):
                        t_subs = substitution_in_type(rtype, arg, aname)
                    else:
                        # Form B existential introduction: synth the argument
                        # to get its most precise type, prepend a fresh
                        # binder carrying its refinement, and substitute the
                        # binder name into the result type. Any binders
                        # already on the argument's type lift to the outer
                        # scope (binders are always flat).
                        #
                        # A bare Hole has no synthesisable type (synth defaults
                        # it to a polymorphic type variable), which is not an SMT
                        # base type and would leave the `_y` binder undeclared in
                        # the solver. Holes and polymorphic abstractions were
                        # just checked against `atype`; reuse that type because
                        # these terms require an expected type to be checked.
                        if isinstance(arg, (Hole, TypeAbstraction, RefinementAbstraction)):
                            ty_arg = atype
                        elif inferred:
                            _, ty_arg = inferred[0]
                        else:
                            (_, ty_arg) = synth(ctx_inner, arg)
                        if isinstance(ty_arg, ExistentialType):
                            outer_binders = outer_binders + ty_arg.binders
                            ty_arg = ty_arg.body
                        y = Name("_y", fresh_counter.fresh())
                        binder_ty = ensure_refined(ty_arg)
                        if isinstance(binder_ty, RefinedType):
                            renamed = substitution_in_liquid(binder_ty.refinement, LiquidVar(y), binder_ty.name)
                            assert isinstance(binder_ty.type, (TypeConstructor, TypeVar))
                            binder_ty = RefinedType(y, binder_ty.type, renamed)
                        outer_binders = outer_binders + ((y, binder_ty),)
                        t_subs = substitution_in_type(rtype, Var(y), aname)
                    # Only the current argument was checked under the lifted
                    # binders. The function's earlier obligations must remain
                    # outside their assumptions: an invalid earlier argument
                    # can give its result an inconsistent refinement, which
                    # must not make its own precondition vacuously true.
                    c0: Constraint = cp
                    for bn, bt in reversed(fun_binders):
                        c0 = implication_constraint(bn, bt, c0, t.loc)
                    c0 = conjoin(c, c0)
                    # Selfify uninformative result types so the value stays
                    # connected to the call that produced it (issue #378).
                    t_subs = _selfify_application_type(ctx_inner, t, t_subs)
                    return (c0, with_binders(outer_binders, t_subs))
                case _:
                    raise CoreInvalidApplicationError(t, ty)
        case Let(var_name, var_value, body):
            (c1, t1) = synth(ctx, var_value)
            # Form B elimination: if the value's type carries existential binders,
            # open them into the surrounding scope (each binder name becomes a
            # context entry under its refinement) and let the body see the
            # bare body type.
            opened_binders: tuple[tuple[Name, Type], ...] = ()
            if isinstance(t1, ExistentialType):
                opened_binders = t1.binders
                t1 = t1.body
            nctx: TypingContext = ctx
            for bn, bt in opened_binders:
                nctx = nctx.with_var(bn, bt)
            nctx = nctx.with_var(var_name, t1)
            (c2, t2) = synth(nctx, body)
            term_vars = type_free_term_vars(t1)
            assert t.var_name not in term_vars
            reflected_impl = _reflected_impl_for(var_name, t1, var_value, context=ctx)
            inner = implication_constraint(var_name, t1, c2, body.loc, reflected_impl=reflected_impl)
            for bn, bt in reversed(opened_binders):
                inner = implication_constraint(bn, bt, inner, body.loc)
            # Form B introduction: if the body's type still mentions a name
            # bound here (`var_name` or any of the opened binders), wrap it
            # in an existential so the scope leak is preserved as a binder
            # rather than as a free variable when the type flows outward.
            t2_free = type_free_term_vars(t2)
            leaking: list[tuple[Name, Type]] = []
            for bn, bt in opened_binders:
                if bn in t2_free:
                    leaking.append((bn, bt))
            if var_name in t2_free:
                leaking.append((var_name, t1))
            if leaking:
                t2 = with_binders(tuple(leaking), t2)
            r = (conjoin(c1, inner), t2)
            return r
        case Rec(var_name, var_type, var_value, body):
            has_metric = bool(t.decreasing_by)
            # For a ``mutual`` group the inductive hypothesis (assuming the
            # declared, refined types of self *and* siblings while checking the
            # value) is only sound when the *whole* group is well-founded — every
            # member must carry a termination metric, since one member's
            # termination depends on its callees terminating too.
            group_has_metric = has_metric and all(bool(c.decreasing_by) for c in t.companions)
            # The recursive occurrence may assume the declared (refined) return
            # type as an inductive hypothesis only when a well-founded
            # termination metric justifies the induction. Without one, weaken
            # the hypothesis to the bare codomain so a non-terminating
            # definition cannot "prove" an absurd refinement (see
            # recursion_soundness_test.py). Non-recursive bindings are
            # unaffected: their body never references var_name, so the weaker
            # context binding is never consulted.
            rec_var_type = var_type if group_has_metric else _erase_return_refinement(var_type)
            rec_ctx: TypingContext = ctx.with_var(var_name, rec_var_type)
            # Bring mutually-recursive siblings into scope for the value, under
            # the same soundness gating.
            for comp in t.companions:
                comp_type = comp.type if group_has_metric else _erase_return_refinement(comp.type)
                rec_ctx = rec_ctx.with_var(comp.name, comp_type)
            with _checking_reflected_result(var_name, var_type):
                c1 = check(rec_ctx, var_value, var_type)
            nrctx: TypingContext = ctx.with_var(var_name, var_type)
            # Termination obligations (including cross-function calls within the
            # group) are synthesised under a context that knows the siblings.
            term_ctx: TypingContext = nrctx
            for comp in t.companions:
                term_ctx = term_ctx.with_var(comp.name, comp.type)
            (c2, t2) = synth(nrctx, body)
            reflected_impl = _reflected_impl_for(
                var_name,
                var_type,
                var_value,
                has_termination_metric=group_has_metric,
                context=ctx,
            )
            keep_refs = _is_trusted_native_value(var_value)
            c1 = implication_constraint(
                var_name, var_type, c1, var_value.loc, reflected_impl=reflected_impl, keep_refinements=keep_refs
            )
            c2 = implication_constraint(
                var_name, var_type, c2, body.loc, reflected_impl=reflected_impl, keep_refinements=True
            )
            term_c = termination_metric_constraints(t, term_ctx)
            # Do not assume this definition while proving its termination:
            # e.g. f n = 1 + f n is inconsistent and would prove any metric.
            # Reflection is available for body/continuation obligations only,
            # whose acceptance also requires this independent termination VC.
            term_c = implication_constraint(var_name, var_type, term_c, var_value.loc, keep_refinements=keep_refs)
            # Declare mutually-recursive siblings so calls to them inside this
            # member's value (e.g. selfified applications ``v == odd (n - 1)``)
            # translate. When the whole group is well-founded and a sibling's
            # body reflects (it doesn't itself call another sibling), reflect its
            # definition so relational refinements like ``{r | g r = x}`` can use
            # it; otherwise declare it uninterpreted.
            for comp in t.companions:
                comp_reflected = (
                    _reflected_impl_for(
                        comp.name, comp.type, comp.value, has_termination_metric=group_has_metric, context=rec_ctx
                    )
                    if (group_has_metric and comp.value is not None)
                    else None
                )
                comp_keep = comp.value is not None and _is_trusted_native_value(comp.value)
                c1 = implication_constraint(
                    comp.name, comp.type, c1, var_value.loc, reflected_impl=comp_reflected, keep_refinements=comp_keep
                )
            # Form B introduction: if the body's type still mentions `var_name`,
            # wrap it in an existential so the scope leak is preserved as a
            # binder when the type flows outward.
            if var_name in type_free_term_vars(t2):
                t2 = with_binders(((var_name, var_type),), t2)
            return conjoin(conjoin(c1, c2), term_c), t2
        case Annotation(expr, ty):
            nty = fresh(ctx, ty)
            c = check(ctx, expr, nty)
            return c, nty
        case TypeApplication(body, ty):
            if not is_bare(ty) and not wellformed(ctx, ty):
                # Synthesis may provide a solved liquid instantiation. Concrete
                # refinements are sound type arguments when well scoped and
                # well sorted; retain the kind check below as for bare types.
                raise CoreTypeApplicationRequiresBareTypesError(t, ty)
            (c, tabs) = synth(ctx, body)
            nty = fresh(ctx, ty)
            try:
                k = ctx.kind_of(nty)
            except ValueError as error:
                raise CoreWellformnessError(nty) from error
            if isinstance(nty, RefinedType) and isinstance(nty.refinement, LiquidHornApplication):
                nty = nty.type
                k = ctx.kind_of(nty)
            if isinstance(tabs, TypePolymorphism):
                s = type_substitution(tabs.body, tabs.name, nty)
                if k is None or not is_compatible(k, tabs.kind):
                    raise CoreWrongKindInTypeApplicationError(term=t, type=nty, expected_kind=tabs.kind, actual_kind=k)
                return (c, _selfify_application_type(ctx, t, s))
            else:
                if not isinstance(tabs, AbstractionType):
                    raise CoreInvalidApplicationError(t, tabs)
                return (c, tabs)

        case RefinementApplication(body, refinement):
            (c, rp) = synth(ctx, body)
            # Datatype refinement parameters may be discharged while a
            # polymorphic type application is elaborated.  The frontend can
            # still leave the corresponding implicit application node in the
            # core term; applying that already-instantiated type again is a
            # no-op.  Explicit applications must continue to fail here so a
            # refinement cannot be silently dropped.
            if isinstance(refinement, ImplicitRefinementHole) and not isinstance(rp, RefinementPolymorphism):
                return (c, _selfify_application_type(ctx, t, rp))
            if not isinstance(rp, RefinementPolymorphism):
                raise CoreInvalidApplicationError(t, rp)
            if isinstance(refinement, ImplicitRefinementHole):
                horn_name = Name("kappa", fresh_counter.fresh())
                nty = instantiate_refinement_with_horn_in_type(rp.body, rp.name, rp.sort, horn_name)
                return (c, _selfify_application_type(ctx, t, nty))
            from aeon.core.predicates import predicate_from_term

            assert isinstance(refinement, (Abstraction, Var))
            # ``rp.sort`` is the full (possibly n-ary) predicate type.
            pred_type = rp.sort
            # Predicate arguments are erased. They may refer to logical
            # parameters, whereas executable expressions must not call them.
            predicate_ctx = replace(
                ctx,
                entries=[VariableBinder(e.name, e.type) if isinstance(e, RefinementBinder) else e for e in ctx.entries],
            )
            c_ref = check(predicate_ctx, refinement, pred_type)
            nty = instantiate_refinement_in_type(rp.body, rp.name, predicate_from_term(refinement))
            return (conjoin(c, c_ref), _selfify_application_type(ctx, t, nty))

        case RefinementAbstraction(pname, psort, inner):
            # Synth-mode Λρ: mirror Chk-RAbs (lines 505-512) but without an expected type.
            # Introduce fκ : psort -> bool, synth the body, wrap the resulting type with
            # RefinementPolymorphism and gate the constraint behind the UF declaration.
            # ``psort`` is the full (possibly n-ary) predicate type.
            fk_type = as_predicate_type(psort)
            ctx_ext = ctx.with_refinement(pname, fk_type)
            (c_body, body_ty) = synth(ctx_ext, inner)
            return (
                UninterpretedFunctionDeclaration(pname, fk_type, c_body, is_refinement=True),
                RefinementPolymorphism(pname, psort, body_ty),
            )

        case If(cond, then, otherwise):
            # Synth-mode If: mirror check-mode (lines 472-493), but the branches don't
            # share an expected type — synth each under its guard and join refinements.
            liq_cond = liquefy(cond)
            # Synth the cond so its return refinement is propagated into
            # the branches' hypotheses (see check-mode for details).
            (c_synth_cond, t_cond) = _synth_condition(ctx, cond)
            ex_binders: tuple[tuple[Name, Type], ...] = ()
            if isinstance(t_cond, ExistentialType):
                ex_binders = t_cond.binders
                t_cond = t_cond.body
            c_sub_cond = sub(ctx, t_cond, t_bool, cond.loc)
            if liq_cond is None:
                # Higher-order guards need not liquefy. A fresh Boolean witness
                # retains branch path sensitivity without inventing facts about
                # the opaque computation, and remains scoped in the result.
                witness = Name("opaque_cond", fresh_counter.fresh())
                liq_cond = LiquidVar(witness)
                ex_binders += ((witness, t_bool),)
            branch_ctx = ctx
            for bn, bt in ex_binders:
                branch_ctx = branch_ctx.with_var(bn, bt)
            cond_ref: "LiquidTerm | None" = None
            t_cond_r = ensure_refined(t_cond)
            if isinstance(t_cond_r, RefinedType) and not (
                isinstance(t_cond_r.refinement, LiquidLiteralBool) and t_cond_r.refinement.value is True
            ):
                cond_ref = substitution_in_liquid(t_cond_r.refinement, liq_cond, t_cond_r.name)

            y = Name("_cond", fresh_counter.fresh())
            (c1_inner, t1) = synth(branch_ctx, then)
            c1 = implication_constraint(
                y,
                RefinedType(Name("branch_pos", fresh_counter.fresh()), t_int, _and(liq_cond, cond_ref)),
                c1_inner,
                then.loc,
            )
            (c2_inner, t2) = synth(branch_ctx, otherwise)
            c2 = implication_constraint(
                y,
                RefinedType(
                    Name("branch_neg", fresh_counter.fresh()),
                    t_int,
                    _and(LiquidApp(Name("!", 0), [liq_cond]), cond_ref),
                ),
                c2_inner,
                otherwise.loc,
            )

            branch_binders: list[tuple[Name, Type]] = []

            def open_branch(result: Type, guard: LiquidTerm) -> Type:
                if not isinstance(result, ExistentialType):
                    return result
                for name, binder_type in result.binders:
                    refined = ensure_refined(binder_type)
                    if not isinstance(refined, RefinedType):
                        raise CoreSubtypingError(ctx, t, t1, t2)
                    # A branch-local witness's facts hold only when that branch
                    # executes. Carrying unguarded facts from both alternatives
                    # would let inconsistent branches prove arbitrary results.
                    guarded = RefinedType(
                        refined.name,
                        refined.type,
                        LiquidApp(Name("-->", 0), [guard, refined.refinement]),
                        loc=refined.loc,
                    )
                    branch_binders.append((name, guarded))
                return result.body

            t1_r = ensure_refined(open_branch(t1, liq_cond))
            t2_r = ensure_refined(open_branch(t2, LiquidApp(Name("!", 0), [liq_cond])))
            if isinstance(t1_r, RefinedType) and isinstance(t2_r, RefinedType) and t1_r.type == t2_r.type:
                v = Name("v_if", fresh_counter.fresh())
                r1 = substitution_in_liquid(t1_r.refinement, LiquidVar(v), t1_r.name)
                r2 = substitution_in_liquid(t2_r.refinement, LiquidVar(v), t2_r.name)
                joined: Type = RefinedType(
                    v,
                    t1_r.type,
                    LiquidApp(
                        Name("&&", 0),
                        [
                            LiquidApp(Name("-->", 0), [liq_cond, r1]),
                            LiquidApp(Name("-->", 0), [LiquidApp(Name("!", 0), [liq_cond]), r2]),
                        ],
                    ),
                )
            elif t1 == t2:
                # Same non-refinable type (e.g., function type) on both branches.
                joined = t1
            else:
                raise CoreSubtypingError(ctx, t, t1, t2)
            # Prove the guard's own calls before assuming facts about their
            # results. Only the Boolean subtype check and branches may use
            # the guard's existential witnesses.
            if_constraint: Constraint = conjoin(c_sub_cond, conjoin(c1, c2))
            for bn, bt in reversed(ex_binders):
                if_constraint = implication_constraint(bn, bt, if_constraint, t.loc)
            return (conjoin(c_synth_cond, if_constraint), with_binders(ex_binders + tuple(branch_binders), joined))

        case Hole(hole_name):
            name_a = Name(hole_name.name, fresh_counter.fresh())
            # Conservative default: treat the hole as a *-kind type variable (surface
            # holes are usually value-level; polymorphic holes need richer kinding).
            return ctrue, TypePolymorphism(name_a, Kind.STAR, TypeVar(name_a))
        case _:
            logger.log("SYNTH_TYPE", ("Unhandled:", t))
            logger.log("SYNTH_TYPE", ("Unhandled:", type(t)))
            assert False, f"Unhandled term {t} in synth. Type: {type(t)}"


def _try_check_recursor(ctx: TypingContext, t: Term, ty: Type) -> Constraint | None:
    """Path-sensitive checking of a fully-applied inductive eliminator.

    Surface ``match`` lowers to ``T_rec[..] scrut h_1 … h_n``. Elaboration fixes
    the eliminator's result *motive* to a bare base type, so the ordinary
    synth-then-subtype path checks every branch against an unrefined ``ret`` and
    proves the goal only on the (information-free) result -- dropping the matched
    constructor's refinement. Here we instead bind the motive to the *expected*
    type ``ty`` and check each handler against it. The dependent eliminator
    carries the constructor's refinement in as a proof witness (see
    ``expand_inductive_decls``), so each branch body is verified under that fact
    -- recovering match path-sensitivity.

    Returns the constraint, or ``None`` to fall back to the default rule when
    ``t`` is not a recognisable, fully-applied eliminator on a variable
    scrutinee.
    """
    value_args: list[Term] = []
    cur: Term = t
    while isinstance(cur, Application):
        value_args.append(cur.arg)
        cur = cur.fun
    value_args.reverse()
    if not value_args:
        return None
    spine: list[tuple[str, object]] = []
    head: Term = cur
    while isinstance(head, (TypeApplication, RefinementApplication)):
        spine.append(("T", head.type) if isinstance(head, TypeApplication) else ("R", head.refinement))
        head = head.body
    spine.reverse()
    if not isinstance(head, Var) or not head.name.name.endswith("_rec"):
        return None
    from aeon.verification.constructor_registry import get_constructor_groups

    if head.name.name[: -len("_rec")] not in get_constructor_groups():
        return None
    rec_type = ctx.type_of(head.name)
    if rec_type is None:
        return None
    scrut = value_args[0]
    handlers = value_args[1:]
    scrut_inner = scrut.expr if isinstance(scrut, Annotation) else scrut
    if not isinstance(scrut_inner, Var):
        # Ordinary computed matches use the standard eliminator rule. Only
        # predicate-parameterized datatypes need a shared relation witness.
        parameter_type = rec_type
        while isinstance(parameter_type, TypePolymorphism):
            parameter_type = parameter_type.body
        if not isinstance(parameter_type, RefinementPolymorphism):
            return None
        # Retain a computed scrutinee's predicate arguments under one witness.
        # All branches must use the same inferred relation and existential facts.
        scrut_c, actual = synth(ctx, scrut)
        local = ctx
        witnesses = actual.binders if isinstance(actual, ExistentialType) else ()
        if isinstance(actual, ExistentialType):
            actual = actual.body
        for binder, bound in witnesses:
            local = local.with_var(binder, bound)
        witness = Name("match_scrutinee", fresh_counter.fresh())
        application = Application(cur, Var(witness))
        for handler in handlers:
            application = Application(application, handler)
        checked = _try_check_recursor(local.with_var(witness, actual), application, ty)
        if checked is None:
            return None
        checked = implication_constraint(witness, actual, checked)
        for binder, bound in reversed(witnesses):
            checked = implication_constraint(binder, bound, checked)
        return conjoin(scrut_c, checked)

    # The motive is the type-variable returned after peeling binders and arrows.
    peeled: Type = rec_type
    while isinstance(peeled, (TypePolymorphism, RefinementPolymorphism)):
        peeled = peeled.body
    res: Type = peeled
    while isinstance(res, AbstractionType):
        res = res.type
    if not isinstance(res, TypeVar):
        return None
    ret_var = res.name

    # Re-instantiate the eliminator with the spine's args, but bind the motive to
    # the expected type ``ty`` instead of its elaboration-erased base.
    inst: Type = rec_type
    safe_inst: Type = rec_type
    has_refinements = False
    predicate_index = 0
    type_index = 0
    scrutinee_type = ctx.type_of(scrut_inner.name)
    while isinstance(scrutinee_type, (RefinedType, ExistentialType)):
        scrutinee_type = scrutinee_type.type if isinstance(scrutinee_type, RefinedType) else scrutinee_type.body
    for kind, val in spine:
        if isinstance(inst, TypePolymorphism) and kind == "T":
            assert isinstance(val, Type)
            if inst.name == ret_var:
                repl = ty
            elif isinstance(scrutinee_type, TypeConstructor) and type_index < len(scrutinee_type.args):
                repl = scrutinee_type.args[type_index]
                type_index += 1
            else:
                repl = fresh(ctx, val)
            inst = type_substitution(inst.body, inst.name, repl)
            assert isinstance(safe_inst, TypePolymorphism)
            safe_inst = type_substitution(safe_inst.body, safe_inst.name, repl)
        elif isinstance(inst, RefinementPolymorphism) and kind == "R":
            has_refinements = True
            assert isinstance(safe_inst, RefinementPolymorphism)
            actual = ctx.type_of(scrut_inner.name)
            stored = stored_match_predicate(actual, predicate_index, safe_inst.sort)
            safe_inst = instantiate_refinement_in_type(safe_inst.body, safe_inst.name, stored)
            while isinstance(actual, (RefinedType, ExistentialType)):
                actual = actual.type if isinstance(actual, RefinedType) else actual.body
            retained = isinstance(actual, TypeConstructor) and predicate_index < len(actual.refinements)
            predicate_index += 1
            if isinstance(val, ImplicitRefinementHole) and retained:
                # An invariant predicate argument is fixed by the scrutinee.
                inst = instantiate_refinement_in_type(inst.body, inst.name, stored)
            elif isinstance(val, ImplicitRefinementHole):
                # Infer the same predicate across every case. The obligations
                # below bound it by facts from the scrutinee, preventing a
                # false/unsupported invariant from making the match vacuous.
                horn = Name("match_predicate", fresh_counter.fresh())
                inst = instantiate_refinement_with_horn_in_type(inst.body, inst.name, inst.sort, horn)
            elif isinstance(val, Abstraction):
                inst = instantiate_refinement_in_type(inst.body, inst.name, val)
            else:
                return None
        else:
            return None
    if not isinstance(inst, AbstractionType):
        return None

    # ``inst`` is now ``(this: D) -> (case_1: CT_1) -> … -> ty``.
    rest: Type = substitution_in_type(inst.type, scrut_inner, inst.var_name)
    assert isinstance(safe_inst, AbstractionType)
    safe_rest: Type = substitution_in_type(safe_inst.type, scrut_inner, safe_inst.var_name)
    tyname = head.name.name[: -len("_rec")]
    constraints: list[Constraint] = [check(ctx, scrut, inst.var_type)]
    for h in handlers:
        if not isinstance(rest, AbstractionType):
            return None
        case_name, case_type, rest = rest.var_name, rest.var_type, rest.type
        if not isinstance(safe_rest, AbstractionType):
            return None
        if has_refinements:
            constraints.append(
                match_refinement_obligation(ctx, h, safe_rest.var_type, case_type, tyname, case_name, scrut_inner)
            )
        safe_rest = safe_rest.type
        constraints.append(_check_recursor_branch(ctx, h, case_type, tyname, case_name, scrut_inner))
    out: Constraint = constraints[0]
    for c in constraints[1:]:
        out = conjoin(out, c)
    return out


def _check_recursor_branch(
    ctx: TypingContext,
    handler: Term,
    case_type: Type,
    tyname: str,
    case_name: Name,
    scrut: Var,
) -> Constraint:
    """Check one eliminator branch under the matched constructor's refinement.

    The branch handler ``λf₁ … f_k. body`` is checked against the case type
    ``(f₁) → … → (f_k) → motive`` (already carrying the expected motive); on top
    of the usual field hypotheses we add the constructor's *result* refinement,
    specialised to the scrutinee (``size this = size tl + 1`` becomes
    ``size scrut = size <field-for-tl> + 1``). For datatype constructors,
    also retain ``scrut = Constructor fields`` so equational proofs can use
    the exact datatype representation. These are the match-branch facts that
    a non-dependent ``ret`` motive drops. Falls back to a plain check (motive only, no constructor fact)
    if the constructor's shape cannot be recovered."""
    plain = lambda: check(ctx, handler, case_type)  # noqa: E731
    evidence = match_branch_evidence(ctx, handler, case_type, tyname, case_name, scrut)
    if evidence is None:
        return plain()
    fields, hh, ct, fact = evidence.fields, evidence.body, evidence.body_type, evidence.fact

    # Reject constructor branches made impossible by the refined scrutinee.
    # Prefer the full entailment context; the narrow fallback handles the
    # current datatype-measure specialization where an isolated query cannot
    # reconstruct the recursor's Z3 sort declarations.
    scrut_ty = ctx.type_of(scrut.name)
    scrut_refined = ensure_refined(scrut_ty) if scrut_ty is not None else None
    if isinstance(scrut_refined, RefinedType) and not (
        isinstance(scrut_refined.refinement, LiquidLiteralBool) and scrut_refined.refinement.value is True
    ):
        scrut_ref = substitution_in_liquid(scrut_refined.refinement, LiquidVar(scrut.name), scrut_refined.name)
        unreachable = _obvious_refinement_contradiction(scrut_ref, fact)
        if not unreachable:
            try:
                unreachable = entailment(ctx, LiquidConstraint(LiquidApp(Name("!", 0), [fact])))
            except Exception:
                # A failed auxiliary query must never make a valid program
                # fail; the generated recursor constraint remains authoritative.
                unreachable = False
        if unreachable:
            raise UnreachablePatternError(
                handler,
                "the constructor contradicts the refinement of the matched value",
            )

    ctx2 = ctx
    for fn, ftype in fields:
        ctx2 = ctx2.with_var(fn, ftype)
    body_c = check(ctx2, hh, ct)
    c = implication_constraint(
        Name("_hyp", fresh_counter.fresh()),
        RefinedType(Name("_hypu", fresh_counter.fresh()), t_unit, fact),
        body_c,
    )
    for fn, ftype in reversed(fields):
        c = implication_constraint(fn, ftype, c)
    return c


def _check_definition_tail(
    ctx: TypingContext, term: Term, ty: Type, errors: list[CoreTypeCheckingError] | None
) -> Constraint:
    # Recovery follows only the top-level Rec continuation, never the body of
    # a definition. A failure in the final expression is recorded once too.
    if errors is None:
        return check(ctx, term, ty)
    try:
        return check(ctx, term, ty, _definition_errors=errors)
    except CoreTypeCheckingError as error:
        errors.append(error)
        return ctrue


def check(
    ctx: TypingContext, t: Term, ty: Type, *, _definition_errors: list[CoreTypeCheckingError] | None = None
) -> Constraint:
    try:
        assert wellformed(ctx, ty)
    except AssertionError:
        raise CoreWellformnessError(ty)
    match t, ty:
        case Hole(), _:
            # Open programs are checked before synthesis. This permission is
            # specific to holes, not to arbitrary values with forall types.
            return ctrue
        case Abstraction(name, body), AbstractionType(var_name, var_type, ret):
            ret = substitution_in_type(ret, Var(name), var_name)
            c = check(ctx.with_var(name, var_type), body, ret)
            return implication_constraint(name, var_type, c, body.loc)
        case Let(name, val, body), _:
            (c1, t1) = synth(ctx, val)
            opened_binders: tuple[tuple[Name, Type], ...] = ()
            if isinstance(t1, ExistentialType):
                opened_binders = t1.binders
                t1 = t1.body
            nctx: TypingContext = ctx
            for bn, bt in opened_binders:
                nctx = nctx.with_var(bn, bt)
            nctx = nctx.with_var(name, t1)
            c2 = check(nctx, body, ty)
            reflected_impl = _reflected_impl_for(name, t1, val, context=ctx)
            inner = implication_constraint(name, t1, c2, body.loc, reflected_impl=reflected_impl)
            for bn, bt in reversed(opened_binders):
                inner = implication_constraint(bn, bt, inner, body.loc)
            return conjoin(c1, inner)
        case Rec(var_name, var_type, var_value, body), _:
            if var_name in ctx.trusted_names:
                t1 = fresh(ctx, var_type)
                trusted_ctx: TypingContext = ctx.with_var(var_name, t1)
                c2 = _check_definition_tail(trusted_ctx, body, ty, _definition_errors)
                return implication_constraint(var_name, t1, c2, body.loc, keep_refinements=True)
            has_metric = bool(t.decreasing_by)
            # See the ``synth`` Rec arm: a ``mutual`` group's inductive hypothesis
            # is only sound when every member carries a termination metric.
            group_has_metric = has_metric and all(bool(c.decreasing_by) for c in t.companions)
            t1 = fresh(ctx, var_type)
            # The recursive occurrence may assume the declared (refined) return
            # type as an inductive hypothesis only when a well-founded
            # termination metric justifies the induction. Without one, weaken
            # the hypothesis to the bare codomain so a non-terminating
            # definition cannot "prove" an absurd refinement (see
            # recursion_soundness_test.py). Non-recursive bindings are
            # unaffected: their body never references var_name.
            rec_t1 = t1 if group_has_metric else _erase_return_refinement(t1)
            rec_ctx: TypingContext = ctx.with_var(var_name, rec_t1)
            # Bring mutually-recursive siblings into scope for the value.
            comp_types: list[tuple[Name, Type]] = [(c.name, fresh(ctx, c.type)) for c in t.companions]
            for cname, ctype in comp_types:
                rec_ctx = rec_ctx.with_var(cname, ctype if group_has_metric else _erase_return_refinement(ctype))
            nrctx: TypingContext = ctx.with_var(var_name, t1)
            try:
                with _checking_reflected_result(var_name, var_type):
                    c1 = check(rec_ctx, var_value, var_type)
            except CoreTypeCheckingError as error:
                if _definition_errors is None:
                    raise
                _definition_errors.append(error)
                # Keep the declared signature in scope to avoid undefined-name
                # cascades. Do not reflect the failed implementation or generate
                # further obligations for it. This is diagnostic-only recovery:
                # the original error still prevents compilation/execution.
                c2 = _check_definition_tail(nrctx, body, ty, _definition_errors)
                return implication_constraint(var_name, t1, c2, body.loc, keep_refinements=True)
            # Termination obligations (incl. cross-function calls) need siblings.
            term_ctx: TypingContext = nrctx
            for cname, ctype in comp_types:
                term_ctx = term_ctx.with_var(cname, ctype)
            c2 = _check_definition_tail(nrctx, body, ty, _definition_errors)
            reflected_impl = _reflected_impl_for(
                var_name,
                t1,
                var_value,
                has_termination_metric=group_has_metric,
                context=ctx,
            )
            keep_refs = _is_trusted_native_value(var_value)
            c1 = implication_constraint(
                var_name, t1, c1, var_value.loc, reflected_impl=reflected_impl, keep_refinements=keep_refs
            )
            c2 = implication_constraint(
                var_name, t1, c2, body.loc, reflected_impl=reflected_impl, keep_refinements=True
            )
            term_c = termination_metric_constraints(t, term_ctx)
            # Termination must be proved without assuming self-reflection;
            # an inconsistent nonterminating definition cannot justify itself.
            term_c = implication_constraint(var_name, t1, term_c, var_value.loc, keep_refinements=keep_refs)
            # Declare mutually-recursive siblings so calls to them inside this
            # member's value translate (selfified applications such as
            # ``v == odd (n - 1)``). Reflect a sibling's definition when the group
            # is well-founded and its body reflects, so relational refinements
            # like ``{r | g r = x}`` can use it; otherwise declare it uninterpreted.
            for comp, (cname, ctype) in zip(t.companions, comp_types, strict=True):
                comp_reflected = (
                    _reflected_impl_for(
                        cname, ctype, comp.value, has_termination_metric=group_has_metric, context=rec_ctx
                    )
                    if (group_has_metric and comp.value is not None)
                    else None
                )
                comp_keep = comp.value is not None and _is_trusted_native_value(comp.value)
                c1 = implication_constraint(
                    cname, ctype, c1, var_value.loc, reflected_impl=comp_reflected, keep_refinements=comp_keep
                )
            return conjoin(conjoin(c1, c2), term_c)
        case If(cond, then, otherwise), _:
            y = Name("_cond", fresh_counter.fresh())
            liq_cond = liquefy(cond)
            # Synth the condition so its refinement can be carried into
            # the branches: for ``cond : {b: Bool | r(b)}`` we add
            # ``r(liq_cond)`` to both branches' hypotheses, alongside
            # the truth/falsity fact. Existential binders are opened
            # into the branch context (mirroring how ``Let`` does it).
            (c_synth, t_cond) = _synth_condition(ctx, cond)
            ex_binders: tuple[tuple[Name, Type], ...] = ()
            if isinstance(t_cond, ExistentialType):
                ex_binders = t_cond.binders
                t_cond = t_cond.body
            c_sub = sub(ctx, t_cond, t_bool, cond.loc)
            if liq_cond is None:
                # Higher-order guards need not liquefy. A fresh Boolean witness
                # retains branch path sensitivity without inventing facts about
                # the opaque computation, and remains scoped in the result.
                witness = Name("opaque_cond", fresh_counter.fresh())
                liq_cond = LiquidVar(witness)
                ex_binders += ((witness, t_bool),)
            branch_ctx = ctx
            for bn, bt in ex_binders:
                branch_ctx = branch_ctx.with_var(bn, bt)
            cond_ref: "LiquidTerm | None" = None
            t_cond_r = ensure_refined(t_cond)
            if isinstance(t_cond_r, RefinedType) and not (
                isinstance(t_cond_r.refinement, LiquidLiteralBool) and t_cond_r.refinement.value is True
            ):
                cond_ref = substitution_in_liquid(t_cond_r.refinement, liq_cond, t_cond_r.name)
            name_pos = Name("branch_pos", fresh_counter.fresh())
            c1 = implication_constraint(
                y,
                RefinedType(name_pos, t_int, _and(liq_cond, cond_ref)),
                check(branch_ctx, then, ty),
                then.loc,
            )
            name_neg = Name("branch_neg", fresh_counter.fresh())
            c2 = implication_constraint(
                y,
                RefinedType(
                    name_neg,
                    t_int,
                    _and(LiquidApp(Name("!", 0), [liq_cond]), cond_ref),
                ),
                check(branch_ctx, otherwise, ty),
                otherwise.loc,
            )
            # Guard preconditions cannot assume the guard's result facts.
            if_constraint: Constraint = conjoin(c_sub, conjoin(c1, c2))
            for bn, bt in reversed(ex_binders):
                if_constraint = implication_constraint(bn, bt, if_constraint, t.loc)
            return conjoin(c_synth, if_constraint)
        case TypeAbstraction(name, kind, body), TypePolymorphism(var_name, var_kind, var_body):
            if kind != var_kind:
                raise CoreWrongKindInTypeApplicationError(
                    term=t,
                    type=ty,
                    actual_kind=var_kind,
                    expected_kind=var_kind,
                )
            itype = substitute_vartype(var_body, TypeVar(name), var_name)
            return check(ctx.with_typevar(name, var_kind), body, itype)

        case RefinementAbstraction(pname, psort, inner), RefinementPolymorphism(rname, rsort, rbody):
            c_sort = sub(ctx, psort, rsort, t.loc)
            # ``rsort`` is the full (possibly n-ary) predicate type.
            fk_type = as_predicate_type(rsort)
            ctx_ext = ctx.with_refinement(pname, fk_type)
            body_open = substitution_liquid_in_type(rbody, LiquidVar(pname), rname)
            inner_sub = substitution_liquid_in_term(inner, LiquidVar(pname), rname)
            c_body = check(ctx_ext, inner_sub, body_open)
            return conjoin(c_sort, UninterpretedFunctionDeclaration(pname, fk_type, c_body, is_refinement=True))

        # per tutorial fig 8.4 Chk-RAbs
        case _, RefinementPolymorphism(name, sort, body):
            if isinstance(t, (Var, Application, Annotation, TypeApplication, RefinementApplication)):
                inferred_c, inferred_ty = synth(ctx, t)
                if isinstance(inferred_ty, RefinementPolymorphism):
                    # An alias or application can already carry the quantifier.
                    # Compare both schemas before considering implicit RAbs.
                    return conjoin(inferred_c, sub(ctx, inferred_ty, ty, t.loc))
            # ρ = κ : sort; φ = λx.fκ(x). ``sort`` is the full (possibly n-ary)
            # predicate type ``d1 -> ... -> Bool``.
            fk_name = Name("_f" + name.name, fresh_counter.fresh())
            fk_type = as_predicate_type(sort)
            # Γ' = Γ; fκ : sort
            ctx_ext = ctx.with_refinement(fk_name, fk_type)
            # s[ρ := fκ] — substitute κ → fk in the body type
            body_sub = substitution_liquid_in_type(body, LiquidVar(fk_name), name)
            # e[ρ := fκ] — substitute κ in types embedded in the term
            term_sub = substitution_liquid_in_term(t, LiquidVar(fk_name), name)
            c = check(ctx_ext, term_sub, body_sub)
            # Return (fκ :: sort → bool) ⇒ c
            return UninterpretedFunctionDeclaration(fk_name, fk_type, c, is_refinement=True)

        case _ if (rec_c := _try_check_recursor(ctx, t, ty)) is not None:
            # Fully-applied inductive eliminator (lowered ``match``): check each
            # branch against the expected motive so the matched constructor's
            # refinement reaches the branch body (path-sensitivity).
            return rec_c
        case _:
            (c, s) = synth(ctx, t)
            cp = sub(ctx, s, ty, t.loc)
            if cp == LiquidConstraint(LiquidLiteralBool(False)):
                raise CoreSubtypingError(ctx, t, s, ty)
            return conjoin(c, cp)


def check_type(ctx: TypingContext, t: Term, ty: Type = top) -> bool:
    """Returns whether expression t has type ty in context ctx."""
    try:
        assert wellformed(ctx, ty)
        constraint = check(ctx, t, ty)
        v = entailment(ctx, constraint)
        return v
    except CoreTypeCheckingError:
        return False


def constraint_to_parts(
    c: Constraint, typing_ctx: TypingContext | None = None
) -> Iterable[tuple[Constraint, Location | None]]:
    """Prepares a constraint into a list of sub-problems for error messages.
    Yields (constraint, location) pairs where location is the AST location
    associated with the failing constraint part."""
    from aeon.verification.trace import goal_location

    atoms = extract_qualifier_atoms(typing_ctx) if typing_ctx is not None else frozenset()
    # A Horn variable standing for an abstract refinement may occur in several
    # of the parts below, and it must be given the same solution in all of
    # them. Solve it once over the whole constraint and inline the result, so
    # each part is a plain (Horn-free) verification condition.
    if contains_horn_constraint(c):
        c = apply_constraint(horn_assignment(c, typing_ctx, atoms), c)
    for cons in conjunctive_normal_form(c):
        if not is_implication_true(cons):
            if not solve(cons, typing_ctx=typing_ctx, qualifier_atoms=atoms):
                # Every conjunct is required, but a disjunction requires only
                # one alternative. Splitting OR invents a stronger contract
                # and can show a witness that satisfies another alternative.
                failing = [
                    part
                    for part in split_and_in_conclusion(cons)
                    if not solve(part, typing_ctx=typing_ctx, qualifier_atoms=atoms)
                ] or [cons]
                for part in failing:
                    prepared = prepare_vc_for_display(part, preserve_goal=True)
                    goal_loc = goal_location(part)
                    if not isinstance(goal_loc, FileLocation):
                        goal_loc = constraint_location(prepared)
                        if not isinstance(goal_loc, FileLocation):
                            goal_loc = constraint_location(part)
                    yield prepared, goal_loc


def _constraint_errors(ctx: TypingContext, term: Term, expected_type: Type, constraint: Constraint) -> list[AeonError]:
    if entailment(ctx, constraint):
        return []
    full_constraint = entailment_context(ctx, constraint)
    errors: list[AeonError] = [
        LiquidTypeCheckingFailedRelation(ctx, term, expected_type, vc, loc)
        for vc, loc in constraint_to_parts(full_constraint, ctx)
    ]
    if not errors:
        # Reject the program even if splitting fails to identify a culprit.
        errors = [
            LiquidTypeCheckingFailedRelation(
                ctx, term, expected_type, full_constraint, constraint_location(full_constraint)
            )
        ]
    return errors


def check_type_errors(
    ctx: TypingContext,
    term: Term,
    expected_type: Type,
    *,
    recover_definitions: bool = False,
) -> Iterable[AeonError]:
    if not wellformed(ctx, expected_type):
        return [CoreWellformnessError(expected_type)]

    # Constraint-based type checking, then linearity checking. Both passes
    # are reported together so the user sees every diagnostic in one go.
    from aeon.typechecking.linearity import check_linearity

    try:
        constraint = check(ctx, term, expected_type)
        type_errors = _constraint_errors(ctx, term, expected_type, constraint)
    except CoreTypeCheckingError as first_error:
        if not recover_definitions or not isinstance(term, Rec):
            return [first_error]
        # The normal checker remains authoritative. Only when it rejects with
        # a core error, retry for diagnostics, using the declared signatures of
        # failed definitions. These partial obligations must not be published
        # as proof evidence, nor can recovery turn rejection into acceptance.
        from aeon.verification.trace import suspend_verification

        recovery_errors: list[CoreTypeCheckingError] = []
        with suspend_verification():
            constraint = _check_definition_tail(ctx, term, expected_type, recovery_errors)
            try:
                type_errors = _constraint_errors(ctx, term, expected_type, constraint)
            except CoreTypeCheckingError as error:
                recovery_errors.append(error)
                type_errors = []
        for i, recovered in enumerate(recovery_errors):
            if type(recovered) is type(first_error) and recovered.position() == first_error.position():
                recovery_errors[i] = first_error
                break
        else:
            recovery_errors.insert(0, first_error)
        return [*recovery_errors, *type_errors]

    linearity_errors = check_linearity(term, ctx)
    return type_errors + list(linearity_errors)
