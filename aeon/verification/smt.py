from __future__ import annotations

from dataclasses import dataclass, fields, is_dataclass, replace
from enum import Enum
from functools import reduce
from typing import Any, Callable, TypeVar as TypingTypeVar
from collections.abc import MutableMapping
from typing import Generator
from loguru import logger

from z3 import Function
from z3 import is_array_sort
from z3 import is_expr
from z3 import Int
from z3 import Length
from z3 import IntVal
from z3 import is_int
from z3 import Real
from z3 import RealVal
from z3 import StringVal
from z3 import sat
from z3 import unknown
from z3.z3 import And
from z3.z3 import Bool
from z3.z3 import BoolRef
from z3.z3 import BoolSort
from z3.z3 import Const
from z3.z3 import DeclareSort
from z3.z3 import If
from z3.z3 import Implies
from z3.z3 import IntSort
from z3.z3 import RealSort
from z3.z3 import Not
from z3.z3 import Or
from z3.z3 import String
from z3.z3 import StringSort
from z3.z3 import SortRef
from z3.z3types import Z3Exception
from z3 import Datatype
from z3 import BoolVal, Concat, SeqSort, Unit, simplify, is_app_of, Z3_OP_SEQ_CONCAT, Z3_OP_SEQ_UNIT
from z3 import Distinct, EmptySet, SetAdd, SetUnion, SetIntersect, SetDifference, IsMember, IsSubset, SetSort

from aeon.core.liquid import LiquidApp
from aeon.core.types import LiquidHornApplication, TypeConstructor
from aeon.core.liquid import LiquidLiteralBool
from aeon.core.liquid import LiquidLiteralFloat
from aeon.core.liquid import LiquidLiteralInt
from aeon.core.liquid import LiquidLiteralString
from aeon.core.liquid import LiquidLiteralUnit
from aeon.core.liquid import LiquidTerm
from aeon.core.liquid import LiquidVar
from aeon.core.liquid import liquid_free_vars
from aeon.core.liquid_ops import mk_liquid_and
from aeon.core.substitutions import substitution_in_liquid, substitution_in_type
from aeon.core.terms import Var
from aeon.core.types import AbstractionType, RefinedType, RefinementPolymorphism, Top, TypePolymorphism
from aeon.core.types import Type
from aeon.core.types import TypeVar
from aeon.core.types import t_bool, t_int, t_float, t_set, t_string, t_unit
from aeon.core.types import type_free_term_vars
from aeon.verification.set_macros import expand_abstract_sets, set_element
from aeon.verification.sub import lower_constraint_type
from aeon.verification.vcs import Conjunction
from aeon.verification.vcs import alpha_key
from aeon.verification.vcs import Constraint
from aeon.verification.vcs import Implication
from aeon.verification.vcs import LiquidConstraint
from aeon.verification.vcs import ReflectedFunctionDeclaration
from aeon.verification.vcs import UninterpretedFunctionDeclaration
from aeon.utils.name import Name, fresh_counter
from aeon.compilation.session import SessionMapping, current_session
from aeon.verification.state import VerificationState
from aeon.verification.smt_datatypes import (
    clear_datatype_cache,
    constructor_logical_name,
    constructors_for_env,
    is_datatype_constructor_name,
    is_measure_recfunction,
    is_registered_inductive,
    lookup_constructor,
    lookup_measure,
    measures_for_env,
    strip_binder_id,
    try_build_inductive_sort,
)

smt_function_types: dict[str, list[Type]] = {
    "smtEqInt": [t_int, t_int, t_bool],
    "smtEqFloat": [t_float, t_float, t_bool],
    "smtEqBool": [t_float, t_float, t_bool],
    "smtEqString": [t_string, t_string, t_bool],
    "smtNeqInt": [t_int, t_int, t_bool],
    "smtNeqFloat": [t_float, t_float, t_bool],
    "smtNeqBool": [t_float, t_float, t_bool],
    "smtNeqString": [t_string, t_string, t_bool],
    "smtNot": [t_bool, t_bool],
    "smtLeqInt": [t_int, t_int, t_bool],
    "smtLeqFloat": [t_float, t_float, t_bool],
    "smtLtInt": [t_int, t_int, t_bool],
    "smtLtFloat": [t_float, t_float, t_bool],
    "smtAnd": [t_bool, t_bool, t_bool],
    "smtOr": [t_bool, t_bool, t_bool],
    "smtPlusInt": [t_int, t_int, t_int],
    "smtMinusInt": [t_int, t_int, t_int],
    "smtMultInt": [t_int, t_int, t_int],
    "smtDivInt": [t_int, t_int, t_int],
    "smtModInt": [t_int, t_int, t_int],
    "smtPlusFloat": [t_float, t_float, t_float],
    "smtMinusFloat": [t_float, t_float, t_float],
    "smtMultFloat": [t_float, t_float, t_float],
    "smtDivFloat": [t_float, t_float, t_float],
    "smtImplies": [t_bool, t_bool, t_bool],
    # SMT Set operations
    "smtSetSng": [t_int, t_set],
    "smtSetCup": [t_set, t_set, t_set],
    "smtSetCap": [t_set, t_set, t_set],
    "smtSetDif": [t_set, t_set, t_set],
    "smtSetMem": [t_int, t_set, t_bool],
    "smtSetSub": [t_set, t_set, t_bool],
    "smtEqSet": [t_set, t_set, t_bool],
    "smtNeqSet": [t_set, t_set, t_bool],
}

smt_function_translation: dict[str, list[str]] = {
    "==": ["smtEqBool", "smtEqInt", "smtEqFloat", "smtEqString", "smtEqSet"],
    "!=": ["smtNeqBool", "smtNeqInt", "smtNeqFloat", "smtNeqString", "smtNeqSet"],
    "!": ["smtNot"],
    "<": ["smtLeqInt", "smtLeqFloat"],
    "<=": ["smtLtInt", "smtLtFloat"],
    "&&": ["smtAnd"],
    "||": ["smtOr"],
    "+": ["smtPlusInt", "smtPlusFloat"],
    "-": ["smtMinusInt", "smtMinusFloat"],
    "*": ["smtMultInt", "smtMultFloat"],
    "/": ["smtDivInt", "smtDivFloat"],
    "%": ["smtModInt"],
    "-->": ["smtImplies"],
    "Set_sng": ["smtSetSng"],
    "Set_cup": ["smtSetCup"],
    "Set_cap": ["smtSetCap"],
    "Set_dif": ["smtSetDif"],
    "Set_mem": ["smtSetMem"],
    "Set_sub": ["smtSetSub"],
}


def _array_literal(*values: Any) -> Any:
    values = tuple(
        BoolVal(v) if isinstance(v, bool) else StringVal(v) if isinstance(v, str) else _coerce_z3_arg(v) for v in values
    )
    cache = current_session().state(VerificationState).array_literals
    key = tuple(_array_ast_key(value) for value in values)
    if key not in cache:
        elements = [Unit(v) for v in values]
        cache[key] = elements[0] if len(elements) == 1 else Concat(*elements)
        _bound(cache)
    return cache[key]


def _array_ast_key(value: Any) -> tuple[int, int]:
    # Cache entries keep the ASTs alive so Z3 cannot recycle their ids.
    return (value.ctx_ref().value, value.get_id())


def _array_get(array: Any, index: Any) -> Any:
    """Keep reads of literal tables in arithmetic, including symbolic indices."""
    state = current_session().state(VerificationState)
    array_key = _array_ast_key(array)
    index_key: tuple[str, int] | tuple[int, int] = ("int", index) if isinstance(index, int) else _array_ast_key(index)
    key = (array_key, index_key)
    cached = state.array_reads.get(key)
    if cached is not None:
        return cached[2]
    result = _array_get_uncached(array, index, array_key)
    state.array_reads[key] = (array, index, result)
    _bound(state.array_reads)
    return result


def _array_get_uncached(array: Any, index: Any, array_key: tuple[int, int]) -> Any:
    items: list[Any] = []

    def collect(term: Any) -> bool:
        if is_app_of(term, Z3_OP_SEQ_UNIT):
            items.append(term.arg(0))
            return True
        return is_app_of(term, Z3_OP_SEQ_CONCAT) and all(collect(child) for child in term.children())

    cache = current_session().state(VerificationState).array_elements
    cached = cache.get(array_key)
    if cached is None:
        elements = tuple(items) if collect(array) and items else None
        cache[array_key] = (array, elements)
        _bound(cache)
    else:
        elements = cached[1]
    if elements:
        items = list(elements)
        if isinstance(index, int) and 0 <= index < len(items):
            return items[index]

        def select(lo: int, hi: int) -> Any:
            if hi - lo == 1:
                return items[lo]
            mid = (lo + hi) // 2
            return If(index < mid, select(lo, mid), select(mid, hi))

        return If(And(index >= 0, index < len(items)), select(0, len(items)), array[index])
    return simplify(array[index])


_array_functions: dict[str, Any] = {
    "__array_literal": _array_literal,
    "__array_concat": Concat,
    "__array_get": _array_get,
    "__array_size": lambda arr: simplify(Length(arr)),
}


base_functions: dict[str, Any] = {
    "==": lambda x, y: x == y,
    "!=": lambda x, y: x != y,
    "<": lambda x, y: x < y,
    "<=": lambda x, y: x <= y,
    ">": lambda x, y: x > y,
    ">=": lambda x, y: x >= y,
    "!": lambda x: Not(x),
    "&&": lambda x, y: And(x, y),
    "||": lambda x, y: Or(x, y),
    "+": lambda x, y: x + y,
    "-": lambda x, y: x - y,
    "*": lambda x, y: x * y,
    # Integer division rounds down, matching the interpreter and signed modulo.
    "/": lambda x, y: If(y < 0, (-x) / (-y), x / y) if is_int(x) and is_int(y) else x / y,
    # Runtime follows Python: a nonzero remainder has the divisor's sign.
    # Z3 mod instead always returns a nonnegative remainder.
    "%": lambda x, y: If(y < 0, -((-x) % (-y)), x % y),
    "-->": lambda x, y: Implies(x, y),
    "ite": lambda c, t, e: If(c, t, e),
    # String.len -> Z3's native string-length, so refinements over string length
    # (e.g. the `len i` preconditions of String.slice/replace/split) connect to
    # Z3's string theory. Without this, `String_len` would be an uninterpreted
    # symbol and `len "hello"` could not be shown to equal 5, so length-refined
    # operations were undischargeable on string literals.
    "String_len": lambda s: Length(s),
    # SMT Set operations
    "Set_empty": EmptySet(IntSort()),
    "Set_sng": lambda x: SetAdd(EmptySet(IntSort()), x),
    "Set_cup": lambda a, b: SetUnion(a, b),
    "Set_cap": lambda a, b: SetIntersect(a, b),
    "Set_dif": lambda a, b: SetDifference(a, b),
    "Set_mem": lambda x, s: IsMember(x, s),
    "Set_sub": lambda a, b: IsSubset(a, b),
}


@dataclass
class SMTContext:
    sorts: list[str]
    functions: dict[str, AbstractionType]
    variables: dict[str, TypeConstructor]
    premises: list[LiquidTerm]
    reflected_functions: dict[str, tuple[tuple[Name, ...], LiquidTerm]]

    def with_sort(self, name: Name) -> SMTContext:
        return SMTContext(
            self.sorts + [str(name)], self.functions, self.variables, self.premises, self.reflected_functions
        )

    def with_function(self, name: Name, ty: AbstractionType) -> SMTContext:
        return SMTContext(
            self.sorts, {**self.functions, str(name): ty}, self.variables, self.premises, self.reflected_functions
        )

    def with_var(self, name: Name, ty: TypeConstructor) -> SMTContext:
        return SMTContext(
            self.sorts, self.functions, {**self.variables, str(name): ty}, self.premises, self.reflected_functions
        )

    def with_premise(self, p: LiquidTerm) -> SMTContext:
        return SMTContext(self.sorts, self.functions, self.variables, self.premises + [p], self.reflected_functions)

    def with_reflected_function(self, name: Name, params: tuple[Name, ...], body: LiquidTerm) -> SMTContext:
        return SMTContext(
            self.sorts,
            self.functions,
            self.variables,
            self.premises,
            {**self.reflected_functions, str(name): (params, body)},
        )


def _ple_unfold_once(
    t: LiquidTerm,
    reflected_functions: dict[str, tuple[tuple[Name, ...], LiquidTerm]],
) -> tuple[LiquidTerm, bool]:
    match t:
        case LiquidApp(fun, args, loc):
            n_args: list[LiquidTerm] = []
            changed = False
            for arg in args:
                n_arg, arg_changed = _ple_unfold_once(arg, reflected_functions)
                n_args.append(n_arg)
                changed = changed or arg_changed
            key = str(fun)
            if key in reflected_functions:
                params, body = reflected_functions[key]
                if len(params) == len(n_args):
                    cache = current_session().state(VerificationState).reflected_calls
                    call = (fun, params, body, tuple(n_args))
                    unfolded = cache.get(call)
                    if unfolded is None:
                        unfolded = body
                        for param, arg in zip(params, n_args):
                            unfolded = substitution_in_liquid(unfolded, arg, param)
                        cache[call] = unfolded
                        _bound(cache)
                    return unfolded, True
            if changed:
                return LiquidApp(fun, n_args, loc=loc), True
            return t, False
        case _:
            return t, False


# Cache for ``ple_unfold_fixpoint`` keyed by ``(id(term), id(reflected_funcs))``
# with identity checks (so a recycled ``id`` can never yield a stale hit). With
# premise objects shared across the conjuncts of a solve (see
# ``_specialize_liquid_term``), the same unfolding is requested repeatedly;
# unfolding is a pure function of its inputs, so reusing the result is sound.
_ple_cache = SessionMapping(lambda: current_session().state(VerificationState).ple)


def ple_unfold_fixpoint(
    t: LiquidTerm,
    reflected_functions: dict[str, tuple[tuple[Name, ...], LiquidTerm]],
    max_steps: int = 256,
) -> LiquidTerm:
    # No reflected functions in scope -> nothing can unfold. Skip the loop
    # (and its per-call ``repr``/``term_size`` work, which otherwise dominates
    # on large reflection-free premises) and return the term unchanged. This
    # also preserves object identity, which the translate-time memo relies on.
    if not reflected_functions:
        return t
    key = (id(t), id(reflected_functions))
    hit = _ple_cache.get(key)
    if hit is not None and hit[0] is t and hit[1] is reflected_functions:
        return hit[2]
    result = _ple_unfold_fixpoint_uncached(t, reflected_functions, max_steps)
    _ple_cache[key] = (t, reflected_functions, result)
    _bound(_ple_cache)
    return result


def _ple_unfold_fixpoint_uncached(
    t: LiquidTerm,
    reflected_functions: dict[str, tuple[tuple[Name, ...], LiquidTerm]],
    max_steps: int = 256,
) -> LiquidTerm:
    def term_size(node: LiquidTerm) -> int:
        match node:
            case LiquidApp(_, args):
                return 1 + sum(term_size(a) for a in args)
            case _:
                return 1

    max_term_size = 4096
    current = t
    start_size = term_size(current)
    seen: set[str] = {repr(current)}
    unfolded_steps = 0
    stop_reason = "fixpoint"
    for _ in range(max_steps):
        current, changed = _ple_unfold_once(current, reflected_functions)
        if not changed:
            stop_reason = "no_change"
            break
        unfolded_steps += 1
        if term_size(current) > max_term_size:
            stop_reason = "size_guard"
            break
        signature = repr(current)
        if signature in seen:
            stop_reason = "seen_guard"
            break
        seen.add(signature)
    logger.debug(
        "PLE unfold: steps={} start_size={} final_size={} stop={} reflected_funs={}",
        unfolded_steps,
        start_size,
        term_size(current),
        stop_reason,
        len(reflected_functions),
    )
    return current


def _name_token(name: Name) -> str:
    """Mangling token for a ``Name``.

    Includes the binder ID (separated by ``__`` so it can't be confused
    with the single-``_`` separator between mangled args) when non-zero
    — so two user types that share a string name but live in different
    scopes (e.g. ``T`` imported from two modules) don't accidentally
    collide on a single Z3 sort.
    """
    if name.id <= 0:
        return name.name
    return f"{name.name}__{name.id}"


def _mangle_sort_name(t: Type) -> str:
    """Deterministic sort name for a parametric type constructor.

    ``Pair Dataset Dataset`` → ``"Pair_Dataset_Dataset"`` (with
    per-``Name`` ID suffixes appended via ``__id`` when the binder ID
    is non-zero); nested apps mangle recursively. Used by ``get_sort``
    to give each instantiation its own Z3 sort while keeping the sort
    name consistent across uses (so two variables of the same Aeon
    type share a Z3 sort and can be compared).
    """
    match t:
        case TypeConstructor(name, []):
            return _name_token(name)
        case TypeConstructor(name, args):
            return _name_token(name) + "_" + "_".join(_mangle_sort_name(a) for a in args)
        case TypeVar(name):
            return _name_token(name)
        case _:
            return str(t)


def _specialize_type(ty: Type, mapping: dict[str, TypeConstructor]) -> Type:
    match ty:
        case TypeConstructor(name, args) if not args:
            return mapping.get(name.name, ty)
        case TypeConstructor(name, args):
            # Recurse into args: ``Pair a b`` with mapping ``{a → Dataset,
            # b → Dataset}`` becomes ``Pair Dataset Dataset``.
            sargs = [_specialize_type(a, mapping) for a in args]
            assert all(isinstance(s, (TypeConstructor, TypeVar, RefinedType)) for s in sargs)
            return TypeConstructor(name, sargs, loc=ty.loc, refinements=ty.refinements)
        case AbstractionType(vname, vty, body, loc):
            svty = _specialize_type(vty, mapping)
            sbody = _specialize_type(body, mapping)
            assert isinstance(svty, (Top, TypeVar, TypeConstructor, RefinedType, AbstractionType))
            return AbstractionType(vname, svty, sbody, loc=loc)
        case TypePolymorphism(_, _, body):
            return _specialize_type(body, mapping)
        case RefinementPolymorphism(_, _, body):
            return _specialize_type(body, mapping)
        case RefinedType(vname, bty, ref, loc):
            sbty = _specialize_type(bty, mapping)
            assert isinstance(sbty, (TypeConstructor, TypeVar))
            return RefinedType(vname, sbty, ref, loc=loc)
        case _:
            return ty


def _collect_specialisation(expected: Type, actual: Type, subst: dict[str, TypeConstructor]) -> None:
    """Walk an expected/actual type pair to harvest TypeVar bindings.

    For a polymorphic projection whose param type is ``Pair a b`` and a
    call-site whose argument has type ``Pair Dataset Dataset``, populate
    ``subst`` with ``a → Dataset`` and ``b → Dataset``. Only fires when
    the *expected* position is a TypeConstructor with a lowercase name
    (the convention for lowered TypeVars).

    ``actual`` originates from ``_term_base_type``, which only ever
    returns a ``TypeConstructor`` (or ``None``, which the caller
    filters before invoking us). Inner recursive calls also stay within
    the TypeConstructor world because we descend into ``actual.args``.
    Nothing else makes sense as a Z3-typeable carrier of a substitution.
    """
    assert isinstance(actual, TypeConstructor), (
        f"_collect_specialisation: actual must be a TypeConstructor (got {actual!r}); "
        f"_term_base_type is the documented source and only returns TypeConstructor"
    )
    while isinstance(expected, RefinedType):
        expected = expected.type
    if not isinstance(expected, TypeConstructor):
        return
    if not expected.args:
        n = expected.name.name
        if n[:1].islower() and n not in {"Int", "Bool", "Float", "String", "Unit", "Top"}:
            subst[n] = actual
        return
    if expected.name == actual.name and len(expected.args) == len(actual.args):
        for ea, aa in zip(expected.args, actual.args):
            _collect_specialisation(ea, aa, subst)


def _term_base_type(
    t: LiquidTerm,
    variables: dict[str, TypeConstructor],
    functions: dict[str, AbstractionType] | None = None,
) -> TypeConstructor | None:
    from aeon.core.reflection import datatype_operation
    from aeon.verification.constructor_registry import get_constructor_fields

    if isinstance(t, LiquidApp) and (operation := datatype_operation(t.fun)) is not None:
        kind, ctor, index = operation
        if kind == "$is":
            return t_bool
        carrier = _term_base_type(t.args[0], variables, functions)
        fields = get_constructor_fields(ctor) or []
        if carrier is not None and index < len(fields):
            field = fields[index]
            if field.startswith("#"):
                return carrier.args[int(field[1:])]  # type: ignore[return-value]
            if field == carrier.name.name:
                return carrier
            return TypeConstructor(Name(field))
    match t:
        case LiquidLiteralInt():
            return t_int
        case LiquidLiteralFloat():
            return t_float
        case LiquidLiteralBool():
            return t_bool
        case LiquidLiteralString():
            return t_string
        case LiquidLiteralUnit():
            return t_unit
        case LiquidVar(name):
            return variables.get(str(name), None)
        case LiquidApp(fun_name, args) if functions is not None:
            # A fully-applied function/constructor argument (e.g. a
            # ``.box 3`` constructor or a recursively-resolved instance
            # dictionary). Its base type is the function's result type
            # after peeling one abstraction per supplied argument. By the
            # time we get here ``_specialize_liquid_term`` has already
            # processed the argument subterm, so a monomorphised twin with
            # a concrete result type is in ``functions``.
            fty = functions.get(str(fun_name))
            if fty is None:
                return None
            cur: Type = fty
            while isinstance(cur, (TypePolymorphism, RefinementPolymorphism)):
                cur = cur.body
            for _ in args:
                if not isinstance(cur, AbstractionType):
                    return None
                cur = cur.type
            lowered = lower_constraint_type(cur)
            return lowered if isinstance(lowered, TypeConstructor) else None
        case _:
            return None


def _specialization_name(base: str, concrete: tuple[str, ...]) -> str:
    return f"{base}__spec__{'__'.join(concrete)}"


def _specialize_liquid_term(
    t: LiquidTerm,
    functions: dict[str, AbstractionType],
    variables: dict[str, TypeConstructor],
    reflected_functions: dict[str, tuple[tuple[Name, ...], LiquidTerm]],
    specializations: dict[tuple[str, tuple[str, ...]], str],
) -> tuple[LiquidTerm, dict[str, AbstractionType], dict[str, tuple[tuple[Name, ...], LiquidTerm]]]:
    if not isinstance(t, LiquidApp):
        return t, functions, reflected_functions

    nfuncs = functions
    nref = reflected_functions
    nargs: list[LiquidTerm] = []
    # Track whether any argument was actually rewritten. When nothing changes
    # we return the *original* ``t`` object rather than an identical-but-fresh
    # ``LiquidApp``. `flatten` specializes the same accumulated-premise objects
    # once per sibling conjunct, so preserving identity here lets the
    # translate-time memo (keyed by object id) dedup those premises across the
    # many CanonicConstraints of one solve instead of re-walking them each time.
    args_changed = False
    for a in t.args:
        sa, nfuncs, nref = _specialize_liquid_term(a, nfuncs, variables, nref, specializations)
        if sa is not a:
            args_changed = True
        nargs.append(sa)

    fname = str(t.fun)
    # Specialize constructor signatures too, so enclosing applications can
    # infer concrete type arguments from their results.
    if fname not in nfuncs:
        return (t if not args_changed else LiquidApp(t.fun, nargs, loc=t.loc)), nfuncs, nref

    fty = nfuncs[fname]
    if len(nargs) == 2 and fname in nref:
        from aeon.verification.array_logic import has_copy_array_read_body

        params, body = nref[fname]
        if has_copy_array_read_body(params, body) and isinstance(fty.type, AbstractionType):
            # A source refinement omits Copy evidence. Give that logical call
            # its own arity; the executable signature and explicit calls keep it.
            logical_name = fname + "__logical"
            nfuncs = {**nfuncs, logical_name: fty.type}
            nref = {**nref, logical_name: (params[1:], body)}
            return _specialize_liquid_term(
                LiquidApp(Name(logical_name, 0), nargs, loc=t.loc), nfuncs, variables, nref, specializations
            )
    cur: Type = fty
    subst: dict[str, TypeConstructor] = {}
    for arg in nargs:
        if not isinstance(cur, AbstractionType):
            break
        actual = _term_base_type(arg, variables, nfuncs)
        if actual is not None:
            _collect_specialisation(cur.var_type, actual, subst)
        cur = cur.type

    if not subst:
        return (t if not args_changed else LiquidApp(t.fun, nargs, loc=t.loc)), nfuncs, nref

    concrete_sig = tuple(sorted(_mangle_sort_name(v) for v in subst.values()))
    skey = (fname, concrete_sig)
    if skey in specializations:
        sname = specializations[skey]
    else:
        sname = _specialization_name(fname, concrete_sig)
        nty = _specialize_type(fty, subst)
        assert isinstance(nty, AbstractionType)
        nfuncs = {**nfuncs, sname: nty}
        if fname in nref:
            nref = {**nref, sname: nref[fname]}
        specializations[skey] = sname
    return LiquidApp(Name(sname, 0), nargs, loc=t.loc), nfuncs, nref


def _ctx_with_curried_formals(ctx: SMTContext, fun_ty: AbstractionType) -> SMTContext:
    """Add Z3-scalar bindings for each curried parameter of ``fun_ty`` (for UFD / recursion VCs)."""
    out = ctx
    cur: Type = fun_ty
    while isinstance(cur, AbstractionType):
        base = lower_constraint_type(cur.var_type)
        base_tc: TypeConstructor
        match base:
            case TypeVar(iname):
                base_tc = TypeConstructor(iname)
            case TypeConstructor(_, _):
                # Keep args; ``get_sort`` mangles to a per-instantiation
                # Z3 sort so distinct instantiations stay separable while
                # still being shared across uses of the same Aeon type.
                base_tc = base
            case AbstractionType(_, _, _) | TypePolymorphism(_, _, _) | RefinementPolymorphism(_, _, _):
                base_tc = t_int
            case _:
                assert False, f"{base} ({type(base)}) is not a base type for curried formal."
        out = out.with_var(cur.var_name, base_tc)
        cur = cur.type
    return out


def _collect_liquid_apps(t: LiquidTerm, acc: list[LiquidApp]) -> None:
    """Gather every ``LiquidApp`` node (including nested ones) in ``t``."""
    if isinstance(t, LiquidApp):
        acc.append(t)
        for a in t.args:
            _collect_liquid_apps(a, acc)


def _refined_return_contract(app: LiquidApp, fun_ty: AbstractionType) -> LiquidTerm | None:
    r"""Instantiate the declared return refinement of ``app.fun`` at this call site.

    A declared function is encoded as a *bare uninterpreted* SMT symbol, so the
    postcondition stated by its return refinement never reaches the solver — a
    recursive call decreasing through a native helper (e.g. floor division,
    issue #378) cannot be proven no matter how precisely the helper is
    specified. Given ``f : (x1:T1) -> ... -> (xn:Tn) -> {r:B | post}`` and a call
    ``f(a1, ..., an)``, this returns the call's contract

    ``(pre1 /\ ... /\ pren) --> post[xi := ai, r := f(a1..an)]``

    where ``prek`` is ``Tk``'s refinement opened at ``ak``. The guard keeps the
    instantiation sound even where the precondition is not met: a native is
    trusted only over its declared domain, and a verified definition's body was
    only checked to satisfy ``post`` under its preconditions. Returns ``None``
    when the return type is unrefined (no fact to add), the arity mismatches, or
    the refinement is trivially ``true``.
    """
    formals: list[Name] = []
    var_types: list[Type] = []
    cur: Type = fun_ty
    while isinstance(cur, AbstractionType):
        formals.append(cur.var_name)
        var_types.append(cur.var_type)
        cur = cur.type
    if not isinstance(cur, RefinedType) or len(formals) != len(app.args):
        return None

    def open_formals(liq: LiquidTerm) -> LiquidTerm:
        for fname, arg in zip(formals, app.args):
            liq = substitution_in_liquid(liq, arg, fname)
        return liq

    # Postcondition: bind the result variable to the application itself, then
    # replace each formal with its actual argument.
    post = open_formals(substitution_in_liquid(cur.refinement, app, cur.name))
    # ``true`` adds nothing; ``false`` is the bottom contract of the polymorphic
    # ``native``/``uninterpreted`` builtins (``{x:a | false}``) — assuming it
    # would make every obligation vacuously provable, so never inject it.
    if post == LiquidLiteralBool(True) or post == LiquidLiteralBool(False):
        return None

    # Preconditions: each refined parameter type, opened at its argument (earlier
    # formals may appear in later types, so substitute them all).
    pres: list[LiquidTerm] = []
    for vt, arg in zip(var_types, app.args):
        if isinstance(vt, RefinedType):
            pre = open_formals(substitution_in_liquid(vt.refinement, arg, vt.name))
            if pre != LiquidLiteralBool(True):
                pres.append(pre)
    if not pres:
        return post
    guard = pres[0]
    for p in pres[1:]:
        guard = mk_liquid_and(guard, p)
    return LiquidApp(Name("-->", 0), [guard, post])


def _contract_well_scoped(t: LiquidTerm, ctx: SMTContext) -> bool:
    """Whether every symbol in ``t`` is declared at this SMT leaf.

    A kept refinement may mention symbols not in scope at a given call site —
    e.g. a refinement-polymorphism predicate bound where the function was
    declared. Injecting such a contract would make ``translate`` fail on an
    undeclared symbol. Operators (non-alphanumeric heads) are handled directly
    by ``translate_liq``; any other applied head must be a declared function (or
    a built-in), and every free variable must be a bound scalar.
    """
    if isinstance(t, LiquidHornApplication):
        # Signature metadata may still carry an unsolved inference hole.
        # It is not a logical fact until Horn solving has assigned it.
        return False
    if isinstance(t, LiquidVar):
        from aeon.verification.constructor_registry import get_constructor_groups

        return str(t.name) in ctx.variables or any(t.name.name in group for group in get_constructor_groups().values())
    if isinstance(t, LiquidApp):
        from aeon.core.reflection import datatype_operation

        is_operator = all(not c.isalnum() and c != "_" for c in t.fun.name)
        internal_array = t.fun.id == 0 and t.fun.name in _array_functions
        if not (
            is_operator
            or str(t.fun) in ctx.functions
            or t.fun.name in base_functions
            or internal_array
            or datatype_operation(t.fun)
        ):
            return False
        return all(_contract_well_scoped(a, ctx) for a in t.args)
    return True


def _refined_return_contracts(expr: LiquidTerm, ctx: SMTContext) -> list[LiquidTerm]:
    """Per-call-site return-refinement contracts for every declared function
    applied in ``expr`` or in the accumulated premises (issue #378)."""
    apps: list[LiquidApp] = []
    _collect_liquid_apps(expr, apps)
    for p in ctx.premises:
        _collect_liquid_apps(p, apps)
    contracts: list[LiquidTerm] = []
    seen: set[str] = set()
    for app in apps:
        fname = str(app.fun)
        # Checked definitions retain their postcondition only in continuation
        # scopes. The reflected signature used for their own body obligations
        # erases it in implication_constraint, avoiding circular assumptions.
        fun_ty = ctx.functions.get(fname)
        if not isinstance(fun_ty, AbstractionType):
            continue
        contract = _refined_return_contract(app, fun_ty)
        if contract is None or not _contract_well_scoped(contract, ctx):
            continue
        key = repr(contract)
        if key in seen:
            continue
        seen.add(key)
        contracts.append(contract)
    return contracts


@dataclass(init=False)
class CanonicConstraint:
    """Represents SMT-valid constraints."""

    sorts: list[str]
    functions: dict[str, AbstractionType]
    variables: dict[str, TypeConstructor]
    premise: LiquidTerm
    conclusion: LiquidTerm
    proof_key: str | None

    def __init__(self, ctx: SMTContext, pos: LiquidTerm):
        self.sorts = ctx.sorts
        self.functions = ctx.functions
        self.variables = ctx.variables
        self.premise = reduce(mk_liquid_and, ctx.premises, LiquidLiteralBool(True))
        self.conclusion = pos
        self.proof_key = None


class _RenameOccurrences:
    """Conservative name occurrences, scoped to one flattening traversal.

    Include bound names too: a false positive only costs an unnecessary rewrite.
    Unlike free-variable analysis, this also sees abstract predicate arguments
    and Horn applications. Unknown payloads disable the shortcut. No mutable
    syntax or proof results are cached across verification calls.
    """

    def __init__(self) -> None:
        self.cache: dict[int, tuple[object, frozenset[Name] | None]] = {}

    def contains(self, value: Type | LiquidTerm, name: Name) -> bool:
        key = id(value)
        cached = self.cache.get(key)
        if cached is None:
            names: set[Name] = set()
            pending: list[object] = [value]
            seen: set[int] = set()
            supported = True
            while pending:
                item = pending.pop()
                if isinstance(item, Name):
                    names.add(item)
                elif item is None or isinstance(item, (str, bytes, bool, int, float, Enum)):
                    continue
                elif id(item) not in seen:
                    seen.add(id(item))
                    if isinstance(item, (list, tuple)):
                        pending.extend(item)
                    elif is_dataclass(item) and not isinstance(item, type):
                        pending.extend(getattr(item, f.name) for f in fields(item) if f.name != "loc")
                    else:
                        supported = False
                        break
            cached = (value, frozenset(names) if supported else None)
            self.cache[key] = cached
        return cached[1] is None or name in cached[1]


def rename_constraint(
    c: Constraint, old_name: Name, new_name: Name, _occurrences: _RenameOccurrences | None = None
) -> Constraint:
    """Renames a binder within the constraint, to make it is unique."""
    # Verification conditions are DAGs, not necessarily trees. Rebuilding each
    # shared branch independently makes long @example suites exponential.
    memo: dict[int, Constraint] = {}
    occurrences = _occurrences if _occurrences is not None else _RenameOccurrences()

    def visit(node: Constraint) -> Constraint:
        key = id(node)
        if key not in memo:
            memo[key] = rename_node(node)
        return memo[key]

    def rename_node(c: Constraint) -> Constraint:
        return _rename_constraint_node(c, old_name, new_name, visit, occurrences)

    return visit(c)


def _rename_constraint_node(
    c: Constraint,
    old_name: Name,
    new_name: Name,
    visit: Callable[[Constraint], Constraint],
    occurrences: _RenameOccurrences,
) -> Constraint:
    def rename_liquid(term: LiquidTerm) -> LiquidTerm:
        return (
            substitution_in_liquid(term, LiquidVar(new_name), old_name)
            if occurrences.contains(term, old_name)
            else term
        )

    def rename_type(ty: AbstractionType) -> AbstractionType:
        if not occurrences.contains(ty, old_name):
            return ty
        result = substitution_in_type(ty, Var(new_name), old_name)
        assert isinstance(result, AbstractionType)
        return result

    match c:
        case LiquidConstraint(expr):
            nexpr = rename_liquid(expr)
            return c if nexpr is expr else replace(c, expr=nexpr)
        case Conjunction(c1, c2):
            n1, n2 = visit(c1), visit(c2)
            return c if n1 is c1 and n2 is c2 else Conjunction(n1, n2, loc=c.loc)
        case Implication(name, base, pred, seq):
            if name == old_name or name == new_name:
                # This binder shadows the variable being renamed.
                return c
            else:
                npred = rename_liquid(pred)
                nseq = visit(seq)
                return c if npred is pred and nseq is seq else Implication(name, base, npred, nseq, loc=c.loc)
        case UninterpretedFunctionDeclaration(name, absty, seq):
            nseq = visit(seq)
            renamed_type = rename_type(absty)
            return c if nseq is seq and renamed_type is absty else replace(c, type=renamed_type, seq=nseq)
        case ReflectedFunctionDeclaration(name, absty, params, body, seq):
            nbody = rename_liquid(body)
            nparams = tuple(new_name if p == old_name else p for p in params)
            nseq = visit(seq)
            renamed_type = rename_type(absty)
            if nbody is body and nparams == params and nseq is seq and renamed_type is absty:
                return c
            return ReflectedFunctionDeclaration(name, renamed_type, nparams, nbody, nseq)
        case _:
            assert False, f"Unexpected case {c} ({type(c)})"


def _trivial_constraint(c: Constraint, memo: dict[int, tuple[Constraint, bool]]) -> bool:
    cached = memo.get(id(c))
    if cached is not None:
        return cached[1]
    match c:
        case LiquidConstraint(LiquidLiteralBool(True)):
            result = True
        case Implication(pred=LiquidLiteralBool(False)):
            result = True
        case Conjunction(left, right):
            result = _trivial_constraint(left, memo) and _trivial_constraint(right, memo)
        case Implication(seq=seq) | UninterpretedFunctionDeclaration(seq=seq) | ReflectedFunctionDeclaration(seq=seq):
            result = _trivial_constraint(seq, memo)
        case _:
            result = False
    memo[id(c)] = (c, result)
    return result


def flatten(
    c: Constraint,
    ctx: SMTContext | None = None,
    _trivial_memo: dict[int, tuple[Constraint, bool]] | None = None,
    _bound_names: set[str] | None = None,
    _proved: dict[str, bool] | None = None,
    _rename_occurrences: _RenameOccurrences | None = None,
) -> Generator[CanonicConstraint]:
    """Flattens a constraint into a list of SMT-valid constraints."""
    if ctx is None:
        ctx = SMTContext(["Top"], {}, {}, [], {})
    if _trivial_memo is None:
        _trivial_memo = {}
    if _bound_names is None:
        _bound_names = set(ctx.variables) | set(ctx.functions)
    if _rename_occurrences is None:
        _rename_occurrences = _RenameOccurrences()
    if _trivial_constraint(c, _trivial_memo):
        return
    match c:
        case LiquidConstraint(expr):
            proof_key = None
            if _proved is not None:
                proof_key = _clause_proof_key(CanonicConstraint(ctx, expr)) + repr(
                    tuple(ctx.reflected_functions.items())
                )
                if proof_key in _proved:
                    return
            specializations: dict[tuple[str, tuple[str, ...]], str] = {}
            nfunctions = ctx.functions
            nref = ctx.reflected_functions
            sprem: list[LiquidTerm] = []
            # Each declared function applied here contributes its return-refinement
            # contract as an extra hypothesis, so postconditions of native/
            # uninterpreted helpers reach the obligation that mentions them (#378).
            premises_in = ctx.premises + _refined_return_contracts(expr, ctx)
            for p in premises_in:
                sp, nfunctions, nref = _specialize_liquid_term(p, nfunctions, ctx.variables, nref, specializations)
                sprem.append(sp)
            sexpr, nfunctions, nref = _specialize_liquid_term(expr, nfunctions, ctx.variables, nref, specializations)
            from aeon.verification.reflection import needs_guarded_evaluation, evaluate_reflections

            if needs_guarded_evaluation(nref):
                out_ctx = SMTContext(ctx.sorts, nfunctions, ctx.variables, sprem, nref)
                out_ctx = evaluate_reflections(out_ctx, sexpr, specializations)
                clause = CanonicConstraint(out_ctx, sexpr)
            else:
                premise = [ple_unfold_fixpoint(p, nref) for p in sprem]
                out_ctx = SMTContext(ctx.sorts, nfunctions, ctx.variables, premise, nref)
                clause = CanonicConstraint(out_ctx, ple_unfold_fixpoint(sexpr, nref))
            clause.proof_key = proof_key
            yield clause
        case Conjunction(c1, c2):
            yield from flatten(c1, ctx, _trivial_memo, _bound_names, _proved, _rename_occurrences)
            yield from flatten(c2, ctx, _trivial_memo, _bound_names, _proved, _rename_occurrences)
        case Implication(oname, base, pred, seq):
            # Bound core names already carry unique IDs. Alpha-rename only
            # when this scope would shadow an existing symbol or reuse a
            # sibling's binder (translation memos span sibling obligations);
            # renaming the entire remaining spine at every binder is quadratic.
            name = oname
            if str(oname) in _bound_names or str(oname) in ctx.variables or str(oname) in ctx.functions:
                name = Name(oname.name, fresh_counter.fresh())
                while str(name) in _bound_names or str(name) in ctx.variables or str(name) in ctx.functions:
                    name = Name(oname.name, fresh_counter.fresh())
                pred = substitution_in_liquid(pred, LiquidVar(name), oname)
                seq = rename_constraint(seq, oname, name, _rename_occurrences)
            _bound_names.add(str(name))
            # Lower nested variables too: a binder of ``List a`` must use
            # the same monomorphic carrier as a measure specialised at a.
            # Leaving the inner TypeVar intact breaks both specialisation and
            # constructor equations for polymorphic matches.
            assert isinstance(base, (TypeVar, TypeConstructor)), f"{base} is not a base type"
            lowered_base = lower_constraint_type(base)
            assert isinstance(lowered_base, TypeConstructor)
            yield from flatten(
                seq,
                ctx.with_var(name, lowered_base).with_premise(pred),
                _trivial_memo,
                _bound_names,
                _proved,
                _rename_occurrences,
            )
        case UninterpretedFunctionDeclaration(name, ty, seq):
            assert isinstance(c, UninterpretedFunctionDeclaration)
            nctx = _ctx_with_curried_formals(ctx, ty)
            yield from flatten(
                seq, nctx.with_function(name, ty), _trivial_memo, _bound_names, _proved, _rename_occurrences
            )
        case ReflectedFunctionDeclaration(name, ty, params, body, seq):
            nctx = (
                _ctx_with_curried_formals(ctx, ty).with_function(name, ty).with_reflected_function(name, params, body)
            )
            yield from flatten(seq, nctx, _trivial_memo, _bound_names, _proved, _rename_occurrences)
        case _:
            assert False, f"Cannot flatten {c}."


_smt_valid_cache = SessionMapping(lambda: current_session().state(VerificationState).validity)
_smt_status_cache = SessionMapping(lambda: current_session().state(VerificationState).statuses)


def smt_valid(constraint: Constraint) -> bool:
    """Check validity and publish opt-in evidence without changing acceptance."""
    from aeon.verification.trace import VerificationResult, record_verification

    key = alpha_key(constraint)
    cached = key in _smt_valid_cache
    try:
        valid = _smt_valid(constraint, key)
    except Z3Exception as exc:
        current_session().state(VerificationState).inconclusive_queries += 1
        record_verification(VerificationResult(constraint, "unsupported", str(exc)))
        raise
    status, reason = _smt_status_cache.get(key, ("valid" if valid else "invalid", None))
    if status in ("unknown", "unsupported"):
        current_session().state(VerificationState).inconclusive_queries += 1
    record_verification(VerificationResult(constraint, status, reason, cached))
    return valid


def _smt_valid(constraint: Constraint, key: str) -> bool:
    """Verifies if a constraint is true using Z3."""
    s = current_session().state(VerificationState).get_solver()
    cached = _smt_valid_cache.get(key)
    if cached is not None:
        return cached

    # One memo per solve: the constraints produced by `flatten` share their
    # accumulated premise subterms (same objects), so translating them once and
    # reusing the Z3 ASTs across conjuncts removes the dominant re-translation
    # cost. Scoped here (not module-global) so it never spans solves with
    # different alpha-renamed namespaces, and discarded when this call returns.
    translate_memo: dict[int, tuple[LiquidTerm, Any]] = {}
    n = 0
    proved = current_session().state(VerificationState).proved_clauses
    for c in flatten(constraint, _proved=proved):
        n += 1
        clause_key = c.proof_key
        assert clause_key is not None
        # These clauses have no shared assertions. Discard internal search
        # state too: push/pop alone can make later recursive-measure queries
        # time out even when the same formula solves quickly in isolation.
        s.reset()
        s.push()

        # Monomorphic, uncurried function declarations need no separate
        # emission step here: each CanonicConstraint carries its own
        # `functions` (including the monomorphised twins minted by
        # `_specialize_liquid_term`), and `translate` -> `mk_funs` uncurries
        # them into Z3 `Function`s while building this constraint's formula.
        # Z3 declares a function symbol implicitly wherever it appears in the
        # asserted formula, and the push/pop here scopes each constraint, so
        # the declarations are re-emitted per constraint by construction.
        try:
            try:
                smt_c = translate(c, translate_memo)
            except ZeroDivisionError:
                # A constant division/modulo by zero (e.g. ``-2 / 0``) is
                # undefined: it crashes at runtime and Z3 leaves it
                # unconstrained. *Skipping* the obligation silently *assumed* it
                # valid -- unsound, and it let absurd refinements through (any
                # spec was "satisfied" by a literal ``/ 0``). An obligation we
                # cannot even define is not proven, so report it invalid.
                _smt_valid_cache[key] = False
                _bound(_smt_valid_cache)
                _smt_status_cache[key] = ("unsupported", "Undefined constant division or modulo by zero")
                _bound(_smt_status_cache)
                return False
            if smt_c is False:
                proved[clause_key] = True
                _bound(proved)
                continue
            s.add(smt_c)
            result = s.check()
            if result == sat:
                _smt_valid_cache[key] = False
                _bound(_smt_valid_cache)
                _smt_status_cache[key] = ("invalid", None)
                _bound(_smt_status_cache)
                return False
            elif result == unknown:
                _smt_valid_cache[key] = False
                _bound(_smt_valid_cache)
                _smt_status_cache[key] = ("unknown", s.reason_unknown())
                _bound(_smt_status_cache)
                return False
            proved[clause_key] = True
            _bound(proved)
        finally:
            # Always balance the matching ``push`` -- ``s`` is session-owned
            # solver, so an early ``return``/``continue`` that skipped the pop
            # would leak scope state into later constraints and queries.
            s.pop()

    _smt_valid_cache[key] = True
    _bound(_smt_valid_cache)
    _smt_status_cache[key] = ("valid", None)
    _bound(_smt_status_cache)
    return True


def _clause_proof_key(clause: CanonicConstraint) -> str:
    """Reuse proved obligations when another definition in a program changes.

    Include the complete reflected premises, referenced function signatures,
    and variable sorts. Only fresh binder numbers are normalized; changed
    definitions or assumptions must produce a different key.
    """
    names = {str(n): n for term in (clause.premise, clause.conclusion) for n in liquid_free_vars(term)}
    pending = list(names)
    while pending:
        name = pending.pop()
        referenced_type = clause.functions.get(name) or clause.variables.get(name)
        if referenced_type is not None:
            for free in type_free_term_vars(referenced_type):
                if str(free) not in names:
                    names[str(free)] = free
                    pending.append(str(free))
    constraint: Constraint = Conjunction(LiquidConstraint(clause.premise), LiquidConstraint(clause.conclusion))
    for name, ty in reversed(list(clause.variables.items())):
        if name in names:
            constraint = Implication(names[name], ty, LiquidLiteralBool(True), constraint)
    for name, function_type in reversed(list(clause.functions.items())):
        if name in names:
            constraint = UninterpretedFunctionDeclaration(names[name], function_type, constraint)
    return repr(clause.sorts) + alpha_key(constraint)


# Superscript digits encode binder ids in variable names (e.g. ``x¹¹``); strip
# them so a counterexample reads source-like.
_STRIP_SUPERSCRIPTS = str.maketrans("", "", "⁰¹²³⁴⁵⁶⁷⁸⁹")


def model_for_invalid(constraint: Constraint) -> list[tuple[str, str]] | None:
    """When ``constraint`` is *invalid*, return a witnessing counterexample as
    a list of ``(variable, value)`` pairs from Z3's model for the first
    falsifiable conjunct. Returns ``None`` if the constraint is actually valid
    or no concrete model is available (issue #439).

    Used only to enrich an already-emitted failure message, so re-solving here
    is off the hot path."""
    s = current_session().state(VerificationState).get_solver()
    translate_memo: dict[int, tuple[LiquidTerm, Any]] = {}
    for c in flatten(constraint):
        s.reset()
        s.push()
        try:
            try:
                smt_c = translate(c, translate_memo)
            except ZeroDivisionError:
                continue
            if smt_c is False:
                continue
            s.add(smt_c)
            if s.check() == sat:
                model = s.model()
                # Restrict to the VC's universally-quantified binders. Z3's model
                # also contains arity-0 datatype constructors and fresh witnesses
                # from other sorts still resident in the process-wide context
                # (``cons(…)``, ``gene(…)``, …); showing those drowns out ``x``/``n``.
                binder_names = set(c.variables.keys())
                binder_bases = {strip_binder_id(n) for n in binder_names}
                pairs: list[tuple[str, str]] = []
                for d in model.decls():
                    if d.arity() != 0:
                        continue
                    name = d.name()
                    base = strip_binder_id(name)
                    if name in binder_names or base in binder_bases:
                        pairs.append((name, str(model[d])))
                return pairs if pairs else None
        finally:
            s.pop()
    return None


def render_counterexample(constraint: Constraint, limit: int = 8) -> str | None:
    """Render the counterexample for an invalid ``constraint`` as a compact
    ``name = value, ...`` string (binder ids stripped), or ``None`` when no
    concrete witness is available."""
    pairs = model_for_invalid(constraint)
    if not pairs:
        return None
    shown = sorted((name.translate(_STRIP_SUPERSCRIPTS), value) for name, value in pairs)
    body = ", ".join(f"{name} = {value}" for name, value in shown[:limit])
    if len(shown) > limit:
        body += ", …"
    return body or None


def type_of_variable(variables: list[tuple[str, Any]], name: str) -> Any:
    for na, ref in reversed(variables):
        if na == name:
            return ref
    vars = ", ".join([x[0] for x in variables])
    logger.error(f"No variable {name} in the context: {vars}")
    assert False


sort_cache = SessionMapping(lambda: current_session().state(VerificationState).sorts)


def _build_unit_sort() -> tuple[SortRef, Any]:
    """Create the dedicated Unit sort and its single inhabitant.

    Modelled as a z3 datatype with one nullary constructor so the SMT
    solver knows the sort has exactly one value. This avoids the previous
    encoding that aliased ``Unit`` to ``Bool``-true (see issue #296), under
    which ``unit == True`` was accidentally satisfiable.
    """
    dt = Datatype("Unit")
    dt.declare("unit")
    sort = dt.create()
    return sort, sort.unit


_unit_sort_ref, _unit_value = _build_unit_sort()
sort_cache["Unit"] = _unit_sort_ref

# Caches for the SMT-context helpers. Within a single solve, `translate` is
# called repeatedly with constraints that share the same underlying SMTContext,
# so the `variables`, `functions`, and `sorts` collections are the same Python
# objects across many calls. We key by `id` because dict/list are not hashable;
# the cached dict is held strongly so the id cannot be reused while cached.
_mk_vars_cache = SessionMapping(lambda: current_session().state(VerificationState).variables)
_mk_funs_cache = SessionMapping(lambda: current_session().state(VerificationState).functions)
_function_symbol_cache = SessionMapping(lambda: current_session().state(VerificationState).function_symbols)
_mk_sorts_cache = SessionMapping(lambda: current_session().state(VerificationState).sort_sets)
_CacheKey = TypingTypeVar("_CacheKey")
_CacheValue = TypingTypeVar("_CacheValue")


def _bound(cache: MutableMapping[_CacheKey, _CacheValue], limit: int | None = None) -> None:
    if limit is None:
        limit = current_session().options.cache_limit
    if len(cache) > limit:
        # Drop ~10% oldest entries (insertion order in CPython dicts).
        drop = max(1, limit // 10)
        for k in list(cache.keys())[:drop]:
            del cache[k]


def mk_vars(variables: dict[str, TypeConstructor], sorts: dict[str, SortRef]) -> dict[str, Any]:
    key = id(variables)
    hit = _mk_vars_cache.get(key)
    if hit is not None and hit[0] is variables:
        return hit[1]
    result = {name: make_variable(name, base) for name, base in variables.items()}
    _mk_vars_cache[key] = (variables, result)
    _bound(_mk_vars_cache)
    return result


def get_sort(base: Type) -> SortRef:
    match base:
        case Top() | TypeConstructor(Name("Top", _)):
            return IntSort()
        case TypeConstructor(Name("Unit", _)):
            return _unit_sort_ref
        case TypeConstructor(Name("Int", _)):
            return IntSort()
        case TypeConstructor(Name("Bool", _)):
            return BoolSort()
        case TypeConstructor(Name("Float", _)):
            return RealSort()
        case TypeConstructor(Name("String", _)):
            return StringSort()
        case TypeConstructor(Name("Set", _), _):
            kind = set_element(base)
            element = t_int if kind is None or kind[0] == "z3" else kind[1]
            if kind is None or kind[0] == "z3":
                carrier = element if isinstance(element, TypeConstructor) else t_int
                return SetSort(get_sort(lower_constraint_type(carrier)))
            token = element.name.name if isinstance(element, (TypeConstructor, TypeVar)) else "elem"
            key = f"AeonSet_{token}"
            if key not in sort_cache:
                sort_cache[key] = DeclareSort(key)
            return sort_cache[key]
        case TypeConstructor(Name("Array", _), [element]):
            sname = _mangle_sort_name(base)
            if sname not in sort_cache:
                sort_cache[sname] = SeqSort(get_sort(lower_constraint_type(element)))
            return sort_cache[sname]
        case TypeConstructor(name, args):
            sname = _mangle_sort_name(base) if args else str(name)
            from aeon.core.types import TypeVar as _TV
            from aeon.verification.smt_datatypes import _inductive_sort_name
            from z3 import DatatypeSortRef as _DTSort

            # Open polymorphic instantiations (``List a``) stay opaque — Z3
            # datatypes are monomorphic (``List_Int``). Building a datatype
            # here would call ``get_sort`` on a ``TypeVar``.
            has_type_var = any(isinstance(a if not isinstance(a, RefinedType) else a.type, _TV) for a in args)

            def _try_datatype() -> SortRef | None:
                if has_type_var or not sname[:1].isupper():
                    return None
                if not is_registered_inductive(name.name):
                    return None
                info = try_build_inductive_sort(base, get_sort, _mangle_sort_name)
                if info is None:
                    return None
                sort_cache[sname] = info.sort
                # Also cache under the id-free inductive name so binders
                # with different ``Name`` ids share the datatype.
                logical = _inductive_sort_name(name.name, list(args), _mangle_sort_name)
                sort_cache[logical] = info.sort
                return info.sort

            if sname in sort_cache:
                cached = sort_cache[sname]
                # Upgrade a stale opaque ``DeclareSort`` once the inductive is
                # registered (cross-test / mid-pipeline cache hits otherwise
                # mix Datatype constructors with DeclareSort variables → Z3
                # ``sort mismatch`` on ``==``).
                if not isinstance(cached, _DTSort):
                    upgraded = _try_datatype()
                    if upgraded is not None:
                        return upgraded
                return cached
            if has_type_var:
                if sname[:1].isupper():
                    sort_cache[sname] = DeclareSort(sname)
                    return sort_cache[sname]
                return IntSort()
            # LiquidHaskell-style exact data constructors: registered inductives
            # become monomorphic Z3 Datatypes (``List Int`` → ``List_Int`` with
            # ``nil``/``cons``), not opaque ``DeclareSort``s.
            if sname[:1].isupper():
                dt = _try_datatype()
                if dt is not None:
                    return dt
                sort_cache[sname] = DeclareSort(sname)
                return sort_cache[sname]
            return IntSort()
        case TypeVar(name):
            assert False, f"TypeVar {name} should not be used in SMT solver."
        case _:
            raise Exception(f"SMT sort of {base} not implemented.")


def clear_smt_caches() -> None:
    """Drop sort / helper / validity caches (e.g. between tests that re-register inductives)."""
    state = current_session().state(VerificationState)
    state.array_literals.clear()
    state.array_elements.clear()
    state.array_reads.clear()
    state.reflected_calls.clear()
    state.proved_clauses.clear()
    state.generation += 1
    keep_unit = sort_cache.get("Unit", _unit_sort_ref)
    sort_cache.clear()
    sort_cache["Unit"] = keep_unit
    _mk_vars_cache.clear()
    _mk_funs_cache.clear()
    _function_symbol_cache.clear()
    _mk_sorts_cache.clear()
    _smt_valid_cache.clear()
    _ple_cache.clear()
    _smt_status_cache.clear()
    clear_datatype_cache()


def unrefine_type(base: Type):
    """Removes refinements from type."""
    match base:
        case RefinedType(_, ty, _):
            return ty
        case AbstractionType(name, aty, rty):
            return AbstractionType(name, unrefine_type(aty), unrefine_type(rty))
        case TypePolymorphism(name, kind, body):
            return TypePolymorphism(name, kind, unrefine_type(body))
        case TypeConstructor(name, args):
            return TypeConstructor(name, [unrefine_type(a) for a in args], refinements=base.refinements)

        case _:
            return base


class UncurryError(Exception):
    """A function type's shape couldn't be flattened into ``([sort], sort)``.

    Raised by :func:`uncurry` when an argument or return position holds a
    type the SMT layer doesn't know how to project onto a Z3 sort.
    ``mk_funs`` catches this specifically so it can skip the polymorphic
    template (the per-call-site monomorphised twin always succeeds).
    """


def uncurry(base: AbstractionType) -> tuple[list[TypeConstructor], TypeConstructor]:
    current: Type = unrefine_type(base)
    inputs = []
    vars_to_remove = []

    while isinstance(current, TypePolymorphism):
        vars_to_remove.append(current.name)
        current = current.body

    while isinstance(current, AbstractionType):
        match current.var_type:
            case TypeConstructor(_, _):
                # Preserve parametric type-constructor args; ``get_sort``
                # mangles them into a per-instantiation Z3 sort.
                inputs.append(current.var_type)
            case Top():
                inputs.append(t_unit)
            case TypeVar(name):
                if name in vars_to_remove:
                    inputs.append(t_int)
                else:
                    inputs.append(TypeConstructor(name))
            case AbstractionType(_, _, _) | TypePolymorphism(_, _, _) | RefinementPolymorphism(_, _, _):
                inputs.append(t_int)
            case _:
                raise UncurryError(f"Unknown SMT type {current.var_type} in {base}.")
        current = current.type

    if isinstance(current, Top):
        current = t_unit
    if isinstance(current, TypeVar):
        # A polymorphic return that wasn't specialised — represent it as
        # an opaque sort named after the type variable.
        current = TypeConstructor(current.name)
    if not isinstance(current, TypeConstructor):
        raise UncurryError(f"Unknown SMT return type {current} in {base}.")
    return (inputs, current)


def make_variable(name: str, base: TypeConstructor | AbstractionType | Top) -> Any:
    # Nullary inductive constructors (``Pizza_pepperoni⁷``) must denote the
    # reflected Z3 datatype constructor, not a fresh free constant of the same
    # sort — otherwise constructor inequalities rely on ``Distinct``, which we
    # skip for exact-data-cons inductives (ADT theory already makes the *real*
    # constructors distinct).
    if isinstance(base, TypeConstructor):
        expected = get_sort(base)
        ctor = lookup_constructor(strip_binder_id(name), str(expected))
        if ctor is not None and not callable(ctor) and ctor.sort() == expected:
            # Nullary Z3 constructors are constants (not FuncDecls). A local
            # binding can shadow one with a different type, such as the Unit
            # bindings used to exclude constructors from synthesis grammars.
            return ctor
    match base:
        case Top():
            return Int(name)
        case TypeConstructor(Name("Unit", _)):
            return Const(name, _unit_sort_ref)
        case TypeConstructor(Name("Int", _)):
            return Int(name)
        case TypeConstructor(Name("Bool", _)):
            return Bool(name)
        case TypeConstructor(Name("Float", _), _):
            return Real(name)
        case TypeConstructor(Name("String", _)):
            return String(name)
        case TypeConstructor(Name("Set", _), _):
            return Const(name, get_sort(base))
        case TypeConstructor(Name("Top", _)):
            return Int(name)
        case TypeConstructor(_, _):
            return Const(name, get_sort(base))
        case TypeVar(_):
            return Int(name)
        case AbstractionType(_, _, _):
            if name in base_functions:
                return base_functions[name]
            else:
                input_types, output_type = uncurry(base)
                args = [get_sort(x) for x in input_types] + [get_sort(output_type)]
                return Function(name, *args)
        case _:
            assert False, f"No var: {name}, with base {base}."


def _coerce_numeric(a: Any) -> Any:
    """Lift a Python numeric literal into the matching Z3 value so that an
    operation on it uses Z3 semantics rather than Python's. Z3 expressions (and
    anything non-numeric) pass through unchanged. ``bool`` is checked first
    since it is a subclass of ``int``."""
    if isinstance(a, bool):
        return a
    if isinstance(a, int):
        return IntVal(a)
    if isinstance(a, float):
        return RealVal(a)
    return a


def _coerce_z3_arg(a: Any) -> Any:
    """Ensure a translated liquid arg has a Z3 ``.sort()`` for measure rebinding."""
    if callable(getattr(a, "sort", None)):
        return a
    return _coerce_numeric(a)


def translate_liq(t: LiquidTerm, variables: dict[str, Any], memo: dict[int, tuple[LiquidTerm, Any]] | None = None):
    """Translate a ``LiquidTerm`` into a Z3 expression.

    ``memo`` (optional) caches already-translated subterms by object identity
    so a shared subtree is translated once. A single ``smt_valid`` run flattens
    one constraint into many ``CanonicConstraint``s that share an *accumulated
    premise* (the same ``h_i == e_i`` term objects recur in every conjunct), so
    without memoization those affine premises are re-walked once per conjunct —
    the dominant cost on large obligations (e.g. the NN robustness queries in
    ``examples/nn/mnist``).

    Soundness of reusing a cached AST across the conjuncts of one solve: every
    binder is alpha-renamed to a globally fresh name (so a name has a single
    sort throughout the run) and Z3 hash-conses constants/functions by
    name+sort, so a given term object always denotes the same Z3 AST regardless
    of which constraint's ``variables`` dict is in hand. The cache also keeps a
    strong reference to each key term (``hit[0] is t`` guards against ``id``
    recycling), and it is scoped to one ``smt_valid`` call. Without ``memo``
    (external callers) behaviour is identical to before.
    """
    if memo is None:
        return _translate_liq(t, variables, None)
    tid = id(t)
    hit = memo.get(tid)
    if hit is not None and hit[0] is t:
        return hit[1]
    result = _translate_liq(t, variables, memo)
    memo[tid] = (t, result)
    return result


def _translate_at_sort(t: LiquidTerm, expected: SortRef, variables: dict[str, Any], memo):
    """Instantiate constructor occurrences at the consuming expression's sort.

    In particular, one polymorphic nil symbol can occur at List Int and List
    Bool in the same VC. Never cache this context-dependent translation by
    term identity alone.
    """
    from z3 import is_func_decl

    name = t.name if isinstance(t, LiquidVar) else t.fun if isinstance(t, LiquidApp) else None
    if name is not None:
        ctor = lookup_constructor(str(name), str(expected))
        if ctor is not None:
            if is_func_decl(ctor) and isinstance(t, LiquidApp) and ctor.range() == expected:
                args = [_translate_at_sort(arg, ctor.domain(i), variables, memo) for i, arg in enumerate(t.args)]
                # Mutually recursive sorts may still use opaque forward fields.
                # Let the ordinary application path handle that representation.
                if all(not hasattr(arg, "sort") or arg.sort() == ctor.domain(i) for i, arg in enumerate(args)):
                    return ctor(*args)
            if not is_func_decl(ctor) and isinstance(t, LiquidVar) and ctor.sort() == expected:
                return ctor
    return translate_liq(t, variables, memo)


def _translate_liq(t: LiquidTerm, variables: dict[str, Any], memo: dict[int, tuple[LiquidTerm, Any]] | None):
    match t:
        case LiquidLiteralBool(b):
            return b
        case LiquidLiteralInt(i):
            return i
        case LiquidLiteralFloat(f):
            return f
        case LiquidLiteralString(s):
            # Z3 auto-casts Python int/bool/float into its sorts when a literal
            # appears as an argument, but Python `str` does not auto-cast to
            # Z3's String sort, so convert explicitly.
            return StringVal(s)
        case LiquidLiteralUnit():
            # The single inhabitant of the dedicated Unit datatype.
            return _unit_value
        case LiquidVar(name):
            sname = str(name)
            if sname in variables:
                return variables[sname]
            base = strip_binder_id(sname)
            if base in variables:
                return variables[base]
            if sname in base_functions:
                return base_functions[sname]
            if base in base_functions:
                return base_functions[base]
            # Exact data constructors reflected as Z3 datatype constructors
            # (``List_nil``, ``List_cons``, …) — see smt_datatypes.py.
            ctor = lookup_constructor(base)
            if ctor is not None:
                return ctor
            raise KeyError(f"Variable {sname} not found in SMT context")
        case LiquidHornApplication(name, args):
            assert False, "LiquidHornApplication should not get to SMT solver!"
        case LiquidApp(fun_name, args):
            from aeon.core.reflection import datatype_operation
            from aeon.verification.constructor_registry import get_constructor_groups, get_constructor_order

            if (operation := datatype_operation(fun_name)) is not None:
                kind, ctor, index = operation
                argument = translate_liq(args[0], variables, memo)
                datatype = next(t for t, cs in get_constructor_groups().items() if ctor in cs)
                constructor_index = (get_constructor_order(datatype) or []).index(ctor)
                sort = argument.sort()
                function = (
                    sort.recognizer(constructor_index) if kind == "$is" else sort.accessor(constructor_index, index)
                )
                return function(argument)
            if fun_name.name == "Set_mem" and len(args) == 2:
                element = translate_liq(args[0], variables, memo)
                container = translate_liq(args[1], variables, memo)
                if _is_z3_set(container):
                    return IsMember(element, container)
                return _abstract_member(element, container)
            if fun_name.name in {"==", "!="} and len(args) == 2:
                # Prefer the non-constructor side as the source of a concrete
                # sort; the other side may be a polymorphic nullary constructor.
                lhs, rhs = args
                lname = lhs.name if isinstance(lhs, LiquidVar) else lhs.fun if isinstance(lhs, LiquidApp) else None
                rname = rhs.name if isinstance(rhs, LiquidVar) else rhs.fun if isinstance(rhs, LiquidApp) else None
                if (
                    lname is not None
                    and lookup_constructor(str(lname)) is not None
                    and not (rname is not None and lookup_constructor(str(rname)) is not None)
                ):
                    right = translate_liq(rhs, variables, memo)
                    left = (
                        _translate_at_sort(lhs, right.sort(), variables, memo)
                        if hasattr(right, "sort")
                        else translate_liq(lhs, variables, memo)
                    )
                else:
                    left = translate_liq(lhs, variables, memo)
                    right = (
                        _translate_at_sort(rhs, left.sort(), variables, memo)
                        if hasattr(left, "sort")
                        else translate_liq(rhs, variables, memo)
                    )
                return left == right if fun_name.name == "==" else left != right
            # Resolve a measure at the actual argument sort, including
            # specialised twins. A measure from another instantiation must
            # never replace an uninterpreted symbol over an opaque carrier.
            raw_fun = str(fun_name)
            ctor = lookup_constructor(fun_name.name)
            if ctor is None:
                ctor = lookup_constructor(raw_fun)
            measure = None
            if ctor is None and args and lookup_measure(raw_fun) is not None:
                argument = translate_liq(args[0], variables, memo)
                if hasattr(argument, "sort"):
                    proposed = lookup_measure(raw_fun, str(argument.sort()))
                    if proposed is not None and proposed.domain(0) == argument.sort():
                        measure = proposed
            if ctor is not None:
                fun = ctor
            elif measure is not None:
                fun = measure
            elif fun_name.id == 0 and fun_name.name in _array_functions:
                fun = _array_functions[fun_name.name]
            else:
                fun = base_functions.get(fun_name.name)
                if fun is None:
                    encodings = current_session().state(VerificationState).predicate_encodings
                    fun = encodings.get(fun_name.name, variables.get(str(fun_name)))
                if fun is None:
                    fun = variables.get(strip_binder_id(str(fun_name)))
                if fun is None:
                    fun = variables.get(constructor_logical_name(str(fun_name)))
            assert fun is not None, f"Function {fun_name} not found in SMT context"
            from z3 import is_func_decl

            args = [
                _translate_at_sort(a, fun.domain(i), variables, memo)
                if is_func_decl(fun) and i < fun.arity()
                else translate_liq(a, variables, memo)
                for i, a in enumerate(args)
            ]
            if fun_name.name in ("/", "%"):
                # Evaluate division and modulo with Z3 numeric semantics, not
                # Python's. On two Python int literals, Python's ``/`` is *float*
                # division (so ``6 / 2`` is ``3.0`` -- an unsound mismatch with
                # the Int type) and raises ``ZeroDivisionError`` on a zero
                # divisor (which used to silently drop the obligation, letting
                # absurd refinements through). Coercing the operands into Z3
                # makes ``/`` and ``%`` total integer operations, and division
                # by zero a fixed-but-unconstrained Z3 term that no refinement
                # can exploit.
                args = [_coerce_numeric(a) for a in args]
            try:
                return fun(*args)
            except (Z3Exception, AttributeError, TypeError) as e:
                # Measures / uninterpreted functions over ``List a`` may still be
                # registered at an opaque or wrongly-specialised domain while
                # constructors are now exact ``List_Int`` datatypes. Rebuild a
                # domain-matching Z3 function so ``llen nil`` discharges (LH
                # monomorphic measures). Never do this for RecFunction measures:
                # a fresh unconstrained twin of the same name vacates path facts
                # and accepts false match branches. Z3 may raise ``Z3Exception``
                # *or* ``AttributeError`` (``is_int`` on a DatatypeSortRef) here.
                if is_measure_recfunction(fun):
                    raise e
                coerced = [_coerce_z3_arg(a) for a in args]
                if coerced and all(callable(getattr(a, "sort", None)) for a in coerced):
                    try:
                        from z3 import is_func_decl, Function as Z3Function

                        if is_func_decl(fun):
                            domains = [a.sort() for a in coerced]
                            rng = fun.range()
                            patched = Z3Function(str(fun), *domains, rng)
                            return patched(*coerced)
                    except (Z3Exception, AttributeError, TypeError):
                        pass
                raise e
        case _:
            assert False, f"Cannot translate {t}."


def mk_sorts(sorts: list[str]) -> dict[str, SortRef]:
    key = tuple(sorts)
    hit = _mk_sorts_cache.get(key)
    if hit is not None:
        return hit
    result = {name: get_sort(TypeConstructor(Name(name, 0))) for name in sorts}
    _mk_sorts_cache[key] = result
    _bound(_mk_sorts_cache)
    return result


def mk_funs(functions: dict[str, AbstractionType], sorts: dict[str, SortRef]) -> dict[str, Any]:
    key = id(functions)
    hit = _mk_funs_cache.get(key)
    if hit is not None and hit[0] is functions:
        return hit[1]
    funs = {}
    for name, ty in functions.items():
        base_name = strip_binder_id(name)
        logical = constructor_logical_name(name)
        is_spec_twin = "__spec__" in base_name or "__spec__" in name
        # Prefer the reflected datatype constructor over a free uninterpreted
        # function of the same name (LH exact-data-cons).
        ctor = lookup_constructor(base_name)
        if ctor is not None and not is_spec_twin:
            funs[name] = ctor
            funs.setdefault(base_name, ctor)
            continue
        # Prefer LH RecFunction measures (``List_size``) over uninterpreted
        # Function symbols of the same name — but not for ``__spec__`` twins,
        # which target opaque polymorphic sorts rather than ``List_Int``.
        measure = lookup_measure(logical)
        if measure is not None and not is_spec_twin:
            funs[name] = measure
            funs.setdefault(base_name, measure)
            funs.setdefault(logical, measure)
            continue
        symbol_key = (name, id(ty), id(sorts))
        symbol = _function_symbol_cache.get(symbol_key)
        if symbol is not None and symbol[0] is ty and symbol[1] is sorts:
            funs[name] = symbol[2]
            continue
        try:
            input_types, output_type = uncurry(ty)
        except UncurryError:
            # The polymorphic template can't be projected onto Z3 sorts.
            # ``_specialize_liquid_term`` emits a monomorphised twin per
            # call site that ``uncurry`` *can* process; that twin gets
            # picked up the next time this loop runs.
            continue
        # Force inductive result/arg sorts to materialise their Datatypes so
        # constructors (and measures) are registered before liquid translation.
        for t in list(input_types) + [output_type]:
            get_sort(t)
        ctor = lookup_constructor(base_name)
        if ctor is not None and not is_spec_twin:
            funs[name] = ctor
            funs.setdefault(base_name, ctor)
            continue
        measure = lookup_measure(logical)
        if measure is not None and not is_spec_twin:
            funs[name] = measure
            funs.setdefault(base_name, measure)
            funs.setdefault(logical, measure)
            continue
        args = [sorts.get(str(x), get_sort(x)) for x in input_types] + [
            sorts.get(str(output_type), get_sort(output_type))
        ]
        funs[name] = Function(name, *args)
        _function_symbol_cache[symbol_key] = (ty, sorts, funs[name])
        _bound(_function_symbol_cache)
    _mk_funs_cache[key] = (functions, funs)
    _bound(_mk_funs_cache)
    return funs


def _constructor_distinctness(variables: dict[str, Any]) -> list[BoolRef]:
    """Generate Distinct(...) assertions for *opaque* constructor constants.

    Inductives reflected as Z3 Datatypes already enjoy constructor
    distinctness / injectivity from the datatype theory, so their symbols are
    skipped here (and are functions/constants of a different shape anyway).
    """
    from aeon.verification.constructor_registry import get_constructor_groups

    # Build reverse lookup: base name (no ID suffix) -> SMT variable
    # Variable keys include superscript IDs (e.g. "Pizza_margherita⁷"),
    # but the registry stores plain names (e.g. "Pizza_margherita").
    base_to_var: dict[str, Any] = {}
    for key, val in variables.items():
        # Strip any trailing superscript digits (Unicode superscripts ⁰-⁹)
        base = key.rstrip("⁰¹²³⁴⁵⁶⁷⁸⁹")
        base_to_var[base] = val

    assertions: list[BoolRef] = []
    for _type_name, ctor_names in get_constructor_groups().items():
        present = [base_to_var[n] for n in ctor_names if n in base_to_var and not is_datatype_constructor_name(n)]
        if len(present) >= 2:
            assertions.append(Distinct(*present))
    return assertions


def _is_z3_set(value: Any) -> bool:
    if not is_expr(value):
        return False
    try:
        return bool(is_array_sort(value)) and str(value.sort().range()) == "Bool"
    except Z3Exception:
        return False


_abstract_members: dict[tuple[str, str], Any] = {}


def _abstract_member(element: Any, container: Any) -> Any:
    """Membership in a macro-expanded set is an uninterpreted predicate."""
    key = (str(element.sort()), str(container.sort()))
    function = _abstract_members.get(key)
    if function is None:
        token = f"{key[0]}_{key[1]}".replace(" ", "_")
        function = Function(f"AeonSetMem_{token}", element.sort(), container.sort(), BoolSort())
        _abstract_members[key] = function
    return function(element, container)


def translate(
    c: CanonicConstraint,
    memo: dict[int, tuple[LiquidTerm, Any]] | None = None,
) -> BoolRef | bool:
    premise, conclusion, extra_vars = expand_abstract_sets(c.premise, c.conclusion, c.variables, c.functions)
    # P => true is valid independently of P. Avoid materialising every sort
    # and function in a large program for these ubiquitous typing tautologies.
    if isinstance(conclusion, LiquidLiteralBool) and conclusion.value:
        return False
    if isinstance(premise, LiquidLiteralBool) and not premise.value:
        return False
    sorts = mk_sorts(c.sorts)
    # Uninterpreted declarations have no effect until referenced. A weakening
    # query typically mentions a handful of functions, not every imported
    # library symbol. Keep all premises, but materialise only their symbols.
    referenced: set[str] = set()
    pending = [premise, conclusion]
    seen_terms: set[int] = set()
    while pending:
        term = pending.pop()
        if id(term) in seen_terms:
            continue
        seen_terms.add(id(term))
        if isinstance(term, LiquidApp):
            referenced.add(str(term.fun))
            pending.extend(term.args)
        elif isinstance(term, LiquidVar):
            referenced.add(str(term.name))
    used_functions = {name: ty for name, ty in c.functions.items() if name in referenced}
    used_variables = {name: ty for name, ty in c.variables.items() if name in referenced}
    for name, ty in extra_vars.items():
        if name in referenced:
            used_variables[name] = ty
    # Materialise inductive Datatypes for types mentioned in the VC so
    # constructors are registered before liquid translation (covers VCs that
    # mention ``List_nil`` without listing it under ``functions``).
    for _name, var_ty in used_variables.items():
        if isinstance(var_ty, TypeConstructor):
            get_sort(var_ty)
    for _name, fun_ty in list(used_functions.items()):
        try:
            ins, out = uncurry(fun_ty)
        except UncurryError:
            continue
        for t in list(ins) + [out]:
            get_sort(t)

    functions = mk_funs(used_functions, sorts)
    variables = mk_vars(used_variables, sorts)
    # LH exact-data-cons + measures: constructors and RecFunction measures win
    # over uninterpreted Functions of the same name.
    env = variables | functions | constructors_for_env() | measures_for_env()
    e1 = translate_liq(premise, env, memo)
    e2 = translate_liq(conclusion, env, memo)
    if isinstance(e2, bool) and e2 is True:
        return False
    if isinstance(e1, bool) and isinstance(e2, bool):
        return e1 and not e2
    distinct = _constructor_distinctness(variables)
    premise = And(e1, *distinct) if distinct else e1
    return And(premise, Not(e2))
