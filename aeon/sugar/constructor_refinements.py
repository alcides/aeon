"""Validate constructor contracts before lowering constructors to trusted native tuples."""

from aeon.errors import ConstructorRefinementError
from aeon.sugar.ast_helpers import st_bool
from aeon.sugar.program import Definition, InductiveDecl, SApplication, SIf, SLiteral, SQualifiedVar, STerm, SVar
from aeon.sugar.stypes import SRefinedType, SType, STypeConstructor, STypeVar
from aeon.utils.name import Name, fresh_counter


def _prove(
    rhs: STerm,
    result: SRefinedType | None,
    decl: InductiveDecl,
    constructor: Definition,
    ranges: dict[tuple[str, str], SType],
) -> bool:
    """Check a residual fact or measure range without assuming its equation on the new value.

    Abstract each measure on a field by a fresh variable. Its declared range
    is the induction hypothesis. No facts about the result enter this query.
    """
    from aeon.core.substitutions import substitution_in_liquid
    from aeon.core.types import RefinedType, t_bool
    from aeon.elaboration.context import build_typing_context
    from aeon.prelude.prelude import typing_vars
    from aeon.sugar.lowering import LiquefactionException, liquefy, lower_to_core_context, type_to_core
    from aeon.typechecking.liquid import LiquidTypeCheckException, typecheck_liquid
    from aeon.verification.smt import smt_valid
    from aeon.verification.sub import implication_constraint
    from aeon.verification.vcs import Constraint, LiquidConstraint

    inputs: dict[Name, SType] = {}
    fields = dict(constructor.args)
    local_measures = {m.name for m in decl.measures}

    def abstract(term: STerm) -> STerm:
        match term:
            case SApplication(SQualifiedVar(owner, n), SVar(x)) if x in fields:
                key = (owner, n.name)
            case SApplication(SVar(n), SVar(x)) if x in fields and n in local_measures:
                key = (decl.name.name, n.name)
            case SApplication(fn, arg):
                return SApplication(abstract(fn), abstract(arg))
            case SIf(cond, yes, no):
                return SIf(abstract(cond), abstract(yes), abstract(no))
            case SVar(n) if n in fields:
                inputs[n] = fields[n]
                return term
            case SVar() | SLiteral():
                return term
            case _:
                raise LiquidTypeCheckException("Unsupported term in constructor obligation")
        if key not in ranges:
            raise LiquidTypeCheckException("Unknown measure")
        symbol = Name("field_measure", fresh_counter.fresh())
        inputs[symbol] = ranges[key]
        return SVar(symbol)

    try:
        value = liquefy(abstract(rhs))
        ctx = lower_to_core_context(build_typing_context(typing_vars))
        bindings = [(n, type_to_core(t)) for n, t in inputs.items()]
        for n, ty in bindings:
            if isinstance(ty, RefinedType) and typecheck_liquid(ctx, ty.refinement, (ty.name, ty.type)) != t_bool:
                return False
            ctx = ctx.with_var(n, ty)
        predicate = value
        if result is not None:
            if typecheck_liquid(ctx, value) != type_to_core(result.type):
                return False
            predicate = substitution_in_liquid(liquefy(result.refinement), value, result.name)
        if typecheck_liquid(ctx, predicate) != t_bool:
            return False
        goal: Constraint = LiquidConstraint(predicate)
        for n, ty in reversed(bindings):
            goal = implication_constraint(n, ty, goal)
        return smt_valid(goal)
    except (LiquidTypeCheckException, LiquefactionException):
        return False


def check_constructor_result(
    decl: InductiveDecl,
    constructor: Definition,
    structural: set[Name],
    recursive: set[Name],
    ranges: dict[tuple[str, str], SType],
) -> None:
    """Only introduce definitions of fresh measure values, never arbitrary facts.

    The generated native tuple has no checked body. Each equation must therefore
    determine a distinct observation of this result from already available data.
    """
    result = constructor.type
    base = result.type if isinstance(result, SRefinedType) else result
    error = ConstructorRefinementError(constructor.loc, f"{decl.name.name}.{constructor.name.name}")
    if not isinstance(base, (STypeVar, STypeConstructor)) or base.name.name != decl.name.name:
        raise error
    bounded = {m.name for m in decl.measures if isinstance(m.type, SRefinedType)}
    if not isinstance(result, SRefinedType):
        if bounded:
            raise error
        return
    binder = result.name
    measures = {m.name.name: m.name for m in decl.measures}
    canonical = {f"{decl.name.name}_{name}" for name in measures}
    fields = {n for n, _ in constructor.args}
    defined: dict[Name, STerm] = {}
    obligations: list[STerm] = []

    def measure(term: STerm) -> Name | None:
        match term:
            case SVar(n) if n == measures.get(n.name):
                return n
            case SQualifiedVar(owner, n) if owner == decl.name.name:
                return measures.get(n.name)
        return None

    def observation(term: STerm) -> Name | None:
        match term:
            case SApplication(fn, SVar(arg)) if arg == binder:
                return measure(fn)
        return None

    def independent(term: STerm) -> bool:
        # Recursive equations may inspect fields, never the result or a
        # reconstructed value of the same size.
        match term:
            case SLiteral():
                return True
            case SVar(n):
                return n != binder and measure(term) is None and n.name not in canonical
            case SQualifiedVar():
                return measure(term) is None
            case SApplication(fn, arg) if measure(fn) is not None:
                return isinstance(arg, SVar) and arg.name != binder and arg.name in fields
            case SApplication(fn, arg):
                return independent(fn) and independent(arg)
            case SIf(cond, yes, no):
                return independent(cond) and independent(yes) and independent(no)
        return False

    def expand(term: STerm) -> STerm:
        """Substitute the equations before checking additional claims, in any order."""
        key = observation(term)
        if key is not None and key in defined:
            return defined[key]
        match term:
            case SApplication(fn, arg):
                return SApplication(expand(fn), expand(arg))
            case SIf(cond, yes, no):
                return SIf(expand(cond), expand(yes), expand(no))
        return term

    def collect(term: STerm) -> bool:
        rhs: STerm = SLiteral(True, st_bool)
        match term:
            case SLiteral(True, _):
                return True
            case SApplication(SApplication(SVar(op), a), b) if op.name == "&&":
                return collect(a) and collect(b)
            case SApplication(SApplication(SVar(op), a), b) if op.name == "==":
                if observation(a) is None:
                    a, b = b, a
                key = observation(a)
                rhs = b
                if key is not None and not independent(b):
                    return False
            case SApplication(SApplication(SVar(op), SApplication(fn, SVar(x))), SLiteral(z, _)) if op.name == ">=":
                # A structural measure starts at zero and sums nonnegative
                # subtree sizes. List.cons records this fact about its tail.
                if type(z) is int and z == 0 and x in recursive and measure(fn) in structural:
                    return True
                key = None
            case SApplication(SVar(op), arg) if op.name == "!":
                key = observation(arg)
                rhs = SLiteral(False, st_bool)
            case _:
                key = observation(term)
        if key is None:
            obligations.append(term)
            return True
        if key in defined:
            return False
        target = ranges[decl.name.name, key.name]
        if isinstance(target, SRefinedType) and not _prove(rhs, target, decl, constructor, ranges):
            return False
        defined[key] = rhs
        return True

    if not collect(result.refinement) or not bounded.issubset(defined):
        raise error
    for fact in obligations:
        expanded = expand(fact)
        if not independent(expanded) or not _prove(expanded, None, decl, constructor, ranges):
            raise error
