"""Aeon error hierarchy (leaf package).

Compiler stages import from here instead of ``aeon.facade`` so the facade
can orchestrate without becoming a dependency of typechecking/elaboration.
``aeon.facade.api`` re-exports these names for backward compatibility.
"""

from dataclasses import dataclass, field
from pathlib import Path
from typing import Iterable, Literal

from aeon.core.liquid import LiquidTerm
from aeon.core.multiplicity import Multiplicity
from aeon.core.terms import Term
from aeon.core.types import Kinding
from aeon.core.types import Type
from aeon.sugar.program import ImportAe, STerm
from aeon.sugar.stypes import SType
from aeon.typechecking.context import TypingContext
from aeon.sugar.program import Decorator
from aeon.utils.location import FileLocation, Location, SynthesizedLocation
from aeon.utils.name import Name
from aeon.verification.vcs import Constraint


def _restore_error(cls, args, state):
    error = Exception.__new__(cls, *args)
    error.__dict__.update(state)
    return error


def _source_excerpt(loc: Location, source: str, filename: str) -> str | None:
    if not isinstance(loc, FileLocation) or loc.file != filename:
        return None
    lines = source.splitlines(keepends=True)
    (sl, sc), (el, ec) = loc.start, loc.end
    if not (1 <= sl <= el <= len(lines) and sc >= 1 and ec >= 1):
        return None
    selected = lines[sl - 1 : el]
    selected[-1] = selected[-1][: ec - 1]
    selected[0] = selected[0][sc - 1 :]
    return "".join(selected).strip() or None


def _diagnostic_expression(expr: STerm, excerpt: str | None) -> str:
    from aeon.utils.pprint import pretty_print_sterm

    expression = excerpt or pretty_print_sterm(expr, top_level=False)
    return expression if len(expression) <= 120 else expression[:117] + "..."


@dataclass
class TypeRequirement:
    type: SType
    source: STerm | None = None
    excerpt: str | None = field(default=None, repr=False)

    def attach_source(self, source: str, filename: str) -> None:
        if self.source is not None:
            self.excerpt = _source_excerpt(self.source.loc, source, filename)


@dataclass
class TypeConflictContext:
    requirements: tuple[TypeRequirement, TypeRequirement]
    parameter: str | None = None
    function: STerm | None = None
    function_excerpt: str | None = field(default=None, repr=False)

    def attach_source(self, source: str, filename: str) -> None:
        for requirement in self.requirements:
            requirement.attach_source(source, filename)
        if self.function is not None:
            self.function_excerpt = _source_excerpt(self.function.loc, source, filename)

    def render(self) -> str:
        from aeon.utils.pprint import pretty_print_stype

        types = [pretty_print_stype(requirement.type) for requirement in self.requirements]
        if self.parameter:
            function = (
                f" in `{_diagnostic_expression(self.function, self.function_excerpt)}`"
                if self.function is not None
                else ""
            )
            heading = f"Type parameter `{self.parameter}`{function} must be both {types[0]} and {types[1]}."
        else:
            heading = f"Conflicting type requirements: {types[0]} and {types[1]}."
        lines = [heading]
        for requirement, type_name in zip(self.requirements, types):
            loc = requirement.source.loc if requirement.source is not None else None
            if isinstance(loc, FileLocation) and loc.start[0] > 0 and requirement.source is not None:
                expression = _diagnostic_expression(requirement.source, requirement.excerpt)
                lines.append(
                    f"- {type_name} required by `{expression}` at {Path(loc.file).name}:{loc.start[0]}:{loc.start[1]}."
                )
            else:
                lines.append(f"- {type_name} required by the surrounding type constraints.")
        lines.append(
            "A type parameter must have one consistent type within an application. "
            "Check the argument types, type annotations, and explicit type arguments."
        )
        return "\n".join(lines)


class AeonError(Exception):
    def __str__(self) -> str: ...

    def position(self) -> Location: ...

    def __reduce__(self):
        # Dataclass errors are often constructed with keywords, leaving
        # Exception.args empty. Worker transport must restore their fields
        # without invoking the dataclass constructor with missing arguments.
        return _restore_error, (type(self), self.args, self.__dict__)


@dataclass
class ConstructorRefinementError(AeonError):
    loc: Location
    constructor: str

    def __str__(self) -> str:
        return (
            f"Unsafe result refinement on constructor {self.constructor}. "
            "Define each measure at most once and prove its declared range from the fields. "
            "Put restrictions on inputs in their field types."
        )

    def position(self) -> Location:
        return self.loc


class TypeClassError(AeonError):
    """Malformed class/instance declaration (unknown class, missing method, …)."""

    def __init__(self, message: str, loc: Location | None = None):
        super().__init__(message)
        self.message = message
        self.loc = loc if loc is not None else SynthesizedLocation("typeclass")

    def __str__(self) -> str:
        return self.message

    def position(self) -> Location:
        return self.loc


@dataclass
class TypeApplicationSyntaxError(AeonError):
    loc: Location

    def __str__(self) -> str:
        return "Type application requires a named type constructor."

    def position(self) -> Location:
        return self.loc


@dataclass
class ProofElaborationError(AeonError):
    message: str
    loc: Location

    def __str__(self) -> str:
        return self.message

    def position(self) -> Location:
        return self.loc


@dataclass
class ModuleNotFoundAeonError(AeonError):
    importel: ImportAe
    possible_containers: Iterable[Path]

    def __str__(self) -> str:
        return f"Could not find module '{self.importel.module_path}' (file: {self.importel.file_path}) in the following list of container folders: {self.possible_containers}"

    def position(self) -> Location:
        return self.importel.loc


@dataclass
class UnificationSubtypingError(AeonError):
    expr: STerm | None
    subtype: SType
    suptype: SType
    msg: str = field(default_factory=lambda: "")
    source_excerpt: str | None = field(default=None, repr=False)
    context: TypeConflictContext | None = field(default=None, repr=False)

    def attach_source(self, source: str, filename: str) -> None:
        """Quote the user's spelling, not generated binders or eliminators."""
        self.source_excerpt = _source_excerpt(self.position(), source, filename)
        if self.context is not None:
            self.context.attach_source(source, filename)

    def __str__(self) -> str:
        from aeon.utils.pprint import pretty_print_stype

        if self.context is not None:
            return self.context.render()
        expected = pretty_print_stype(self.suptype)
        actual = pretty_print_stype(self.subtype)
        if self.expr is None:
            message = f"Type mismatch: expected {expected}, got {actual}."
        else:
            expression = _diagnostic_expression(self.expr, self.source_excerpt)
            message = f"Type mismatch in `{expression}`: expected {expected}, got {actual}."
        return f"{message} {self.msg}" if self.msg else message

    def position(self) -> Location:
        return self.expr.loc if self.expr is not None else SynthesizedLocation("type unification")


@dataclass
class UnificationFailedError(AeonError):
    name: str
    conflict1: SType
    conflict2: SType
    expr: STerm | None = None
    resolved_types: tuple[SType, SType] | None = field(default=None, repr=False)
    source_excerpt: str | None = field(default=None, repr=False)
    context: TypeConflictContext | None = field(default=None, repr=False)

    def attach_source(self, source: str, filename: str) -> None:
        self.source_excerpt = _source_excerpt(self.position(), source, filename)
        if self.context is not None:
            self.context.attach_source(source, filename)

    def __str__(self) -> str:
        from aeon.utils.pprint import pretty_print_stype

        if self.context is not None:
            return self.context.render()
        first, second = self.resolved_types or (self.conflict1, self.conflict2)
        left, right = pretty_print_stype(first), pretty_print_stype(second)
        context = f" in `{_diagnostic_expression(self.expr, self.source_excerpt)}`" if self.expr is not None else ""
        message = f"Conflicting types{context}: {left} and {right}."
        return (
            f"{message}\nAll uses of an inferred type must agree. "
            "Check the argument types, type annotations, and explicit type arguments."
        )

    def position(self) -> Location:
        if self.expr is not None:
            return self.expr.loc
        if isinstance(self.conflict2.loc, FileLocation):
            return self.conflict2.loc
        return self.conflict1.loc


@dataclass
class UnificationKindError(AeonError):
    term: STerm
    type: SType
    kind1: Kinding
    kind2: Kinding

    def __str__(self) -> str:
        return f"Term {self.term} has type {self.type} with kind {self.kind1}, but kind {self.kind2} is expected."

    def position(self) -> Location:
        return self.term.loc


@dataclass
class UnificationUnknownTypeError(AeonError):
    term: STerm

    def __str__(self) -> str:
        return f"Variable {self.term} does not exist in context."

    def position(self) -> Location:
        return self.term.loc


@dataclass
class NameResolutionError(AeonError):
    """A source name cannot be resolved unambiguously during desugaring."""

    message: str
    loc: Location

    def __str__(self) -> str:
        return self.message

    def position(self) -> Location:
        return self.loc


@dataclass
class MethodResolutionError(AeonError):
    """Raised when a method-call ``receiver.method`` (issue #27) cannot be
    resolved: either the receiver's type is not concrete enough to pick a
    qualifier, or no ``Type.method`` definition exists for that type."""

    method: str
    type_name: str | None
    loc: Location

    def __str__(self) -> str:
        if self.type_name is None:
            return (
                f"Cannot resolve method call '.{self.method}': the receiver's type "
                f"could not be determined. Annotate the receiver to fix its type."
            )
        return f"No method '{self.method}' defined for type '{self.type_name}' (looked up '{self.type_name}.{self.method}')."

    def position(self) -> Location:
        return self.loc


@dataclass
class InstanceResolutionError(AeonError):
    class_name: str
    head: str | None
    loc: Location

    def __str__(self) -> str:
        target = self.head if self.head is not None else "<unknown>"
        return f"No instance found for class '{self.class_name}' on type '{target}'."

    def position(self) -> Location:
        return self.loc


@dataclass
class NonOrderableComparisonError(AeonError):
    """Raised when an ordered comparison (``<``, ``<=``, ``>``, ``>=``) is used
    at a type that has no ordering (issue #292). The builtin comparison
    operators are restricted to ``Int``, ``Float`` and ``String``; other types
    must define their own ordering via the ``Ord`` typeclass."""

    operator: str
    type_name: str
    loc: Location

    def __str__(self) -> str:
        return (
            f"Operator '{self.operator}' is not defined for type '{self.type_name}'; "
            f"ordered comparisons require Int, Float or String."
        )

    def position(self) -> Location:
        return self.loc


@dataclass
class RefinementExecutionHoleError(AeonError):
    """Compile-time refinement execution reached an open synthesis hole."""

    hole: str
    loc: Location = field(default_factory=lambda: SynthesizedLocation("refinement execution"))

    def __str__(self) -> str:
        return (
            "Compile-time refinement execution cannot evaluate programs with open holes "
            f"({self.hole}). Fill synthesis holes before running refinement execution."
        )

    def position(self) -> Location:
        return self.loc


@dataclass
class UndecidableRefinementError(AeonError):
    """A refinement predicate uses syntax outside the decidable fragment Liquid
    Types target (e.g. ``x * y`` or ``x % y`` with a non-constant divisor).

    Only raised under strict mode (``--strict-decidable``); otherwise the same
    situation is reported as a non-fatal warning. ``construct`` names the
    offending syntax and ``detail`` explains why it is problematic."""

    construct: str
    detail: str
    loc: Location

    def __str__(self) -> str:
        return f"Refinement uses {self.construct}, which is outside the decidable fragment: {self.detail}"

    def position(self) -> Location:
        return self.loc


class CoreTypeCheckingError(AeonError):
    pass


@dataclass
class CoreWellformnessError(CoreTypeCheckingError):
    type: Type

    def __str__(self) -> str:
        return f"Type {self.type} is not well formed."

    def position(self) -> Location:
        return self.type.loc


@dataclass(frozen=True)
class RefinementDiagnostic:
    """Structured data shared by CLI, LSP, and API refinement renderers."""

    status: Literal["invalid", "unknown", "undecidable", "unsupported"]
    location: Location
    predicate: LiquidTerm | None
    assumptions: str
    counterexample: str | None
    blame: Literal["caller", "callee"] | None = None


@dataclass
class LiquidTypeCheckingFailedRelation(CoreTypeCheckingError):
    ctx: TypingContext
    term: Term
    type: Type
    vc: Constraint
    loc: Location | None = None
    source_excerpt: str | None = field(default=None, repr=False)

    def attach_source(self, source: str, filename: str) -> None:
        self.source_excerpt = _source_excerpt(self.position(), source, filename)

    def __str__(self) -> str:
        from aeon.core.liquid import LiquidLiteralBool
        from aeon.verification.helpers import simplify_expr

        goal = self.failed_predicate()
        if goal is not None:
            base = f"Failed to prove `{goal}` in {self.position()}"
            if goal != LiquidLiteralBool(False) and simplify_expr(goal) == LiquidLiteralBool(False):
                base += "\n    This condition is false for these values."
            else:
                base += f"\n    Could not establish it from the available facts:{self.assumptions()}"
        else:
            base = f"Failed to prove ({self.assumptions()}) in {self.position()}"
        cex = self.counterexample()
        if cex is not None:
            base += f"\n    counterexample: {cex}"
        if self.source_excerpt:
            expression = self.source_excerpt
            if len(expression) > 120:
                expression = expression[:117] + "..."
            base = f"Required while checking `{expression}`.\n    {base}"
        return base

    def failed_predicate(self) -> LiquidTerm | None:
        """Return the refinement predicate that could not be proved."""
        from aeon.verification.helpers import constraint_goal

        return constraint_goal(self.vc)

    def assumptions(self) -> str:
        """Return the source-like rendering of facts available to the prover."""
        from aeon.verification.helpers import pretty_print_constraint

        # The VC was already prepared for diagnostics. Re-simplifying here
        # would erase the failing comparison and display only `false`.
        return pretty_print_constraint(self.vc, preserve_goal=True)

    def diagnostic(self) -> RefinementDiagnostic:
        """Return a stable, renderer-independent representation of the failure."""
        return RefinementDiagnostic(
            status="invalid",
            location=self.position(),
            predicate=self.failed_predicate(),
            assumptions=self.assumptions(),
            counterexample=self.counterexample(),
        )

    def counterexample(self) -> str | None:
        """A concrete assignment that falsifies this verification condition,
        rendered as ``name = value, ...`` (issue #439). Computed lazily and
        memoised; ``None`` when no concrete witness is available."""
        cached = getattr(self, "_counterexample", "unset")
        if cached != "unset":
            return cached
        try:
            from aeon.verification.smt import render_counterexample

            value = render_counterexample(self.vc)
        except Exception:
            value = None
        self._counterexample = value
        return value

    def position(self) -> Location:
        return self.loc if self.loc is not None else self.term.loc


@dataclass
class CoreTypingRelation(CoreTypeCheckingError):
    ctx: TypingContext
    term: Term
    type: Type

    def __str__(self) -> str:
        return f"Term {self.term} is not of expected type {self.type}."

    def position(self) -> Location:
        return self.term.loc


@dataclass
class CoreVariableNotInContext(CoreTypeCheckingError):
    ctx: TypingContext
    term: Term

    def __str__(self) -> str:
        return f"Variable {self.term} is not in context."

    def position(self) -> Location:
        return self.term.loc


@dataclass
class CoreInvalidApplicationError(CoreTypeCheckingError):
    term: Term
    type: Type

    def __str__(self) -> str:
        return f"Function application requires that {self.term} is a function, but it has type {self.type}."

    def position(self) -> Location:
        return self.term.loc


@dataclass
class CoreTypeApplicationRequiresBareTypesError(CoreTypeCheckingError):
    term: Term
    type: Type

    def __str__(self) -> str:
        return f"Type application requires that {self.term} of type {self.type} has a bare kind."

    def position(self) -> Location:
        return self.term.loc


@dataclass
class CoreWrongKindInTypeApplicationError(CoreTypeCheckingError):
    term: Term
    type: Type
    expected_kind: Kinding
    actual_kind: Kinding

    def __str__(self) -> str:
        return f"Type application requires that {self.term} of type {self.type} has kind {self.expected_kind}, but {self.actual_kind} was found."

    def position(self) -> Location:
        return self.term.loc


@dataclass
class CoreSubtypingError(CoreTypeCheckingError):
    ctx: TypingContext
    term: Term
    inferred_type: Type
    expected_type: Type

    def __str__(self) -> str:
        return f"Expression {self.term} is expected to be of type {self.expected_type}, but {self.inferred_type} was found instead."

    def position(self) -> Location:
        return self.term.loc


@dataclass
class UnreachablePatternError(CoreTypeCheckingError):
    """A pattern is incompatible with the refinement of its scrutinee."""

    term: Term
    reason: str

    def __str__(self) -> str:
        return f"Unreachable pattern: {self.reason}"

    def position(self) -> Location:
        return self.term.loc


# Linearity / quantitative type theory diagnostics.
#
# These fire when a binder declares a non-default multiplicity (`0` or `1`)
# and the body's syntactic uses of that name don't match. ``MOmega`` binders
# (the default for every existing program) are never reported.


class LinearityError(CoreTypeCheckingError):
    """Marker base for usage-discipline violations under QTT."""

    pass


@dataclass
class BorrowingError(LinearityError):
    """A read-only borrow outlives its owner or escapes its call."""

    name: object
    reason: str
    term: Term

    def __str__(self) -> str:
        return f"Invalid borrow of {self.name}: {self.reason}."

    def position(self) -> Location:
        return self.term.loc


@dataclass
class ClosureOwnershipError(LinearityError):
    """A closure's retained ownership would be lost or duplicated."""

    name: object
    reason: str
    term: Term

    def __str__(self) -> str:
        return f"Invalid closure ownership for {self.name}: {self.reason}."

    def position(self) -> Location:
        return self.term.loc


@dataclass
class LinearUnusedError(LinearityError):
    """A ``1``-bound name was never referenced in its scope."""

    name: object  # Name; left as object to avoid an import cycle
    declared: Multiplicity
    term: Term

    def __str__(self) -> str:
        return f"Linear binding {self.name} is declared with multiplicity {self.declared} but is never consumed."

    def position(self) -> Location:
        return self.term.loc


@dataclass
class LinearUsedTooManyTimesError(LinearityError):
    """A ``1``-bound name was used more than once in its scope, either
    because it appears multiple times syntactically or because it was
    passed into a parameter whose multiplicity scales the use to ``ω``."""

    name: object
    declared: Multiplicity
    actual_uses: int
    term: Term
    use_locations: list[Location] = field(default_factory=list)
    cause: str = "syntactic"  # "syntactic" or "scaled-to-omega"

    def __str__(self) -> str:
        if self.cause == "scaled-to-omega":
            head = (
                f"Linear binding {self.name} is declared with multiplicity {self.declared} "
                f"but is consumed by an unrestricted parameter — its tally is scaled to ω."
            )
        else:
            head = (
                f"Linear binding {self.name} is declared with multiplicity {self.declared} "
                f"but is used {self.actual_uses} times."
            )
        if self.use_locations:
            locs = "; ".join(_format_location(loc) for loc in self.use_locations)
            return f"{head} Uses at: {locs}."
        return head

    def position(self) -> Location:
        # Point at the first offending use rather than the binder — that's
        # what the user is actively fixing.
        if self.use_locations:
            return self.use_locations[0]
        return self.term.loc


@dataclass
class ErasedUsedAtRuntimeError(LinearityError):
    """A ``0``-bound name was referenced from a runtime position. ``0`` is
    intended for proof-only / ghost bindings — referencing it here would
    require it at evaluation time."""

    name: object
    term: Term
    use_locations: list[Location] = field(default_factory=list)

    def __str__(self) -> str:
        head = f"Erased binding {self.name} (multiplicity 0) cannot be used at runtime."
        if self.use_locations:
            locs = "; ".join(_format_location(loc) for loc in self.use_locations)
            return f"{head} Used at: {locs}."
        return head

    def position(self) -> Location:
        if self.use_locations:
            return self.use_locations[0]
        return self.term.loc


@dataclass
class LinearTypeNotBoundLinearlyError(LinearityError):
    """A binder whose type is declared ``linear type`` was not bound at
    multiplicity ``1``. Values of a linear type are unique: binding one
    without the ``1`` annotation would allow it to be duplicated or
    dropped, so the annotation is mandatory."""

    name: object
    type_name: object
    declared: Multiplicity
    term: Term

    def __str__(self) -> str:
        return (
            f"Binding {self.name} has linear type {self.type_name}, so it must be bound with "
            f"multiplicity 1 (declared {self.declared})."
        )

    def position(self) -> Location:
        return self.term.loc


@dataclass
class LinearBranchMismatchError(LinearityError):
    """The two branches of an ``if`` use a ``1``-bound name a different
    number of times. Whichever branch is taken at run time, exactly one
    use must happen."""

    name: object
    then_uses: int
    else_uses: int
    term: Term
    then_locations: list[Location] = field(default_factory=list)
    else_locations: list[Location] = field(default_factory=list)

    def __str__(self) -> str:
        head = (
            f"Linear binding {self.name} is used {self.then_uses} time(s) in the `then` branch "
            f"but {self.else_uses} time(s) in the `else` branch — both branches must consume it equally."
        )
        parts = []
        if self.then_locations:
            parts.append("then-uses at: " + "; ".join(_format_location(loc) for loc in self.then_locations))
        if self.else_locations:
            parts.append("else-uses at: " + "; ".join(_format_location(loc) for loc in self.else_locations))
        if parts:
            return head + " " + " ".join(parts) + "."
        return head

    def position(self) -> Location:
        return self.term.loc


@dataclass
class ContractViolationError(AeonError):
    """Raised when ``--runtime-verification`` detects a refinement violation."""

    blame: str
    binding: str
    predicate: LiquidTerm
    loc: Location

    def __str__(self) -> str:
        side = "caller" if self.blame == "caller" else "callee"
        return (
            f"Contract violation (blame: {side}): binding '{self.binding}' "
            f"does not satisfy refinement `{self.predicate}`."
        )

    def position(self) -> Location:
        return self.loc


@dataclass
class UnknownDecoratorError(AeonError):
    """Raised when a definition carries a decorator name that is not registered."""

    decorator: Decorator
    function_name: Name

    def __str__(self) -> str:
        return f"Unknown decorator named {self.decorator.name.name}, in function {self.function_name.name}."

    def position(self) -> Location:
        return self.decorator.loc


@dataclass
class InvalidDecoratorArgumentError(AeonError):
    decorator: Decorator
    message: str

    def __str__(self) -> str:
        return f"@{self.decorator.name.name}: {self.message}"

    def position(self) -> Location:
        return self.decorator.loc


def _format_location(loc: Location) -> str:
    """Render a ``Location`` as a short, user-readable ``file:line:col``
    pair when we have positional info; otherwise fall back to ``str``."""
    file = getattr(loc, "file", "")
    start = getattr(loc, "start", None)
    if start is not None:
        line, col = start[0], start[1]
        prefix = f"{file}:" if file else ""
        return f"{prefix}{line}:{col}"
    return str(loc)
