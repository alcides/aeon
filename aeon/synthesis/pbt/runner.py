"""Discover, generate inputs for, check, and report ``@property`` tests.

The runner reuses already-parsed artifacts from :class:`AeonDriver` (the typing
context, the core program, the evaluation context and the metadata). For each
property it derives a random-input generator from each argument's type
(:mod:`aeon.synthesis.pbt.generators`), evaluates the property on the sampled
inputs by replacing the program's tail expression with the call (so all
top-level definitions stay in scope), and reports the first counterexample.
"""

from __future__ import annotations

from aeon.synthesis.budgets import prepare_deterministically

import signal
import threading
from collections.abc import Callable, Iterator
from dataclasses import dataclass, replace as dc_replace

from aeon.backend.evaluator import EvaluationContext, eval as aeon_eval
from aeon.core.substitutions import substitution_in_type
from aeon.core.terms import (
    Abstraction,
    Annotation,
    Application,
    Hole,
    If,
    ImplicitRefinementHole,
    Let,
    Literal,
    Rec,
    RefinementAbstraction,
    RefinementApplication,
    Term,
    TypeAbstraction,
    TypeApplication,
    Var,
)
from aeon.core.types import (
    AbstractionType,
    RefinementPolymorphism,
    Type,
    TypePolymorphism,
    t_bool,
    type_free_term_vars,
)
from aeon.decorators.api import Metadata
from aeon.sugar.lifting import lift
from aeon.synthesis.pbt.shrink import ConstructorTypes, minimize
from aeon.typechecking.context import TypingContext, VariableBinder
from aeon.utils.name import Name
from aeon.utils.pprint import pretty_print_sterm

DEFAULT_SAMPLES = 100
# Per-trial wall-clock guard (seconds): generated inputs can, in principle,
# drive recursive functions in scope into long/non-terminating evaluation.
DEFAULT_TIMEOUT = 5.0


@dataclass
class PropertyResult:
    """Outcome of checking a single property."""

    name: Name
    passed: bool
    trials: int
    counterexample: list[str] | None = None  # pretty-printed argument terms
    error: str | None = None  # message when the property could not be checked / crashed

    def summary(self) -> str:
        if self.error is not None and self.passed:
            return f"SKIP {self.name.name}: {self.error}"
        if self.passed:
            return f"PASS {self.name.name} ({self.trials} samples)"
        head = f"FAIL {self.name.name} (after {self.trials} samples)"
        if self.counterexample is not None:
            args = ", ".join(self.counterexample) if self.counterexample else "<no arguments>"
            head += f"\n     counterexample: {args}"
        if self.error is not None:
            head += f"\n     raised: {self.error}"
        return head


class _Timeout(Exception):
    pass


def _replace_tail(program: Term, new_tail: Term) -> Term:
    """Replace a program's tail expression (the ``main`` slot) with ``new_tail``,
    keeping every top-level binding in scope.

    Walks the ``Rec``/``Let``/``Annotation`` chain of top-level definitions to
    its innermost body and swaps it out. This is robust regardless of whether the
    tail is a synthesised ``main`` hole or a user-defined ``main`` application —
    unlike substituting a fixed ``Name("main", 0)``, which only matches the hole."""
    match program:
        case Rec():
            return dc_replace(program, body=_replace_tail(program.body, new_tail))
        case Let():
            return dc_replace(program, body=_replace_tail(program.body, new_tail))
        case Annotation():
            return dc_replace(program, expr=_replace_tail(program.expr, new_tail))
        case _:
            return new_tail


def _decompose(ty: Type) -> tuple[list[tuple[Name, Type]], Type]:
    """Split a (possibly curried) function type into its argument specs and the
    return type. Argument refinements are preserved (they act as preconditions)."""
    args: list[tuple[Name, Type]] = []
    while isinstance(ty, AbstractionType):
        args.append((ty.var_name, ty.var_type))
        ty = ty.type
    return args, ty


def _erase_instantiation_apps(term: Term) -> Term:
    """Drop type/refinement applications for surface reporting.

    Generation opens ``forall`` / ``forall <p>`` with ``TypeApplication`` and
    ``ImplicitRefinementHole`` apps; evaluation already ignores them, and
    counterexample strings should read like ``List_cons 0 List_nil``.
    """
    match term:
        case TypeApplication(body, _) | RefinementApplication(body, _):
            return _erase_instantiation_apps(body)
        case Application(fun, arg, loc):
            return Application(_erase_instantiation_apps(fun), _erase_instantiation_apps(arg), loc)
        case Abstraction(name, body, loc):
            return Abstraction(name, _erase_instantiation_apps(body), loc)
        case Annotation(expr, ty, loc):
            return Annotation(_erase_instantiation_apps(expr), ty, loc)
        case If(cond, then, otherwise, loc):
            return If(
                _erase_instantiation_apps(cond),
                _erase_instantiation_apps(then),
                _erase_instantiation_apps(otherwise),
                loc,
            )
        case _:
            return term


def _render(term: Term) -> str:
    """Best-effort surface-syntax rendering of an argument term for reporting."""
    try:
        return pretty_print_sterm(lift(_erase_instantiation_apps(term)))
    except Exception:
        return repr(term)


def _eval_bool(program: Term, ectx: EvaluationContext, timeout: float) -> tuple[bool | None, str | None]:
    """Evaluate ``program`` to a Python ``bool``.

    Returns ``(value, None)`` on success, ``(None, message)`` when evaluation
    raised or timed out. A SIGALRM guard bounds runaway evaluation; it is only
    armed on the main thread of a platform that supports it (so it stays inert
    under pytest worker threads / Windows), otherwise evaluation runs unguarded.
    """
    from aeon.synthesis.budgets import current_budget, evaluate_deterministically, raise_watchdog

    policy = current_budget()
    if policy is not None:
        timeout = 60.0
    can_alarm = hasattr(signal, "SIGALRM") and threading.current_thread() is threading.main_thread()

    def _handler(signum, frame):
        raise _Timeout()

    old_handler = None
    if can_alarm:
        old_handler = signal.signal(signal.SIGALRM, _handler)
        signal.setitimer(signal.ITIMER_REAL, timeout)
    try:
        result = evaluate_deterministically(aeon_eval, program, ectx)
    except _Timeout:
        if policy is not None:
            raise_watchdog("Property evaluation exceeded its deterministic-run safety watchdog")
        return None, f"timeout after {timeout:g}s"
    except Exception as e:  # a crashing input is itself a useful counterexample
        return None, f"{type(e).__name__}: {e}"
    finally:
        if can_alarm:
            signal.setitimer(signal.ITIMER_REAL, 0)
            signal.signal(signal.SIGALRM, old_handler)
    if not isinstance(result, bool):
        return None, f"property did not evaluate to a Bool (got {type(result).__name__})"
    return result, None


@dataclass(frozen=True)
class PropertySpec:
    name: Name
    arg_specs: tuple[tuple[Name, Type], ...]
    samples: int


@dataclass(frozen=True)
class PropertyCorpus:
    """A property and the deterministic argument tuples used for synthesis."""

    spec: PropertySpec
    cases: tuple[tuple[Term, ...], ...]


def _iter_top_level(core: Term):
    """Yield ``(name, type)`` for each top-level definition (``Rec`` binding) by
    walking the program's binding chain to the tail. Top-level user definitions
    live here — not in the typing context, which holds only the prelude."""
    t = core
    while True:
        match t:
            case Rec():
                yield t.var_name, t.var_type
                t = t.body
            case Let():
                t = t.body
            case Annotation():
                t = t.expr
            case _:
                return


def _collect_properties(core: Term, metadata: Metadata) -> tuple[list[PropertySpec], list[PropertyResult]]:
    """Find ``@property`` functions among the program's top-level definitions and
    decompose their types. Returns runnable specs plus skip results for
    malformed properties (polymorphic, or not returning ``Bool``).

    Property names are matched by string; ``metadata`` is keyed by the surface
    ``Definition.name`` whose id normally matches the resolved core name, but a
    string match is robust even if it does not (see ``bind_ids``)."""
    config_by_name: dict[str, dict] = {}
    for key, entry in metadata.items():
        if isinstance(key, Name) and isinstance(entry, dict) and "property" in entry:
            config_by_name[key.name] = entry["property"] or {}

    specs: list[PropertySpec] = []
    skips: list[PropertyResult] = []
    seen: set[str] = set()
    for name, ty in _iter_top_level(core):
        if name.name not in config_by_name or name.name in seen:
            continue
        seen.add(name.name)
        if isinstance(ty, (TypePolymorphism, RefinementPolymorphism)):
            skips.append(
                PropertyResult(name, passed=True, trials=0, error="polymorphic properties are not yet supported")
            )
            continue
        arg_specs, ret = _decompose(ty)
        if ret != t_bool:
            skips.append(PropertyResult(name, passed=True, trials=0, error=f"return type must be Bool, got {ret}"))
            continue
        samples = config_by_name[name.name].get("samples") or DEFAULT_SAMPLES
        specs.append(PropertySpec(name, tuple(arg_specs), samples))
    return specs, skips


def _shrinkable_flags(arg_specs: tuple[tuple[Name, Type], ...]) -> list[bool]:
    """An argument is *not* shrinkable when a later argument's type refers to it:
    shrinking it could break the dependency and produce a spurious (out-of-domain)
    counterexample. Matched by name string to be robust to id differences."""
    flags: list[bool] = []
    for i, (arg_name, _) in enumerate(arg_specs):
        later_free = {fv.name for j in range(i + 1, len(arg_specs)) for fv in type_free_term_vars(arg_specs[j][1])}
        flags.append(arg_name.name not in later_free)
    return flags


def _input_linker(core: Term) -> Callable[[Term], Term]:
    """Link only the definitions needed by an input, including partial sketches."""
    bindings: list[Let | Rec] = []
    current = core
    while isinstance(current, (Let, Rec, Annotation)):
        if isinstance(current, Annotation):
            current = current.expr
        else:
            bindings.append(current)
            current = current.body
    dependencies = {binding.var_name: _term_references(binding.var_value) for binding in bindings}

    def link(term: Term) -> Term:
        needed = _term_references(term)
        pending = list(needed)
        # Mutual functions can refer forward to later siblings. Compute the
        # entire dependency closure before rebuilding the original Rec chain,
        # so the interpreter can tie every mutual group's shared environment.
        while pending:
            name = pending.pop()
            added = dependencies.get(name, set()) - needed
            needed.update(added)
            pending.extend(added)
        program = term
        for binding in reversed(bindings):
            if binding.var_name in needed:
                program = dc_replace(binding, body=program)
        return program

    return link


def _input_validator(core: Term, ectx: EvaluationContext, timeout: float) -> Callable[[Term], bool]:
    """Evaluate the input separately from the property, with a time limit."""
    link = _input_linker(core)
    cache: dict[Term, bool] = {}

    def valid(term: Term) -> bool:
        if term in cache:
            return cache[term]
        program = link(Let(Name("__pbt_input"), term, Literal(True, t_bool)))
        ok = _eval_bool(program, ectx, timeout)[0] is True
        cache[term] = ok
        return ok

    return valid


_GeneratedCases = list[tuple[list[Term], list[Type]]]
_CaseCache = dict[tuple[tuple[Type, ...], int, int, tuple[str, ...], int | None], _GeneratedCases]


def _generate_property_cases(
    spec: PropertySpec,
    typing_ctx: TypingContext,
    adt_ctx: TypingContext,
    metadata: Metadata,
    seed: int,
    input_synthesizers: tuple[str, ...] = ("random_search",),
    runtime_valid: Callable[[Term], bool] | None = None,
    case_cache: _CaseCache | None = None,
    core: Term | None = None,
    input_depth: int | None = None,
) -> list[tuple[list[Term], list[Type]]]:
    """Generate a property's inputs once, preserving dependent argument types."""
    from aeon.synthesis.modules.native_search import make_skip

    # Unrefined independent argument names do not affect the sampled domain.
    # Refined/dependent types retain their bound IDs in this exact type key.
    key = (tuple(ty for _, ty in spec.arg_specs), spec.samples, seed, input_synthesizers, input_depth)
    if case_cache is not None and key in case_cache:
        skip = make_skip(spec.name, metadata)
        cached = case_cache[key]
        if all(not any(skip(name) for name in _term_references(term)) for terms, _ in cached for term in terms):
            return cached

    cases = list(
        _iter_property_cases(
            spec, typing_ctx, adt_ctx, metadata, seed, input_synthesizers, runtime_valid, core, input_depth
        )
    )
    if case_cache is not None:
        case_cache[key] = cases
    return cases


def _iter_property_cases(
    spec: PropertySpec,
    typing_ctx: TypingContext,
    adt_ctx: TypingContext,
    metadata: Metadata,
    seed: int,
    input_synthesizers: tuple[str, ...] = ("random_search",),
    runtime_valid: Callable[[Term], bool] | None = None,
    core: Term | None = None,
    input_depth: int | None = None,
) -> Iterator[tuple[list[Term], list[Type]]]:
    """Stream dependent inputs so a timed benchmark can retain each completed trial."""
    from aeon.synthesis.pbt.generators import DEFAULT_MAX_DEPTH, TypeSampler, build_base_context, is_base_type

    # Cache one sampler per distinct argument type. A non-dependent argument has
    # the same type every trial, so its (expensive) grammar is built once and the
    # sampler's RNG advances across draws. A dependent argument's type differs per
    # trial (an earlier choice is substituted in), yielding a fresh key each time.
    sampler_cache: dict[str, TypeSampler] = {}
    base_ctx = build_base_context()
    # TDSyn checks partial applications for ownership. Constructor signatures
    # alone can look like factories returning owning closures. Include their
    # implementations, just as when checking an entire synthesis sketch.
    use_sketch = any(backend not in ("random_search", "enumerative") for backend in input_synthesizers)
    link = _input_linker(core) if core is not None and use_sketch else None

    def sampler_for(ty: Type, idx: int) -> TypeSampler:
        key = f"{idx}:{ty!r}"
        sampler = sampler_cache.get(key)
        if sampler is None:
            # Base types use a minimal context (literals + SMT for refinements);
            # ADTs can use all available program functions and values, not
            # just constructors.
            ctx = base_ctx if is_base_type(ty) else adt_ctx

            def check_sketch(term: Term) -> bool:
                from aeon.typechecking.linearity import check_linearity

                assert link is not None
                return not check_linearity(link(Annotation(term, ty)), typing_ctx)

            sampler = TypeSampler(
                ctx,
                ty,
                spec.name,
                metadata,
                seed=seed + idx * 7919,
                max_depth=DEFAULT_MAX_DEPTH if input_depth is None else input_depth,
                validation_ctx=adt_ctx,
                check_sketch=check_sketch if link is not None and not is_base_type(ty) else None,
                synthesizers=input_synthesizers,
                runtime_valid=runtime_valid,
            )
            sampler_cache[key] = sampler
        return sampler

    for trial in range(spec.samples):
        chosen: list[tuple[Name, Term]] = []
        terms: list[Term] = []
        arg_tys: list[Type] = []
        # Generate arguments left-to-right so a later argument's refinement that
        # mentions an earlier argument is specialised to the concrete choice.
        for idx, (arg_name, arg_type) in enumerate(spec.arg_specs):
            ty = arg_type
            for prev_name, prev_term in chosen:
                ty = substitution_in_type(ty, prev_term, prev_name)
            # Select by trial, not sampler lifetime: dependent types can create
            # a fresh sampler each time and must still rotate through backends.
            term = sampler_for(ty, idx).sample(synthesizer=input_synthesizers[trial % len(input_synthesizers)])
            chosen.append((arg_name, term))
            terms.append(term)
            arg_tys.append(ty)
        yield terms, arg_tys


def _check_property(
    spec: PropertySpec,
    typing_ctx: TypingContext,
    adt_ctx: TypingContext,
    evaluation_ctx: EvaluationContext,
    core: Term,
    metadata: Metadata,
    constructor_types: ConstructorTypes,
    constructor_names: set[str],
    seed: int,
    timeout: float,
    input_synthesizers: tuple[str, ...] = ("random_search",),
    runtime_valid: Callable[[Term], bool] | None = None,
    case_cache: _CaseCache | None = None,
    input_depth: int | None = None,
) -> PropertyResult:
    def evaluate(arg_terms: list[Term]) -> tuple[bool | None, str | None]:
        call: Term = Var(spec.name)
        for term in arg_terms:
            call = Application(call, term)
        return _eval_bool(_replace_tail(core, call), evaluation_ctx, timeout)

    runtime_valid = runtime_valid or _input_validator(core, evaluation_ctx, timeout)
    try:
        cases = _generate_property_cases(
            spec, typing_ctx, adt_ctx, metadata, seed, input_synthesizers, runtime_valid, case_cache, core, input_depth
        )
    except RuntimeError as generation_error:
        return PropertyResult(spec.name, passed=False, trials=0, error=f"input generation failed: {generation_error}")
    for trial, (terms, arg_tys) in enumerate(cases):
        value, _ = evaluate(terms)
        if value is not True:
            minimized = minimize(
                terms,
                arg_tys,
                _shrinkable_flags(spec.arg_specs),
                lambda candidate: all(runtime_valid(term) for term in candidate) and evaluate(candidate)[0] is not True,
                constructor_types,
                constructor_names,
                adt_ctx,
            )
            _, error = evaluate(minimized)
            return PropertyResult(
                name=spec.name,
                passed=False,
                trials=trial + 1,
                counterexample=[_render(t) for t in minimized],
                error=error,
            )
    return PropertyResult(spec.name, passed=True, trials=spec.samples)


@dataclass
class ExampleResult:
    """Outcome of checking a single ``@example`` assertion.

    Shaped like :class:`PropertyResult` (``passed`` / ``error`` / ``summary``)
    so the ``--test`` runner can report properties and examples uniformly.
    """

    name: str  # human-readable label, e.g. "abs example #0: abs 5 == 5"
    passed: bool
    error: str | None = None

    def summary(self) -> str:
        if self.passed:
            return f"PASS {self.name}"
        head = f"FAIL {self.name}"
        if self.error is not None:
            head += f"\n     {self.error}"
        return head


def run_examples(
    evaluation_ctx: EvaluationContext,
    core: Term,
    metadata: Metadata,
    timeout: float = DEFAULT_TIMEOUT,
) -> list[ExampleResult]:
    """Check every ``@example`` assertion and return one result per example.

    Each ``@example`` lowers to an internal nullary ``Bool`` binding (recorded
    in ``metadata`` under the owning function's ``"examples"`` entry). We locate
    that binding in the lowered program, evaluate it as the program's tail (so
    all top-level definitions stay in scope) and require it to be ``True``.
    """
    from aeon.synthesis.decorators import Example

    name_to_core: dict[str, Name] = {name.name: name for name, _ in _iter_top_level(core)}
    results: list[ExampleResult] = []
    for key, entry in metadata.items():
        if not (isinstance(key, Name) and isinstance(entry, dict) and "examples" in entry):
            continue
        for idx, ex in enumerate(entry["examples"]):
            assert isinstance(ex, Example)
            label = f"{key.name} example #{idx}: {ex.text}"
            core_name = name_to_core.get(ex.function.name)
            if core_name is None:
                results.append(ExampleResult(label, passed=False, error="internal example binding not found"))
                continue
            value, error = _eval_bool(_replace_tail(core, Var(core_name)), evaluation_ctx, timeout)
            if value is True:
                results.append(ExampleResult(label, passed=True))
            elif value is False:
                results.append(ExampleResult(label, passed=False, error="assertion evaluated to False"))
            else:
                results.append(ExampleResult(label, passed=False, error=error))
    return results


def _collect_constructors(core: Term, constructor_names: set[str]) -> list[VariableBinder]:
    """Collect data-constructor bindings (e.g. ``List_cons``, ``List_nil``) from
    the program's top-level definitions, identified by name."""
    return [VariableBinder(name, ty) for name, ty in _iter_top_level(core) if name.name in constructor_names]


def _top_level_values(core: Term) -> dict[Name, Term]:
    values: dict[Name, Term] = {}
    t = core
    while True:
        match t:
            case Rec():
                values[t.var_name] = t.var_value
                t = t.body
            case Let():
                t = t.body
            case Annotation():
                t = t.expr
            case _:
                return values


def _term_references(term: Term) -> set[Name]:
    """Collect every value reference in a core term.

    Core names have unique bound IDs, so references to local binders cannot be
    confused with top-level synthesis targets. Traversing every term variant
    keeps property relevance stable as elaboration introduces wrappers.
    """
    match term:
        case Var(name):
            return {name}
        case Literal() | Hole() | ImplicitRefinementHole():
            return set()
        case Annotation(expr, _):
            return _term_references(expr)
        case Application(fun, arg):
            return _term_references(fun) | _term_references(arg)
        case Abstraction(_, body) | TypeAbstraction(_, _, body) | RefinementAbstraction(_, _, body):
            return _term_references(body)
        case Let(_, value, body) | Rec(_, _, value, body):
            return _term_references(value) | _term_references(body)
        case If(cond, then, otherwise):
            return _term_references(cond) | _term_references(then) | _term_references(otherwise)
        case TypeApplication(body, _):
            return _term_references(body)
        case RefinementApplication(body, refinement):
            return _term_references(body) | _term_references(refinement)
        case _:
            return set()


def property_corpora_for_target(
    typing_ctx: TypingContext,
    core: Term,
    metadata: Metadata,
    target: Name,
    open_targets: set[Name],
    constructor_names: set[str] | None = None,
    seed: int = 0,
    input_synthesizers: tuple[str, ...] = ("random_search",),
    evaluation_ctx: EvaluationContext | None = None,
) -> list[PropertyCorpus]:
    """Build fixed corpora for properties that can guide one ordinary target.

    A property is relevant when its core body reaches ``target``, directly or
    through helper definitions. It
    is excluded when it also references another open synthesis target, because
    independent one-hole synthesis cannot execute that sibling. Such relational
    properties remain part of Contata's joint acceptance oracle.
    """
    return property_corpora_for_targets(
        typing_ctx,
        core,
        metadata,
        {target},
        open_targets,
        constructor_names=constructor_names,
        seed=seed,
        input_synthesizers=input_synthesizers,
        evaluation_ctx=evaluation_ctx,
    )


@prepare_deterministically
def property_corpora_for_targets(
    typing_ctx: TypingContext,
    core: Term,
    metadata: Metadata,
    targets: set[Name],
    open_targets: set[Name],
    constructor_names: set[str] | None = None,
    seed: int = 0,
    input_synthesizers: tuple[str, ...] = ("random_search",),
    evaluation_ctx: EvaluationContext | None = None,
) -> list[PropertyCorpus]:
    """Select each relevant property once for a jointly synthesized target set.

    Relational properties are eligible when every open target they reference
    belongs to this candidate product. Ordinary one-target selection retains
    its restriction on unresolved siblings.
    """
    from aeon.synthesis.pbt.generators import build_adt_context

    from aeon.synthesis.api import UnsupportedSynthesisGoal

    specs, skipped = _collect_properties(core, metadata)
    values = _top_level_values(core)

    def dependencies(name: Name) -> set[Name]:
        """Include properties that reach a synthesis target through helpers."""
        seen: set[Name] = set()
        pending = [name]
        while pending:
            current = pending.pop()
            if current in seen:
                continue
            seen.add(current)
            body = values.get(current)
            if body is not None:
                pending.extend(_term_references(body) - seen)
        return seen

    for skip in skipped:
        if dependencies(skip.name) & targets:
            raise UnsupportedSynthesisGoal(f"Cannot check property {skip.name}: {skip.error}")
    # Fixed inputs must not call an unfinished target, even indirectly through
    # an otherwise ordinary helper or a property used in an if condition.
    unavailable = set(open_targets)
    changed = True
    while changed:
        added = {name for name, body in values.items() if _term_references(body) & unavailable} - unavailable
        unavailable.update(added)
        changed = bool(added)
    available_ctx = TypingContext(
        [e for e in typing_ctx.entries if not isinstance(e, VariableBinder) or e.name not in unavailable],
        trusted_names=typing_ctx.trusted_names,
    )
    value_binders = [VariableBinder(name, ty) for name, ty in _iter_top_level(core) if name not in unavailable]
    adt_ctx = build_adt_context(available_ctx, value_binders)
    other_targets = open_targets - targets
    corpora: list[PropertyCorpus] = []
    runtime_valid = _input_validator(core, evaluation_ctx, DEFAULT_TIMEOUT) if evaluation_ctx is not None else None
    for spec in specs:
        body = values.get(spec.name)
        if body is None:
            continue
        references = dependencies(spec.name)
        if not references & targets or references & other_targets:
            continue
        cases = _generate_property_cases(
            spec, typing_ctx, adt_ctx, metadata, seed, input_synthesizers, runtime_valid, core=core
        )
        if not cases:
            raise UnsupportedSynthesisGoal(f"Cannot check property {spec.name}: no input cases could be generated")
        corpora.append(PropertyCorpus(spec, tuple(tuple(terms) for terms, _ in cases)))
    return corpora


def make_property_fitness(
    corpus: PropertyCorpus,
    evaluation_ctx: EvaluationContext,
    target: Name | None = None,
) -> Callable[[Term], float]:
    """Return a failure-count evaluator over one pre-generated corpus.

    When ``target`` is the synthesised function, static prefix bindings are
    evaluated once per candidate and pre-built call spines are reused.
    """
    from aeon.synthesis.fitness_eval import (
        prebind_prefix,
        prebuild_property_calls,
        set_program_tail,
        require_complete_program,
    )

    calls = prebuild_property_calls(corpus.spec.name, corpus.cases)

    def fitness(program: Term) -> float:
        require_complete_program(program)
        failures = 0
        if target is not None:
            prefix_ctx, suffix = prebind_prefix(program, evaluation_ctx, target)
            for call in calls:
                try:
                    value = aeon_eval(set_program_tail(suffix, call), prefix_ctx)
                except Exception:
                    failures += 1
                    continue
                if value is not True:
                    failures += 1
            return float(failures)
        for call in calls:
            try:
                value = aeon_eval(_replace_tail(program, call), evaluation_ctx)
            except Exception:
                failures += 1
                continue
            if value is not True:
                failures += 1
        return float(failures)

    return fitness


def run_properties(
    typing_ctx: TypingContext,
    evaluation_ctx: EvaluationContext,
    core: Term,
    metadata: Metadata,
    seed: int = 0,
    timeout: float = DEFAULT_TIMEOUT,
    constructor_names: set[str] | None = None,
    input_synthesizers: tuple[str, ...] = ("random_search",),
    input_depth: int | None = None,
) -> list[PropertyResult]:
    """Check every ``@property`` function and return one result per property."""
    from aeon.synthesis.pbt.generators import build_adt_context

    names = constructor_names or set()
    specs, skips = _collect_properties(core, metadata)
    ctor_binders = _collect_constructors(core, names)
    value_binders = [VariableBinder(name, ty) for name, ty in _iter_top_level(core)]
    adt_ctx = build_adt_context(typing_ctx, value_binders)
    constructor_types: ConstructorTypes = {b.name.name: b.type for b in ctor_binders}
    results: list[PropertyResult] = list(skips)
    case_cache: _CaseCache = {}
    runtime_valid = _input_validator(core, evaluation_ctx, timeout)
    for spec in specs:
        results.append(
            _check_property(
                spec,
                typing_ctx,
                adt_ctx,
                evaluation_ctx,
                core,
                metadata,
                constructor_types,
                names,
                seed=seed,
                timeout=timeout,
                input_synthesizers=input_synthesizers,
                runtime_valid=runtime_valid,
                case_cache=case_cache,
                input_depth=input_depth,
            )
        )
    return results
