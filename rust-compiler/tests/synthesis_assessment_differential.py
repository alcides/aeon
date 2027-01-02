"""Actual source sharing, typed complete cache, Pareto, size and assessment."""

from dataclasses import replace
import struct
import os

from aeon.compilation.session import CompilationSession
from aeon.core import terms as T, types as Y
from aeon.utils.location import SynthesizedLocation
from aeon.utils.name import fresh_counter
from aeon.verification.constructor_registry import register_constructors
from aeon.synthesis import constructors, pareto
from aeon.synthesis.expression_size import expression_size, make_size_evaluator
from aeon.synthesis.typecheck_cache import _typed_key
from aeon.synthesis.modules.tdsyn.synthesizer import TDSynSynthesizer
from aeon.synthesis.modules.tdsyn.worklist import PartialAST
from aeon.synthesis.uis.api import SilentSynthesisUI
from aeon.synthesis.evaluation_pool import inconclusive_evaluations
from aeon.synthesis.budgets import EvaluationWatchdogExpired
from aeon.verification.state import VerificationState
from aeon.compilation.session import current_session
from aeon.synthesis.api import InvalidIndividualException
from ast_differential import encode, decode
from core_typing_differential import ctx, n, ab, t, var_entry, ref, lit
from search_worklist_differential import partial, typed
from search_walk_differential import decode_partial
from search_components_differential import normalize

I, B, F = Y.t_int, Y.t_bool, Y.t_float
H = n("h", 701)
X = n("x", 702)
FUN = n("f", 703)
BOX = t("Box", ident=710)
EMPTY_REG: dict[str, dict] = {
    "groups": {},
    "parameter_counts": {},
    "fields": {},
    "measures": {},
    "structural_measures": {},
}
REG = {
    "groups": {"Box": ["Box_make", "Box_empty"], "Pair": ["Pair_make"]},
    "parameter_counts": {"Box": 0, "Pair": 0},
    "fields": {},
    "measures": {},
    "structural_measures": {},
}
NIL = T.Var(n("Box_empty", 711))
MAKE = T.Var(n("Box_make", 712))
PAIR = T.Var(n("Pair_make", 713))


def request(kind, **kwargs):
    return {"op": "assessment", "request": {"kind": kind, **kwargs}}


def term(t):
    return encode("term", t)


def integer(i):
    return T.Literal(i, I)


def bits(v):
    return str(int.from_bytes(struct.pack("!d", v), "big"))


def float_of(b):
    return struct.unpack("!d", int(b).to_bytes(8, "big"))[0]


def app(*items):
    out = items[0]
    for arg in items[1:]:
        out = T.Application(out, arg)
    return out


def report_front(front):
    return [{"score_bits": [bits(v) for v in score], "term": term(candidate)} for score, candidate in front]


def install_registry(r):
    for name, cs in r.get("groups", {}).items():
        register_constructors(name, cs, r.get("parameter_counts", {}).get(name, 0), r.get("fields", {}))


def source_alias_candidates(request, method):
    """Characterize aliases from the actual source compiler's lexical hole scope."""
    from aeon.facade.driver import AeonDriver, AeonConfig
    from aeon.synthesis.identification import incomplete_functions_and_holes, get_holes_info
    from aeon.synthesis.fitness_eval import without_main_placeholder
    from aeon.synthesis.typeclasses import prepare_typeclass_components

    old, cwd = fresh_counter.counter, os.getcwd()
    try:
        fresh_counter.counter = 0
        os.chdir(request["cwd"])
        driver = AeonDriver(AeonConfig("none", SilentSynthesisUI(), 0, no_main=True, check_only=True))
        assert not driver.parse(request["path"])
        with driver.session.activate():
            program = without_main_placeholder(driver.core)
            targets = incomplete_functions_and_holes(driver.typing_ctx, program)
            [(fun, [name])] = targets
            goal, local = get_holes_info(driver.typing_ctx, program, Y.Top(), targets, refined_types=True)[name]
            from aeon.synthesis.scope import shadow_fitness_helpers, without_excluded_names

            local = without_excluded_names(shadow_fitness_helpers(local, driver.metadata))
            components = prepare_typeclass_components(local, goal, exclude=frozenset({fun}))
            from aeon.core.equality import core_type_equality
            from aeon.synthesis.typeclasses import _shape

            aliases = [
                T.Var(n)
                for n in components.definitions
                if n.name.startswith(f"_method_{method}_")
                and core_type_equality(_shape(components.context.type_of(n)), _shape(goal))
            ]
            assert aliases, (method, goal, list(components.definitions))
            return aliases
    finally:
        fresh_counter.counter = old
        os.chdir(cwd)


def corpus():
    nested = app(MAKE, app(MAKE, NIL))
    pair = app(PAIR, app(MAKE, integer(1)), app(MAKE, integer(2)))
    annotated = app(T.Annotation(MAKE, ab(BOX, BOX)), app(MAKE, NIL))
    poly = app(T.TypeApplication(MAKE, I), app(MAKE, NIL))
    other = app(T.Var(n("other", 720)), nested)
    for value in (
        NIL,
        app(MAKE, integer(1)),
        nested,
        pair,
        annotated,
        poly,
        other,
        app(MAKE, app(T.Var(n("unknown", 721)), integer(1))),
        T.If(T.Literal(True, B), nested, pair),
        T.Abstraction(X, nested),
        T.Rec(FUN, BOX, nested, pair),
        T.Annotation(nested, BOX),
        T.RefinementApplication(nested, pair),
    ):
        for validation_only in (False, True):
            yield request("sharing", term=term(value), validation_only=validation_only, registry=REG)
    for depth in (2, 4, 8):
        value = NIL
        for _ in range(depth):
            value = app(MAKE, value)
        yield request("sharing", term=term(value), validation_only=False, registry=REG)
    same = integer(1)
    different_loc = replace(same, loc=SynthesizedLocation("other location"))
    fzero = T.Literal(0.0, F)
    fneg = T.Literal(-0.0, F)
    nan1 = T.Literal(float_of(str(0x7FF8000000000001)), F)
    nan2 = T.Literal(float_of(str(0x7FF8000000000002)), F)
    terms = [
        same,
        different_loc,
        T.Literal(True, I),
        T.Literal(1, B),
        T.Annotation(same, I),
        T.Annotation(same, B),
        T.Annotation(different_loc, I),
        fzero,
        fneg,
        nan1,
        nan2,
        nan1,
        T.Var(n("same", 3)),
        T.Var(n("same", 4)),
        T.Literal([1, True, 0.0], I),
        T.Literal([1, 1, 0.0], I),
        T.Literal([1, True, -0.0], I),
        T.TypeApplication(T.Var(X), I),
        T.TypeApplication(T.Var(X), B),
        T.Rec(FUN, I, same, same),
        T.Rec(FUN, I, same, same, decreasing_by=(same,)),
        T.Hole(H),
        T.ImplicitRefinementHole(H),
    ]
    yield request("typed_keys", terms=[term(v) for v in terms])
    from aeon.core.multiplicity import M0, M1

    for mult in (M0, M1):
        a = T.Annotation(T.Abstraction(X, T.Var(X)), Y.AbstractionType(X, I, I, multiplicity=mult))
        b = T.Annotation(T.Abstraction(X, T.Var(X)), Y.AbstractionType(X, I, I))
        yield request("typed_keys", terms=[term(a), term(b), term(a), term(b)])
    samples = [
        (1, 5),
        (2, 8),
        (2, 8),
        (0, 2),
        (4, 1),
        (3, 9),
        (0, 9),
        (0, 9),
        (float("inf"), 5),
        (float("nan"), 1),
        (-0.0, 9),
        (0.0, 9),
        (1,),
        (),
    ]
    for minimize in ([True, False], [True, True], [False, False], [False, True], [], [True]):
        for seed in (0, 7, -13, 2**100 + 7):
            yield request(
                "pareto",
                minimize=minimize,
                seed=str(seed),
                candidates=[
                    {"term": term(integer(i)), "score_bits": [bits(v) for v in s]} for i, s in enumerate(samples)
                ],
            )
    for seed in (0, 7):
        yield request("pareto", minimize=[True], seed=str(seed), candidates=[])
        yield request(
            "pareto",
            minimize=[True],
            seed=str(seed),
            candidates=[{"term": term(integer(1)), "score_bits": [bits(1.0)]}],
        )
    original = T.Rec(FUN, I, app(T.Var(n("plus", 709)), T.Hole(H), T.Hole(n("other", 704))), integer(0))
    completed = T.Rec(FUN, I, app(T.Var(n("plus", 709)), pair, nested), integer(0))
    yield request(
        "size",
        program=term(original),
        completed=term(completed),
        function=encode("name", FUN),
        terms=[
            term(v) for v in (pair, nested, other, T.Hole(H), T.Annotation(integer(1), I), T.ImplicitRefinementHole(H))
        ],
    )
    removed = T.Rec(FUN, I, integer(0), integer(0))
    yield request(
        "size", program=term(original), completed=term(removed), function=encode("name", FUN), terms=[term(integer(1))]
    )

    # The actual _try_complete source protocol; test cache outcomes,
    # uncertainty, exception bypass, exact duplicate scores and LRU.
    def p(value, goal=None):
        return partial(value, [], goal)

    candidates = [
        same,
        different_loc,
        T.Annotation(same, I),
        T.Annotation(same, B),
        T.Literal(True, I),
        integer(2),
        same,
        integer(3),
        same,
    ]
    for capacity in (None, 1, 2, 4096):
        feedback = [{"validate": "valid", "score_bits": [bits(v), bits(10 - v)]} for v in (5, 4, 4, 3, 2, 6, 1, 5, 7)]
        yield request(
            "assess",
            entries=[],
            candidates=[p(v) for v in candidates],
            feedback=feedback,
            has_goals=True,
            minimize=[True, False],
            capacity=capacity,
            seed="7",
            registry=REG,
        )
    for mode in ("invalid", "uncertain", "error", "valid"):
        for eval_mode in ("", "uncertain", "error"):
            feedback = [
                {"validate": mode, "evaluation": eval_mode, "score_bits": [bits(float("nan"))]},
                {"validate": "valid", "score_bits": [bits(2)]},
                {"validate": "valid", "score_bits": [bits(1)]},
            ]
            yield request(
                "assess",
                entries=[],
                candidates=[p(same), p(different_loc), p(same)],
                feedback=feedback,
                has_goals=True,
                minimize=[True],
                capacity=4,
                seed="0",
                registry=REG,
            )
    yield request(
        "assess",
        entries=[],
        candidates=[p(same), p(different_loc), p(same), p(integer(2))],
        feedback=[
            {"validate": "valid", "score_bits": []},
            {"validate": "valid", "score_bits": [bits(1)]},
            {"validate": "valid", "score_bits": [bits(0)]},
        ],
        has_goals=True,
        minimize=[True],
        capacity=4,
        seed="0",
        registry=REG,
    )
    yield request(
        "assess",
        entries=[],
        candidates=[partial(T.Hole(H), [typed(H, I)], I), p(same), p(different_loc), p(integer(2))],
        feedback=[{"validate": "invalid"}, {"validate": "valid"}],
        has_goals=False,
        minimize=[],
        capacity=4,
        seed="0",
        registry=REG,
    )
    linear = Y.AbstractionType(X, I, I, multiplicity=M1)
    yield request(
        "assess",
        entries=[],
        candidates=[
            p(T.Abstraction(X, same), linear),
            p(T.Abstraction(X, same), linear),
            p(T.Abstraction(X, T.Var(X)), linear),
        ],
        feedback=[{"validate": "valid"}],
        has_goals=False,
        minimize=[],
        capacity=4,
        seed="0",
        registry=REG,
    )
    yield request(
        "assess",
        entries=[],
        candidates=[p(pair), p(pair), p(nested)],
        feedback=[{"validate": "valid", "score_bits": [bits(3)]}, {"validate": "valid", "score_bits": [bits(2)]}],
        has_goals=True,
        minimize=[True],
        capacity=4,
        seed="0",
        registry=REG,
    )
    for zero in (False, True):
        for minimize in ([], [True], [True, False]):
            for first in ("valid", "invalid"):
                feedback = [
                    {"validate": first, "score_bits": [bits(3)] * len(minimize)},
                    {"validate": "valid", "evaluation": "error"},
                    {"validate": "valid", "score_bits": [bits(1)] * len(minimize)},
                    {"validate": "valid", "score_bits": [bits(2)] * len(minimize)},
                ]
                yield request(
                    "drive",
                    candidates=[term(integer(i)) for i in range(len(feedback))],
                    feedback=feedback,
                    minimize=minimize,
                    seed="7",
                    zero_budget=zero,
                )
    # Positive allowances here guard finite deterministic acceptance
    # traces, not a wall-clock experiment. Give the real source and native
    # generators room under parallel CI; retain the explicit zero-budget
    # cases below unchanged. A source walk once hit its 5s deadline at the
    # fourth valid Box term while the native walk reached the fifth.
    # This is not a trace mismatch at the same deterministic prefix.
    # Full eager scheduler, not bounded PBT: acceptance is a legitimate
    # callback result, not a fake pop/step cap. The actual source
    # synthesize loop drives its fair constructor lane.
    from search_components_differential import policy

    recursive_entries = [
        var_entry(n("Box_empty", 711), BOX),
        var_entry(n("Box_make", 712), ab(BOX, BOX)),
    ]
    ordinary_entries = [var_entry(X, I), var_entry(n("identity", 720), ab(I, I))]
    for seed in (0, 7):
        for entries, goal, reg, accept, recursive in (
            ([], B, EMPTY_REG, 1, False),
            ([], B, EMPTY_REG, 4, False),
            (ordinary_entries, I, EMPTY_REG, 5, False),
            (recursive_entries, BOX, REG, 6, False),
            (recursive_entries, BOX, REG, 6, True),
            ([], ref(I, lit(True)), EMPTY_REG, 3, False),
        ):
            for both in (True, False):
                yield request(
                    "full_eager",
                    entries=entries,
                    goal=encode("type", goal),
                    policy=policy(),
                    seed=str(seed),
                    accept_after=accept,
                    both=both,
                    recursive_guidance=recursive,
                    budget_ms=60000,
                    registry=reg,
                )
    yield request(
        "full_eager",
        entries=[],
        goal=encode("type", B),
        policy=policy(),
        seed="0",
        accept_after=1,
        both=True,
        recursive_guidance=False,
        budget_ms=0,
        registry=EMPTY_REG,
    )
    # Direct actual source iterator prefixes: the first literal must not
    # construct later application/conditional holes or consume random draws.
    for entries, goal, reg in (
        ([], B, EMPTY_REG),
        (ordinary_entries, I, EMPTY_REG),
        (recursive_entries, BOX, REG),
    ):
        for both in (True, False):
            for limit in (0, 1, 2, 4, 20):
                yield request(
                    "lazy_prefix",
                    entries=entries,
                    goal=encode("type", goal),
                    policy=policy(),
                    seed="7",
                    both=both,
                    limit=limit,
                    registry=reg,
                )
    # Full deterministic lazy enumeration: exact actual source fair queue,
    # including resumed siblings, never the randomized/constructor-first walk.
    for seed in (0, 7):
        for entries, goal, reg, accept, recursive in (
            ([], B, EMPTY_REG, 1, False),
            ([], B, EMPTY_REG, 4, False),
            (ordinary_entries, I, EMPTY_REG, 5, False),
            (recursive_entries, BOX, REG, 6, False),
            (recursive_entries, BOX, REG, 6, True),
            ([], ref(I, lit(True)), EMPTY_REG, 3, False),
        ):
            for both in (True, False):
                yield request(
                    "full_eager",
                    entries=entries,
                    goal=encode("type", goal),
                    policy=policy(),
                    seed=str(seed),
                    accept_after=accept,
                    both=both,
                    recursive_guidance=recursive,
                    budget_ms=60000,
                    lazy=True,
                    registry=reg,
                )
    yield request(
        "full_eager",
        entries=[],
        goal=encode("type", B),
        policy=policy(),
        seed="0",
        accept_after=1,
        both=True,
        recursive_guidance=False,
        budget_ms=0,
        lazy=True,
        registry=EMPTY_REG,
    )
    for seed in (0, 7):
        for lazy in (False, True):
            for entries, goal, reg, accept in (
                ([], B, EMPTY_REG, 3),
                (ordinary_entries, I, EMPTY_REG, 5),
                (recursive_entries, BOX, REG, 5),
            ):
                yield request(
                    "full_eager",
                    entries=entries,
                    goal=encode("type", goal),
                    policy=policy(),
                    seed=str(seed),
                    accept_after=accept,
                    both=True,
                    recursive_guidance=False,
                    budget_ms=60000,
                    registry=reg,
                    random=True,
                    lazy=lazy,
                )
    from llvm_cpu_differential import request as source_request

    for source in (
        "def f:Int:=?h;",
        "@minimize_size def f:Int:=?h;",
        "@minimize_size def f(x:Int):Int:=x+(?h:Int);",
        "@minimize_size def f:{v:Int|v=1}:=?h;",
    ):
        values = [
            T.Literal(True, B),
            T.If(T.Literal(True, B), integer(1), integer(2)),
            integer(1),
            integer(1),
            integer(2),
        ]
        q = source_request(source)
        q["op"] = "assessment"
        q["request"].update(kind="source", candidates=[term(v) for v in values], capacity=4, seed="7")
        yield q

    for source in (
        "def f:Bool:=?h;",
        "def f:{v:Int|v=37}:=?h;",
        "def f(x:Int):Int:=?h;",
        "def f(1 x:Int):Int:=?h;",
        "inductive Choice | a : Choice | b : Choice\ndef f:Choice:=?h;",
        "inductive Nat | zero : Nat | succ (prev:Nat) : Nat\ndef f:Nat:=?h;",
        "def f(n:{v:Int|v>=0}):Int decreasing_by [n] := ?h;",
    ):
        q = source_request(source)
        q["op"] = "assessment"
        q["request"].update(kind="source_full_eager", seed="7", both=True, budget_ms=60000)
        yield q

    for source in (
        "def f:Bool:=?h;",
        "def f:{v:Int|v=37}:=?h;",
        "def f(x:Int):Int:=?h;",
        "def f(1 x:Int):Int:=?h;",
        "inductive Choice | a : Choice | b : Choice\ndef f:Choice:=?h;",
        "inductive Nat | zero : Nat | succ (prev:Nat) : Nat\ndef f:Nat:=?h;",
        "def f(n:{v:Int|v>=0}):Int decreasing_by [n] := ?h;",
    ):
        q = source_request(source)
        q["op"] = "assessment"
        q["request"].update(kind="source_full_eager", seed="7", both=True, budget_ms=60000, lazy=True)
        yield q

    for lazy in (False, True):
        for source in (
            "def f:Bool:=?h;",
            "def f(1 x:Int):Int:=?h;",
            "inductive Nat | zero : Nat | succ (prev:Nat) : Nat\ndef f:Nat:=?h;",
        ):
            q = source_request(source)
            q["op"] = "assessment"
            q["request"].update(kind="source_full_eager", seed="7", both=True, budget_ms=60000, random=True, lazy=lazy)
            yield q

    # Actual source method selection: the goal is abstract, no ordinary
    # value can fabricate it; the supplied Convert dictionary is required.
    source = """class Convert (a:B) (b:B) where
        convert : (x:a) -> b;
        instance : Convert Int Bool where convert x := x > 0;
        def applyConvert [Convert a b] (x:a) : b := ?body;
        """
    for random in (False, True):
        for lazy in (False, True):
            q = source_request(source)
            q["op"] = "assessment"
            q["request"].update(
                kind="source_full_eager", seed="7", both=True, budget_ms=60000, lazy=lazy, random=random
            )
            q["typeclass_linked"] = "convert"
            yield q
    source = """inductive Box a | box (x:a) : (Box a)
        class Pointed (f:B -> B) where pure : forall a:B, (x:a) -> (f a);
        instance : Pointed Box where pure x := Box.box x;
        def wrap [Pointed f] (x:a) : (f a) := ?body;
        """
    for lazy in (False, True):
        q = source_request(source)
        q["op"] = "assessment"
        q["request"].update(kind="source_full_eager", seed="7", both=True, budget_ms=60000, lazy=lazy)
        q["typeclass_linked"] = "pure"
        yield q

    # Fixed alias candidates exercise the actual linked whole checker, QTT,
    # and bundled numeric/size evaluation without timing-dependent Pareto search.
    source = """class Squares (a:B) where sumSquares : (x:a) -> {r:a | r=x*x};
        instance : Squares Int where sumSquares x := x*x;
        @minimize_int(square 7)
        @minimize_size
        def square(x:Int):{r:Int|r=x*x}:=?body;
        """
    q = source_request(source)
    aliases = source_alias_candidates(q["request"], "sumSquares")
    q["op"] = "assessment"
    q["request"].update(
        kind="source", candidates=[term(t) for t in (integer(0), *aliases, aliases[0])], capacity=8, seed="7"
    )
    q["typeclass_linked"] = "sumSquares"
    yield q

    # Alias itself appears to be one ordinary variable, but after expansion
    # a call may consume the same linear argument twice. Whole-program QTT
    # must reject it before the complete checker sees the candidate.
    source = """class Combine (a:B) (b:B) where combine : (1 x:a) -> (1 y:a) -> b;
        def result [Combine a b] (1 x:a) (1 y:a) : b := ?body;
        """
    q = source_request(source)
    aliases = source_alias_candidates(q["request"], "combine")
    q["op"] = "assessment"
    q["request"].update(kind="source", candidates=[term(t) for t in aliases], capacity=8, seed="7")
    q["typeclass_linked"] = "combine"
    yield q

    from runtime_fitness_differential import corpus as fitness_corpus

    yield from fitness_corpus()
    from joint_assessment_differential import corpus as joint_corpus

    yield from joint_corpus()
    from single_search_differential import corpus as single_corpus

    yield from single_corpus()


class UI(SilentSynthesisUI):
    def __init__(self):
        self.events = []

    def register(self, solution, quality, elapsed_time, is_best):
        self.events.append((solution, quality, is_best))

    def register_front(self, front, elapsed):
        pass

    def progress(self, *args, **kwargs):
        pass


def assessments(candidates, validate, evaluate, has_goals, minimize, capacity, seed, get_count):
    import time

    search = TDSynSynthesizer("enumerative", seed, deduplicate=capacity is not None, dedup_capacity=capacity or 4096)
    search._has_goals = has_goals
    search._minimize = minimize
    ui = UI()
    front = []
    events = []
    early = None
    for p in candidates:
        before = (search.duplicates_skipped, get_count(), len(ui.events))
        front, early = search._try_complete(p, validate, evaluate, time.monotonic_ns(), ui, front)
        if early is not None:
            events.append({"status": "accepted", "term": term(early)})
            break
        if not p.is_complete():
            status = "incomplete"
        elif search.duplicates_skipped != before[0]:
            status = "duplicate"
        elif get_count() == before[1]:
            status = "ownership_rejected"
        else:
            assert len(ui.events) > before[2]
            value, quality, is_best = ui.events[-1]
            if isinstance(quality, list):
                events.append(
                    {
                        "status": "scored",
                        "term": term(value),
                        "score_bits": [bits(v) for v in quality],
                        "joined": is_best,
                    }
                )
                continue
            status = "invalid"
        events.append({"status": status})
    selected = early if early is not None else (pareto.pick_pareto_member(front, seed) if front else None)
    return {
        "events": events,
        "archive": report_front(front),
        "selected": term(selected) if selected is not None else None,
        "cache": {"duplicates_skipped": search.duplicates_skipped, "dedup_bypassed": search.dedup_bypassed},
    }


def observe_full(
    search, context, goal, validator, target, metadata, budget_ms, get_count, skip=None, selected_output=None
):
    from unittest.mock import patch
    from contextlib import nullcontext
    from aeon.synthesis.api import SynthesisNotSuccessful
    from aeon.synthesis.modules.tdsyn import synthesizer as synth
    from search_walk_differential import rng_witness

    events = []
    ui = UI()
    guided_pops = 0
    original = synth.heappop
    orig_complete = search._try_complete

    def observe_pop(heap):
        nonlocal guided_pops
        guided_pops += 1
        return original(heap)

    def observe_complete(p, validate, evaluate, start_time, ui, front):
        before = (search.duplicates_skipped, get_count(), len(ui.events))
        out, early = orig_complete(p, validate, evaluate, start_time, ui, front)
        if early is not None:
            events.append({"status": "accepted", "term": term(early)})
        elif not p.is_complete():
            events.append({"status": "incomplete"})
        elif search.duplicates_skipped != before[0]:
            events.append({"status": "duplicate"})
        elif get_count() == before[1]:
            events.append({"status": "ownership_rejected"})
        else:
            events.append({"status": "invalid"})
        return out, early

    skip_patch = patch.object(synth, "make_skip_fn", return_value=skip) if skip is not None else nullcontext()
    local_rng = []
    original_random = synth.random.Random

    def observe_random(*args, **kwargs):
        rng = original_random(*args, **kwargs)
        local_rng.append(rng)
        return rng

    rng_patch = (
        patch.object(synth.random, "Random", side_effect=observe_random) if search.mode == "random" else nullcontext()
    )
    with (
        patch.object(synth, "heappop", observe_pop),
        patch.object(search, "_try_complete", observe_complete),
        skip_patch,
        rng_patch,
    ):
        try:
            selected = search.synthesize(
                context, goal, validator, lambda _: [], target, metadata, budget=budget_ms / 1000, ui=ui
            )
        except SynthesisNotSuccessful:
            selected = None
    if selected_output is not None:
        selected_output.append(selected)
    result = normalize(
        {
            "report": {
                "events": events,
                "archive": [],
                "selected": term(selected) if selected is not None else None,
                "cache": {"duplicates_skipped": search.duplicates_skipped, "dedup_bypassed": search.dedup_bypassed},
            },
            "end": "accepted" if selected is not None else "budget",
            "iterations": search._iteration,
            "guided_pops": guided_pops,
            "random_witness": rng_witness(search._rng),
            "validated": get_count(),
        }
    )

    if search.mode == "random":
        result["walk_random_witness"] = rng_witness(local_rng[0]) if local_rng else None
    return result


def oracle(q):
    r = q["request"]
    kind = r["kind"]
    if kind == "source_single_search":
        from single_search_differential import oracle as single_oracle

        return single_oracle(q)
    if kind in ("source_joint", "source_joint_random"):
        from joint_assessment_differential import oracle as joint_oracle

        return joint_oracle(q)
    old = fresh_counter.counter
    fresh_counter.counter = 0
    token = inconclusive_evaluations.set(0)
    try:
        with CompilationSession().activate():
            install_registry(r.get("registry", {}))
            if kind == "sharing":
                original = decode("term", r["term"])
                value = (
                    constructors.prepare_candidate if r["validation_only"] else constructors.bind_constructor_arguments
                )(original)
                return {"changed": value is not original, "term": term(value), "fresh": str(fresh_counter.counter)}
            if kind in ("objective_vector", "bundled_fitness", "resource_backend", "resource_powercap"):
                from runtime_fitness_differential import oracle as fitness_oracle

                return fitness_oracle(r)
            if kind == "typed_keys":
                keys = []
                classes = []
                for raw in r["terms"]:
                    try:
                        key = _typed_key(decode("term", raw))
                    except (TypeError, RecursionError):
                        classes.append(None)
                        continue
                    if key not in keys:
                        keys.append(key)
                    classes.append(keys.index(key))
                return {"classes": classes}
            if kind == "pareto":
                front = []
                joined = []
                for c in r["candidates"]:
                    try:
                        front, b = pareto.update_pareto_front(
                            front, [float_of(v) for v in c["score_bits"]], decode("term", c["term"]), r["minimize"]
                        )
                        joined.append(b)
                    except ValueError:
                        joined.append(None)
                selected = pareto.pick_pareto_member(front, int(r["seed"])) if front else None
                return {
                    "joined": joined,
                    "archive": report_front(front),
                    "selected": term(selected) if selected is not None else None,
                }
            if kind == "size":
                sizes = []
                for raw in r["terms"]:
                    try:
                        sizes.append(expression_size(decode("term", raw)))
                    except InvalidIndividualException:
                        sizes.append(None)
                try:
                    fitness = make_size_evaluator(decode("term", r["program"]), decode("name", r["function"]))(
                        decode("term", r["completed"])
                    )[0]
                except (InvalidIndividualException, AttributeError):
                    fitness = None
                return {"sizes": sizes, "fitness": fitness}
            if kind == "lazy_prefix":
                import time
                from itertools import islice
                from aeon.synthesis.modules.tdsyn import synthesizer as synth
                from aeon.synthesis.modules.tdsyn.helpers import make_skip_fn
                from aeon.synthesis.modules.tdsyn.constraints import deadline
                from search_walk_differential import rng_witness

                context = ctx(r["entries"])
                goal = decode("type", r["goal"])
                pol = r["policy"]
                target = decode("name", pol["target"])
                skip = make_skip_fn(target, {target: {"recursion": pol["recursion"]}})
                search = TDSynSynthesizer(
                    "enumerative", int(r["seed"]), direction="both" if r["both"] else "backward", expansion="lazy"
                )
                synth.clear_tdsyn_caches()
                initial, _, _, holes = synth._peel_abstractions(goal, context)
                p = PartialAST(initial, holes, 0, expected_type=goal, context=context)
                start = fresh_counter.counter
                deadline_token = deadline.set(time.monotonic() + 5)
                try:
                    prefix = []
                    for expanded in islice(search._iter_expansions(p, holes[0], skip), r["limit"]):
                        prefix.append(
                            {
                                "term": term(expanded.term),
                                "depth": expanded.depth,
                                "holes": len(expanded.holes),
                                "fresh_delta": str(fresh_counter.counter - start),
                            }
                        )
                    return normalize({"prefix": prefix, "random_witness": rng_witness(search._rng)})
                finally:
                    deadline.reset(deadline_token)
            if kind == "full_eager":
                from aeon.synthesis.modules.tdsyn.helpers import make_skip_fn

                context = ctx(r["entries"])
                goal = decode("type", r["goal"])
                pol = r["policy"]
                target = decode("name", pol["target"])
                metadata = {target: {"recursion": pol["recursion"]}}
                excluded = {decode("name", name) for name in pol["unavailable"]}
                base = make_skip_fn(target, metadata)

                def skip(name):
                    return name in excluded or base(name)

                search = TDSynSynthesizer(
                    "random" if r.get("random") else "enumerative",
                    int(r["seed"]),
                    direction="both" if r["both"] else "backward",
                    expansion="lazy" if r.get("lazy") else "eager",
                )
                search._recursive_guidance = r["recursive_guidance"]
                count = 0

                def validate(candidate):
                    nonlocal count
                    count += 1
                    return count >= r["accept_after"]

                return observe_full(
                    search, context, goal, validate, target, metadata, r["budget_ms"], lambda: count, skip
                )
            if kind in ("source", "source_full_eager"):
                from aeon.facade.driver import AeonDriver, AeonConfig
                from aeon.synthesis.identification import incomplete_functions_and_holes, get_holes_info
                from aeon.synthesis.fitness_eval import without_main_placeholder, make_bundled_fitness_evaluator
                from aeon.synthesis.entrypoint import make_validator
                from aeon.synthesis.qtt import QTTValidator
                from aeon.synthesis.modules.tdsyn.worklist import substitute_holes_map

                cwd = os.getcwd()
                try:
                    os.chdir(r["cwd"])
                    driver = AeonDriver(AeonConfig("none", SilentSynthesisUI(), 0, no_main=True, check_only=True))
                    errors = driver.parse(r["path"])
                    if errors:
                        return {"error": "SourceRejected", "reason": str(errors)}
                    with driver.session.activate():
                        program = without_main_placeholder(driver.core)
                        context = driver.typing_ctx
                        targets = incomplete_functions_and_holes(context, program)
                        [(fun, [name])] = targets
                        goal, local = get_holes_info(context, program, Y.Top(), targets, refined_types=True)[name]

                        def replace_candidate(candidate):
                            return substitute_holes_map(program, {name: candidate})

                        validator = QTTValidator(
                            make_validator(context, replace_candidate, driver.metadata), replace_candidate, context
                        )
                        if kind == "source_full_eager":
                            search = TDSynSynthesizer(
                                "random" if r.get("random") else "enumerative",
                                int(r["seed"]),
                                direction="both" if r["both"] else "backward",
                                expansion="lazy" if r.get("lazy") else "eager",
                            )
                            from time import monotonic
                            from aeon.synthesis.typeclasses import prepare_typeclass_components
                            from aeon.optimization.normal_form import simplify_boolean_conditionals

                            from aeon.synthesis.scope import shadow_fitness_helpers, without_excluded_names

                            local = without_excluded_names(shadow_fitness_helpers(local, driver.metadata))
                            prepared_at = monotonic()
                            components = prepare_typeclass_components(
                                local,
                                goal,
                                exclude=frozenset({fun}),
                                deadline=prepared_at + r["budget_ms"] / 1000,
                            )
                            remaining_ms = max(0, r["budget_ms"] - 1000 * (monotonic() - prepared_at))
                            local = search.prepare_context(components.context, program, fun, driver.metadata)
                            count = 0
                            actual_validate = validator.validate

                            def count_validate(candidate):
                                nonlocal count
                                count += 1
                                return actual_validate(components.expand(candidate))

                            validator = QTTValidator(
                                count_validate,
                                lambda candidate: replace_candidate(components.expand(candidate)),
                                context,
                            )
                            selected_output = []
                            result = observe_full(
                                search,
                                local,
                                goal,
                                validator,
                                fun,
                                driver.metadata,
                                remaining_ms,
                                lambda: count,
                                selected_output=selected_output,
                            )
                            if components.definitions and result["report"]["selected"] is not None:
                                # Observe the backend trace raw; final entrypoint result expands the alias.
                                selected = result["report"]["selected"]
                                # observe_full normalizes locations; preserve the real selected term separately.
                                raw = selected_output[0]
                                if raw is not None:
                                    if actual_validate(components.expand(raw)):
                                        result["report"]["selected"] = normalize(
                                            term(simplify_boolean_conditionals(components.expand(raw)))
                                        )
                                    else:
                                        result["report"]["selected"] = None
                                else:
                                    raise AssertionError(f"missing raw selected for {selected}")
                            result.pop("validated", None)
                            return result
                        from aeon.synthesis.pbt.runner import property_corpora_for_target, make_property_fitness
                        from aeon.synthesis.decorators import Goal

                        goals = list(driver.metadata.get(fun, {}).get("goals", []))
                        for entry in driver.metadata.values():
                            for objective in entry.get("goals", []):
                                if objective.kind != "size" and objective not in goals:
                                    goals.append(objective)
                        driver.prepare_execution()
                        corpora = property_corpora_for_target(
                            context,
                            program,
                            driver.metadata,
                            fun,
                            {fun},
                            constructor_names=driver.constructor_names,
                            evaluation_ctx=driver.evaluation_ctx,
                        )
                        goals.extend(Goal(True, 1, corpus.spec.name, "property") for corpus in corpora)
                        properties = [make_property_fitness(c, driver.evaluation_ctx, target=fun) for c in corpora]
                        score = make_bundled_fitness_evaluator(goals, driver.evaluation_ctx, fun, program, properties)
                        from aeon.synthesis.typeclasses import prepare_typeclass_components
                        from aeon.optimization.normal_form import simplify_boolean_conditionals

                        from aeon.synthesis.scope import shadow_fitness_helpers, without_excluded_names

                        local = without_excluded_names(shadow_fitness_helpers(local, driver.metadata))
                        components = prepare_typeclass_components(local, goal, exclude=frozenset({fun}))
                        local = components.context
                        actual_validate = validator.validate
                        validator = QTTValidator(
                            lambda candidate: actual_validate(components.expand(candidate)),
                            lambda candidate: replace_candidate(components.expand(candidate)),
                            context,
                        )
                        count = 0

                        def validate(candidate):
                            nonlocal count
                            count += 1
                            return validator(candidate)

                        candidates = [
                            PartialAST(
                                decode("term", raw),
                                [],
                                0,
                                expected_type=goal,
                                context=local,
                                check_sketch=validator.feasible,
                            )
                            for raw in r["candidates"]
                        ]
                        report = assessments(
                            candidates,
                            validate,
                            lambda candidate: score(replace_candidate(components.expand(candidate))),
                            bool(goals),
                            pareto.minimize_flags_from_goals(goals),
                            r["capacity"],
                            int(r["seed"]),
                            lambda: count,
                        )
                        if components.definitions and report["selected"] is not None:
                            expanded = components.expand(decode("term", report["selected"]))
                            report["selected"] = (
                                term(simplify_boolean_conditionals(expanded)) if actual_validate(expanded) else None
                            )
                        if r.get("resource"):
                            from runtime_fitness_differential import resource_indices

                            return normalize({"report": report, "resource_indices": resource_indices(goals)})
                        return normalize({"report": report})
                finally:
                    os.chdir(cwd)

            count = 0

            def validate(candidate):
                nonlocal count
                f = r["feedback"][count]
                count += 1
                mode = f["validate"]
                if mode == "error":
                    raise InvalidIndividualException()
                if mode == "watchdog":
                    raise EvaluationWatchdogExpired()
                if mode == "uncertain":
                    current_session().state(VerificationState).inconclusive_queries += 1
                return mode == "valid"

            def evaluate(candidate):
                f = r["feedback"][count - 1]
                mode = f.get("evaluation", "")
                if mode == "error":
                    raise InvalidIndividualException()
                if mode == "watchdog":
                    raise EvaluationWatchdogExpired()
                if mode == "uncertain":
                    inconclusive_evaluations.set(inconclusive_evaluations.get() + 1)
                return [float_of(v) for v in f.get("score_bits", [])]

            if kind == "assess":
                context = ctx(r["entries"])
                candidates = [decode_partial(p, context) for p in r["candidates"]]
                report = assessments(
                    candidates,
                    validate,
                    evaluate,
                    r["has_goals"],
                    r["minimize"],
                    r["capacity"],
                    int(r["seed"]),
                    lambda: count,
                )
                return {"report": report, "validated": count, "fresh": str(fresh_counter.counter)}
            if kind == "drive":
                from aeon.synthesis.modules.native_search import drive_candidates
                from aeon.synthesis.decorators import Goal
                from types import SimpleNamespace

                goals = [Goal(m, 1, FUN, "size") for m in r["minimize"]]
                backend = SimpleNamespace(pareto_front=[])
                selected = drive_candidates(
                    iter(decode("term", v) for v in r["candidates"]),
                    validate,
                    evaluate,
                    FUN,
                    {FUN: {"goals": goals}},
                    0 if r["zero_budget"] else 10,
                    UI(),
                    int(r["seed"]),
                    backend,
                )
                return {
                    "report": {
                        "assessed": count,
                        "selected": term(selected) if selected is not None else None,
                        "archive": report_front(backend.pareto_front),
                    },
                    "validated": count,
                }
            raise AssertionError(kind)
    finally:
        fresh_counter.counter = old
        inconclusive_evaluations.reset(token)


def compare(q, native):
    if method := q.get("typeclass_linked"):
        report = native["full"]["report"] if "full" in native else native["report"]
        assert report["selected"] is not None, (method, native)
        selected = repr(report["selected"])
        assert "_method_" not in selected and method in selected, (method, selected)
        statuses = [event["status"] for event in report["events"]]
        if method == "sumSquares":
            assert statuses == ["invalid", "scored", "duplicate"], native
            assert report["archive"][0]["score_bits"] == [bits(49.0), bits(6.0)], native
        elif method == "combine":
            assert statuses == ["ownership_rejected", "accepted"], native
        else:
            assert statuses[-1] == "accepted", native
    expected = oracle(q)
    if q["request"]["kind"] in ("objective_vector", "bundled_fitness"):
        from runtime_fitness_differential import normalize_native, compare_resource

        return compare_resource(q["request"], normalize_native(q["request"], native), expected)
    if q["request"]["kind"] in ("resource_backend", "resource_powercap"):
        from runtime_fitness_differential import compare_resource

        return compare_resource(q["request"], native, expected)
    if q["request"]["kind"] == "source_single_search":
        assert "report" in native, (q, native)
        report = native["report"]
        event_scores = [e["score_bits"] for e in report["events"]]
        case = q["single_case"]
        if case in ("require", "require_only"):
            assert None in event_scores and any(s is not None for s in event_scores), report
            assert report["selected"] is not None, report
            if case == "require_only":
                assert event_scores[-1] == [] and native["end"] == "first_valid", native
        if case in ("convert", "consume"):
            assert report["selected"] is not None and "_method_" not in repr(report["selected"]), report
            assert "_inst" in repr(report["selected"]), report
        if case in ("property", "example"):
            assert all(s is not None for s in event_scores), report
            assert any(any(float_of(v) != 0.0 for v in s) for s in event_scores), report
        if case == "bounded":
            assert report["cache"]["hits"] > 0, report
        if case == "zero_budget":
            if q["request"]["random"]:
                assert native["attempts"] == 0 and not event_scores, native
            else:
                assert len(event_scores) == 1 and native["end"] == "first_valid", native
        if case == "external_goal":
            assert len(report["goals"]) == 1 and report["selected"] is not None, report
        return normalize(native), expected
    if q["request"]["kind"] == "source_joint_random":
        report = native["report"]
        case = q.get("joint_random_case")
        if case == "restart":
            assert native["attempts"] > len(report["events"]) == q["request"]["limit"], native
        if case in ("consume", "convert"):
            assert report["selected"] is not None, report
            assert "_method_" not in repr(report["selected"]), report
        if case == "require":
            assert any(event["score_bits"] is None for event in report["events"]), report
            assert any(event["score_bits"] is not None for event in report["events"]), report
        return normalize(native), expected
    if q["request"]["kind"] == "source_joint":
        report = native["report"]
        event_scores = [event["score_bits"] for event in report["events"]]
        case = q.get("joint_case")
        if case == "convert":
            assert event_scores == [None, None, []], report
            assert "_method_" not in repr(report["selected"]), report
            assert "_inst1" in repr(report["selected"][0]) and "_inst2" in repr(report["selected"][1]), report
        elif case == "consume":
            assert event_scores[:2] == [None, None] and all(s == [bits(7.0)] for s in event_scores[2:]), report
            assert "_method_" not in repr(report["selected"]), report
        elif case == "bounded_cnf":
            assert event_scores[0] is None and event_scores[1:] == [[bits(1.0), bits(1.0)]] * 3, report
        elif case == "constructors":
            assert event_scores == [
                [bits(5.0), bits(3.0)],
                [bits(5.0), bits(3.0)],
                [bits(1.0), bits(3.0)],
                [bits(1.0), bits(1.0)],
            ], report
        elif case == "csv_example":
            assert all(s is not None for s in event_scores), report
            assert any(any(float_of(v) != 0.0 for v in s) for s in event_scores), report
        elif case == "typed_key":
            assert event_scores[0] is None and event_scores[1] is not None, report
            assert report["cache"]["misses"] == 3, report
        return normalize(native), expected
    if q["request"]["kind"] in ("source", "lazy_prefix"):
        actual = normalize(native)
        if q["request"].get("resource"):
            from runtime_fitness_differential import mask_resource_scores

            indices = expected.pop("resource_indices")
            assert indices
            for data in (actual, expected):
                mask_resource_scores(data, indices)
        return actual, expected
    if q["request"]["kind"] in ("full_eager", "source_full_eager") and "full" in native:
        full = native["full"]
        actual = {
            "report": full["report"],
            "end": full["end"],
            "iterations": full["stats"]["iterations"],
            "guided_pops": full["stats"]["guided_pops"],
            "random_witness": str(full["random_witness"]),
        }
        if "validated" in native:
            actual["validated"] = native["validated"]
        if q["request"].get("random"):
            actual["walk_random_witness"] = (
                str(full["walk_random_witness"]) if full["walk_random_witness"] is not None else None
            )
        return normalize(actual), expected
    return native, expected
