"""Fixed products fed to actual source joint entrypoint and native search."""

import os
from unittest.mock import patch
from itertools import islice

from aeon.compilation.session import CompilationSession
from aeon.core import terms as T, types as Y
from aeon.core.equality import core_type_equality
from aeon.facade.driver import AeonDriver, AeonConfig
from aeon.synthesis import entrypoint
from aeon.synthesis.identification import incomplete_functions_and_holes, get_holes_info
from aeon.synthesis.fitness_eval import without_main_placeholder
from aeon.synthesis.joint import JointCandidate
from aeon.synthesis.modules.random_search import RandomSearchSynthesizer
from aeon.synthesis.modules.native_search import drive_candidates
from aeon.synthesis.scope import shadow_fitness_helpers, without_excluded_names
from aeon.synthesis.typeclasses import prepare_typeclass_components, _shape
from aeon.synthesis.uis.api import SilentSynthesisUI
from aeon.synthesis.typecheck_cache import TypecheckingCache
from aeon.utils.name import fresh_counter, Name
from ast_differential import encode, decode
from decorator_differential import metadata_wire
from llvm_cpu_differential import request as source_request
from search_components_differential import normalize


def term(t):
    return encode("term", t)


def integer(i):
    return T.Literal(i, Y.t_int)


def boolean(b):
    return T.Literal(b, Y.t_bool)


def bits(v):
    import struct

    return str(int.from_bytes(struct.pack("!d", float(v)), "big"))


def request(source, candidates, seed=7):
    q = source_request(source)
    q["op"] = "assessment"
    q["request"].update(kind="source_joint", seed=str(seed), candidates=[[term(t) for t in p] for p in candidates])
    return q


def site_terms(q, method=None, variables=()):
    """Derive actual source local aliases (not guessed binder identities)."""
    r = q["request"]
    old, cwd = fresh_counter.counter, os.getcwd()
    try:
        fresh_counter.counter = 0
        os.chdir(r["cwd"])
        driver = AeonDriver(AeonConfig("none", SilentSynthesisUI(), 0, no_main=True, check_only=True))
        assert not driver.parse(r["path"])
        with driver.session.activate():
            program = without_main_placeholder(driver.core)
            context = driver.typing_ctx
            targets = incomplete_functions_and_holes(context, program)
            info = get_holes_info(context, program, Y.Top(), targets, refined_types=True)
            excluded = frozenset(fun for fun, _ in targets)
            result = []
            for fun, names in targets:
                for name in names:
                    goal, local = info[name]
                    if method is None:
                        result.append({v.name: T.Var(v) for v, _ in local.vars() if v.name in variables})
                        continue
                    scope = without_excluded_names(shadow_fitness_helpers(local, driver.metadata))
                    components = prepare_typeclass_components(scope, goal, exclude=excluded, owner=fun)
                    exact = [
                        T.Var(n)
                        for n in components.definitions
                        if n.name.startswith(f"_method_{method}_")
                        and core_type_equality(_shape(components.context.type_of(n)), _shape(goal))
                    ]
                    assert exact, (method, name, goal, list(components.definitions))
                    result.append(exact[0])
            return result
    finally:
        os.chdir(cwd)
        fresh_counter.counter = old


def random_corpus():
    # Finite prefixes bound only the actual iterator, not the validation or
    # selection. The real source backend still owns sampling and the RNG.
    examples = [
        ("def f:{v:Int|v=7}:=?a; def g:Bool:=?b;", 7, 6),
        ("@minimize_size def f:Int:=?a; @minimize_size def g:Int:=?b;", 7, 6),
        ("@minimize_size def f:Int:=?a; @minimize_size def g:Int:=?b;", 3, 5),
        ("def x:Int:=?hx; @minimize_int(x+y) @maximize_int(y) def y:Int:=?hy;", 7, 5),
        ("def a:Int:=?ha; @require(a+b=2) @maximize_int(b) def b:Int:=?hb;", 7, 8),
        ("def f(x:Int):Bool:=?hf; def g(x:Int):Bool:=?hg; @property(4) def relational(x:Int):Bool:=f x = g x;", 7, 6),
        (
            "class Convert (a:B) (b:B) where convert : (x:a) -> b; "
            "instance : Convert Int Bool where convert x := x>0; "
            "def f [Convert a b] (x:a):b:=?first; def g [Convert a b] (y:a):b:=?second;",
            7,
            5,
        ),
        (
            "class Consume (a:B) where consume : (1 x:a) -> Int; "
            "@minimize_size def result [Consume a] (1 x:a):Int:=(?first:Int)+(?second:Int);",
            7,
            6,
        ),
        (
            "inductive Choice | a : Choice | b : Choice\n@minimize_size def f:Choice:=?a; @minimize_size def g:Choice:=?b;",
            7,
            5,
        ),
        (
            'linear type Res\ndef use_res (1 r:Res):Int := native "0"; '
            "@minimize_size def f (1 r:Res):Int := (?a : Int) + use_res (?b : Res);",
            7,
            8,
        ),
    ]
    for source, seed, limit in examples:
        q = source_request(source)
        q["op"] = "assessment"
        q["request"].update(
            kind="source_joint_random", seed=str(seed), budget_ms=120_000, max_attempts=4096, limit=limit
        )
        if source.startswith("linear type Res"):
            q["joint_random_case"] = "restart"
        elif "@require" in source:
            q["joint_random_case"] = "require"
        elif "class Consume" in source:
            q["joint_random_case"] = "consume"
        elif "class Convert" in source:
            q["joint_random_case"] = "convert"
        yield q
    for limit, budget_ms in ((0, 120_000), (5, 0)):
        q = source_request("def f:Int:=?a; def g:Bool:=?b;")
        q["op"] = "assessment"
        q["request"].update(kind="source_joint_random", seed="7", budget_ms=budget_ms, max_attempts=4096, limit=limit)
        yield q


def corpus():
    i, b = integer, boolean
    open_term = T.Hole(Name("unfilled", 0))

    def cond(t, e):
        return T.If(b(True), t, e)

    for seed in (0, 7):
        yield request(
            "def f:{v:Int|v=7}:=?a; def g:Bool:=?b;",
            [(i(7),), (open_term, b(True)), (i(0), b(True)), (i(7), i(0)), (i(7), b(False)), (i(7), b(True))],
            seed,
        )
        yield request(
            "@minimize_size def f:Int:=?a; @minimize_size def g:Int:=?b;",
            [
                (b(True), i(0)),
                (cond(i(2), i(3)), i(0)),
                (i(2), cond(i(2), i(3))),
                (i(2), i(0)),
                (i(2), i(0)),
                (i(2), i(1)),
            ],
            seed,
        )
        yield request(
            "def x:Int:=?hx; @minimize_int(x+y) @maximize_int(y) def y:Int:=?hy;",
            [(i(2), i(3)), (i(3), i(3)), (i(1), i(5)), (i(2), i(3)), (i(0), i(1))],
            seed,
        )
        yield request(
            "def a:Int:=?ha; @require(a+b=1) def b:Int:=?hb;",
            [(i(0), i(0)), (i(1), i(1)), (i(0), i(0)), (i(1), i(0)), (i(0), i(1))],
            seed,
        )
        yield request(
            "def a:Int:=?ha; @require(a+b=1) @maximize_int(b) def b:Int:=?hb;",
            [(i(0), i(0)), (i(1), i(0)), (i(1), i(1)), (i(0), i(1)), (i(0), i(1))],
            seed,
        )
        yield request(
            "def f(x:Int):Bool:=?hf; def g(x:Int):Bool:=?hg; @property(4) def relational(x:Int):Bool:=f x = g x;",
            [(b(True), b(False)), (b(False), b(True)), (b(True), b(True)), (b(True), b(True)), (b(False), b(False))],
            seed,
        )
    yield request("def f:Int:=?a; def g:Int:=?b;", [(), (i(1),), (open_term, i(1)), (b(True), i(1))])
    yield request("def f:Int:=?a; def g:Int:=?b;", [])
    # Per-hole lexical aliases must not cross from one owner's dictionary to another.
    q = request(
        "class Convert (a:B) (b:B) where convert : (x:a) -> b; "
        "instance : Convert Int Bool where convert x := x>0; "
        "def f [Convert a b] (x:a):b:=?first; def g [Convert a b] (y:a):b:=?second;",
        [],
    )
    a, c = site_terms(q, "convert")
    q["request"]["candidates"] = [[term(t) for t in pair] for pair in ((a, a), (c, a), (a, c))]
    q["joint_case"] = "convert"
    yield q
    q = request(
        "class Consume (a:B) where consume : (1 x:a) -> Int; "
        "@minimize_size def result [Consume a] (1 x:a):Int:=(?first:Int)+(?second:Int);",
        [],
    )
    a, c = site_terms(q, "consume")
    q["request"]["candidates"] = [
        [term(t) for t in pair] for pair in ((a, c), (i(0), i(0)), (a, i(1)), (a, i(1)), (i(1), c))
    ]
    q["joint_case"] = "consume"
    yield q
    # Whole bounded CNF gate with a real local variable and valid/invalid
    # Boolean expression shapes; size goals force the guarded scoring path.
    q = request(
        "@bounded_cnf(1) @minimize_size def f(x:Bool):Bool:=?hf; @minimize_size def g(y:Bool):Bool:=?hg;",
        [],
    )
    x, y = site_terms(q, variables=("x", "y"))
    pairs = [(cond(x["x"], b(False)), y["y"]), (x["x"], y["y"]), (x["x"], y["y"]), (b(True), b(False))]
    q["request"]["candidates"] = [[term(t) for t in pair] for pair in pairs]
    q["joint_case"] = "bounded_cnf"
    yield q
    # Validation-only constructor sharing must not change actual size scores,
    # including repetitions of the same original full product.
    q = request(
        "inductive Nat | zero : Nat | succ (prev:Nat) : Nat\n"
        "@minimize_size def f:Nat := ?left; @minimize_size def g:Nat := ?right;",
        [],
    )
    a, c = site_terms(q, variables=("Nat_zero", "Nat_succ"))
    zero, succ = a["Nat_zero"], a["Nat_succ"]
    nested = T.Application(succ, T.Application(succ, zero))
    other = T.Application(c["Nat_succ"], c["Nat_zero"])
    pairs = [(nested, other), (nested, other), (zero, other), (zero, c["Nat_zero"])]
    q["request"]["candidates"] = [[term(t) for t in pair] for pair in pairs]
    q["joint_case"] = "constructors"
    yield q
    # CSV/example are scores for optimizing native-search backends, not
    # mandatory checks. Both nonzero and zero observations are admissible.
    q = request(
        r'@csv_data("0,1\n1,2") def f(x:Int):Int:=?hf; '
        "@example(f 0 = g 0) def g(y:Int):Int:=?hg;",
        [(i(0), i(1)), (i(1), i(1)), (i(1), i(0)), (i(1), i(1)), (i(2), i(2))],
    )
    q["joint_case"] = "csv_example"
    yield q
    # Same expression, different annotation: the proof cache must not
    # conflate a well-typed candidate with an incompatible one.
    q = request(
        "@minimize_size def f:Int:=?a; @minimize_size def g:Int:=?b;",
        [
            (T.Annotation(i(0), Y.t_bool), i(1)),
            (T.Annotation(i(0), Y.t_int), i(1)),
            (T.Annotation(i(0), Y.t_int), i(1)),
            (i(0), i(1)),
        ],
    )
    q["joint_case"] = "typed_key"
    yield q
    yield from random_corpus()


class UI(SilentSynthesisUI):
    def __init__(self):
        self.events = []

    def register(self, solution, quality, elapsed_time, is_best):
        self.events.append(
            {
                "terms": [term(t) for t in solution.terms],
                "score_bits": None if quality == "Invalid" else [bits(v) for v in quality],
                "joined": is_best,
            }
        )

    def register_front(self, front, elapsed_time):
        pass

    def progress(self, *args, **kwargs):
        pass


def oracle(q):
    r = q["request"]
    old, cwd = fresh_counter.counter, os.getcwd()
    try:
        fresh_counter.counter = 0
        os.chdir(r["cwd"])
        with CompilationSession().activate():
            ui = UI()
            driver = AeonDriver(AeonConfig("none", ui, 0, no_main=True, check_only=True))
            assert not driver.parse(r["path"])
            with driver.session.activate():
                driver.prepare_execution()
                program = without_main_placeholder(driver.core)
                ctx = driver.typing_ctx
                targets = incomplete_functions_and_holes(ctx, program)
                candidates = [JointCandidate(tuple(decode("term", t) for t in p)) for p in r.get("candidates", [])]
                is_random = r["kind"] == "source_joint_random"
                from aeon.synthesis.modules import random_search

                attempts = 0
                position = 0
                hole_count = sum(len(names) for _, names in targets)
                original_site = random_search.iter_random_candidates

                def observe_site(*args, **kwargs):
                    nonlocal attempts, position
                    if position == 0:
                        attempts += 1
                    candidate = next(original_site(*args, **kwargs), None)
                    if candidate is None:
                        position = 0
                    else:
                        position = (position + 1) % hole_count
                        yield candidate

                def prefix_driver(candidates, *args, **kwargs):
                    return drive_candidates(islice(candidates, r["limit"]), *args, **kwargs)

                state = {}
                cache = TypecheckingCache()

                class Fixed(RandomSearchSynthesizer):
                    def synthesize_joint(self, holes, validate, evaluate, fun_name, metadata, budget, ui):
                        state["names"] = [encode("name", h.name) for h in holes]
                        state["goals"] = metadata_wire(metadata)["functions"][-1][1]["goals"]
                        if is_random:
                            with (
                                patch.object(random_search, "iter_random_candidates", observe_site),
                                patch.object(random_search, "drive_candidates", prefix_driver),
                            ):
                                return super().synthesize_joint(
                                    holes, validate, evaluate, fun_name, metadata, budget, ui
                                )
                        return drive_candidates(
                            iter(candidates),
                            validate,
                            evaluate,
                            fun_name,
                            metadata,
                            budget,
                            ui,
                            self.seed,
                            backend=self,
                        )

                search = Fixed(seed=int(r["seed"]))
                with patch.object(entrypoint, "TypecheckingCache", return_value=cache):
                    result = entrypoint._synthesize_joint(
                        ctx,
                        driver.evaluation_ctx,
                        program,
                        targets,
                        driver.metadata,
                        search,
                        r.get("budget_ms", 120_000) / 1000,
                        ui,
                        5,
                        driver.constructor_names,
                    )
                selected = None if any(v is None for v in result.values()) else [term(v) for v in result.values()]
                archive = [
                    {"score_bits": [bits(v) for v in score], "term": [term(t) for t in product.terms]}
                    for score, product in search.pareto_front
                ]
                result = {
                    "report": {
                        **state,
                        "events": ui.events,
                        "selected": selected,
                        "archive": archive,
                        "cache": {k: getattr(cache, k) for k in ("hits", "misses", "bypassed", "inconclusive")},
                    }
                }
                if is_random:
                    if r["budget_ms"] == 0 and r["limit"]:
                        end = "budget"
                    elif selected is not None and not state["goals"]:
                        end = "first_valid"
                    else:
                        end = "prefix_limit"
                    result.update(attempts=attempts, end=end)
                return normalize(result)
    finally:
        os.chdir(cwd)
        fresh_counter.counter = old
