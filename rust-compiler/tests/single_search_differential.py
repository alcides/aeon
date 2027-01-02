"""Actual ordinary random/FIFO source entrypoint, not TDSyn or fixed terms."""

import os
from itertools import islice
from unittest.mock import patch

from aeon.compilation.session import CompilationSession
from aeon.facade.driver import AeonDriver, AeonConfig
from aeon.synthesis import entrypoint
from aeon.synthesis.fitness_eval import without_main_placeholder
from aeon.synthesis.identification import incomplete_functions_and_holes
from aeon.synthesis.modules import random_search, enumerative
from aeon.synthesis.modules.native_search import drive_candidates
from aeon.synthesis.typecheck_cache import TypecheckingCache
from aeon.synthesis.uis.api import SilentSynthesisUI
from aeon.utils.name import fresh_counter
from ast_differential import encode
from decorator_differential import metadata_wire
from joint_assessment_differential import bits, term
from llvm_cpu_differential import request as source_request
from search_components_differential import normalize


def corpus():
    cases = [
        ("def f:{v:Int|v=7}:=?body;", 6, "first"),
        ("@minimize_size def f:Int:=?body;", 8, "size"),
        ("@minimize_size @minimize_int(f*f) def f:Int:=?body;", 8, "numeric"),
        ("@require(f=1) @minimize_size def f:Int:=?body;", 12, "require"),
        ("@require(f=1) def f:Int:=?body;", 12, "require_only"),
        ("def f(x:Int):Bool:=?body; @property(4) def p(x:Int):Bool:=f x = (x>0);", 6, "property"),
        (
            "class Convert (a:B) (b:B) where convert : (x:a) -> b; "
            "instance : Convert Int Bool where convert x := x>0; "
            "def f [Convert a b] (x:a):b:=?body;",
            6,
            "convert",
        ),
        (
            "class Consume (a:B) where consume : (1 x:a) -> Int; "
            "@minimize_size def result [Consume a] (1 x:a):Int:=?body;",
            6,
            "consume",
        ),
        ("inductive Nat | zero : Nat | succ (prev:Nat) : Nat\n@minimize_size def f:Nat:=?body;", 6, "constructors"),
        ("@bounded_cnf(1) @minimize_size def f(x:Bool):Bool:=?body;", 6, "bounded"),
        ("@example(f 0 = 1) def f(x:Int):Int:=?body;", 6, "example"),
    ]
    for random in (False, True):
        for source, limit, label in cases:
            q = source_request(source)
            q["op"] = "assessment"
            q["request"].update(
                kind="source_single_search",
                random=random,
                seed="7",
                budget_ms=120_000,
                max_steps=4096,
                max_worklist=65536,
                limit=limit,
            )
            q["single_case"] = label
            yield q
        for limit, budget_ms in ((0, 120_000), (5, 0)):
            q = source_request("def f:Int:=?body;")
            q["op"] = "assessment"
            q["request"].update(
                kind="source_single_search",
                random=random,
                seed="7",
                budget_ms=budget_ms,
                max_steps=4096,
                max_worklist=65536,
                limit=limit,
            )
            q["single_case"] = "empty" if limit == 0 else "zero_budget"
            yield q
    q = source_request("def f:Int:=?body; @minimize_int(f*f) def benchmark:Int:=0;")
    q["op"] = "assessment"
    q["request"].update(
        kind="source_single_search",
        random=False,
        seed="7",
        budget_ms=120_000,
        max_steps=4096,
        max_worklist=65536,
        limit=6,
    )
    q["single_case"] = "external_goal"
    yield q


class UI(SilentSynthesisUI):
    def __init__(self):
        self.events = []

    def register(self, solution, quality, elapsed_time, is_best):
        self.events.append(
            {
                "terms": [term(solution)],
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
            assert not driver.parse(r["path"]), q
            with driver.session.activate():
                driver.prepare_execution()
                program = without_main_placeholder(driver.core)
                ctx = driver.typing_ctx
                targets = incomplete_functions_and_holes(ctx, program)
                assert len(targets) == 1 and len(targets[0][1]) == 1, targets
                fun, names = targets[0]
                module = random_search if r["random"] else enumerative
                backend = random_search.RandomSearchSynthesizer if r["random"] else enumerative.EnumerativeSynthesizer
                attempts = 0
                expanded = 0
                state = {}
                cache = TypecheckingCache()
                original_sample = random_search.sample_one
                original_expansion = enumerative.expansions_for_hole

                def observe_sample(*args, **kwargs):
                    nonlocal attempts
                    attempts += 1
                    return original_sample(*args, **kwargs)

                def observe_expansion(*args, **kwargs):
                    nonlocal expanded
                    expanded += 1
                    return original_expansion(*args, **kwargs)

                def prefix_driver(candidates, validate, evaluate, fun_name, metadata, budget, ui, seed, **kwargs):
                    state["goals"] = metadata_wire({fun_name: {"goals": metadata.get(fun_name, {}).get("goals", [])}})[
                        "functions"
                    ][0][1]["goals"]
                    return drive_candidates(
                        islice(candidates, r["limit"]),
                        validate,
                        evaluate,
                        fun_name,
                        metadata,
                        budget,
                        ui,
                        seed,
                        **kwargs,
                    )

                search = backend(seed=int(r["seed"]))
                with (
                    patch.object(entrypoint, "TypecheckingCache", return_value=cache),
                    patch.object(module, "drive_candidates", prefix_driver),
                    patch.object(random_search, "sample_one", observe_sample),
                    patch.object(enumerative, "expansions_for_hole", observe_expansion),
                ):
                    result = entrypoint.synthesize_holes(
                        ctx,
                        driver.evaluation_ctx,
                        program,
                        targets,
                        driver.metadata,
                        search,
                        r["budget_ms"] / 1000,
                        ui,
                        5,
                        driver.constructor_names,
                    )
                selected = result[names[0]]
                result = {
                    "report": {
                        "names": [encode("name", names[0])],
                        "goals": state["goals"],
                        "events": ui.events,
                        "selected": None if selected is None else [term(selected)],
                        "archive": [
                            {"score_bits": [bits(v) for v in score], "term": [term(t)]}
                            for score, t in search.pareto_front
                        ],
                        "cache": {k: getattr(cache, k) for k in ("hits", "misses", "bypassed", "inconclusive")},
                    },
                    "attempts": attempts,
                    "expanded": expanded,
                    "end": (
                        "first_valid"
                        if selected is not None and not search.pareto_front
                        else "budget"
                        if r["budget_ms"] == 0 and r["limit"]
                        else "prefix_limit"
                        if len(ui.events) == r["limit"]
                        else "exhausted"
                    ),
                }
                return normalize(result)
    finally:
        os.chdir(cwd)
        fresh_counter.counter = old
