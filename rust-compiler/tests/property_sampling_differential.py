"""Deterministic minimal scalar property generation and source corpus oracle.

Use actual TypeSampler and original property_corpora_for_targets /
make_property_fitness, not a reconstruction of random choices.
"""

import contextlib
import io
from aeon.core import types as Y
from aeon.synthesis.pbt.generators import TypeSampler, build_base_context
from aeon.synthesis.pbt import runner
from aeon.synthesis.api import UnsupportedSynthesisGoal
from aeon.synthesis.identification import incomplete_functions_and_holes
from aeon.utils.name import Name
from ast_differential import encode, decode


def remove_loc(value):
    if isinstance(value, dict):
        return {k: remove_loc(v) for k, v in value.items() if k != "loc"}
    if isinstance(value, list):
        return [remove_loc(v) for v in value]
    return value


def scalar_corpus():
    for ty in (Y.t_int, Y.t_bool, Y.t_float, Y.t_string):
        for seed in (0, 1, 42, 7919, -7919, 2**64 + 19, -(2**100 + 5)):
            for count in (1, 9, 50):
                yield {
                    "op": "verification_driver",
                    "request": {
                        "kind": "property_samples",
                        "ty": encode("type", ty),
                        "seed": str(seed),
                        "count": count,
                    },
                }
    # Cross the MT state boundary and preserve the singleton-choice draw.
    yield {
        "op": "verification_driver",
        "request": {"kind": "property_samples", "ty": encode("type", Y.t_bool), "seed": "0", "count": 400},
    }
    yield {
        "op": "verification_driver",
        "request": {"kind": "property_samples", "ty": encode("type", Y.t_int), "seed": "0", "count": 0},
    }
    yield {
        "op": "verification_driver",
        "request": {"kind": "property_samples", "ty": encode("type", Y.t_int), "seed": "0", "count": 1025},
    }
    from core_typing_differential import ref, lit

    yield {
        "op": "verification_driver",
        "request": {"kind": "property_samples", "ty": encode("type", ref(Y.t_int, lit(True))), "seed": "0", "count": 4},
    }
    yield {
        "op": "verification_driver",
        "request": {"kind": "property_samples", "ty": encode("type", Y.t_unit), "seed": "0", "count": 1},
    }


def scalar_oracle(query):
    r = query["request"]
    ty = decode("type", r["ty"])
    if r["count"] > 1024:
        return {"status": "resource_limit"}
    if ty not in (Y.t_int, Y.t_bool, Y.t_float, Y.t_string):
        # Documented initial scalar restriction, not source generator parity
        # on unported refined/ADT domains.
        return {"status": "unsupported"}
    sampler = TypeSampler(build_base_context(), ty, Name("p", 0), {}, seed=int(r["seed"]))
    return {"status": "ready", "samples": [remove_loc(encode("term", sampler.sample())) for _ in range(r["count"])]}


def normalize_scalar(native):
    if native["status"] != "ready":
        return {"status": native["status"]}
    return {"status": "ready", "samples": remove_loc(native["samples"])}


def property_plan_expected(driver, ctx, program):
    """Use source relevance helpers to distinguish stage restrictions from
    actual source corpus generation for the implemented scalar domain."""
    targets = incomplete_functions_and_holes(ctx, program)
    names = {f for f, _ in targets}
    anchor = targets[0][0]
    collected, skipped = runner._collect_properties(program, driver.metadata)
    values = runner._top_level_values(program)

    def dependencies(name):
        seen = set()
        pending = [name]
        while pending:
            n = pending.pop()
            if n not in seen:
                seen.add(n)
                if n in values:
                    pending.extend(runner._term_references(values[n]) - seen)
        return seen

    if any(dependencies(s.name) & names for s in skipped):
        return {"status": "unsupported"}, None, anchor
    relevant = [spec for spec in collected if dependencies(spec.name) & names]
    if not relevant:
        return {"status": "ready", "corpora": []}, [], anchor
    if any(any(t not in (Y.t_int, Y.t_bool, Y.t_float, Y.t_string) for _, t in spec.arg_specs) for spec in relevant):
        return {"status": "unsupported"}, None, anchor
    if any(spec.samples > 1024 for spec in relevant):
        return {"status": "resource_limit"}, None, anchor
    driver.prepare_execution()
    try:
        corpora = runner.property_corpora_for_targets(
            ctx,
            program,
            driver.metadata,
            names,
            names,
            constructor_names=driver.constructor_names,
            evaluation_ctx=driver.evaluation_ctx,
        )
    except UnsupportedSynthesisGoal:
        return {"status": "unsupported"}, None, anchor
    result = {
        "status": "ready",
        "corpora": [
            {
                "name": corpus.spec.name.name,
                "args": [[n.name, remove_loc(encode("type", ty))] for n, ty in corpus.spec.arg_specs],
                "cases": [[remove_loc(encode("term", t)) for t in case] for case in corpus.cases],
            }
            for corpus in corpora
        ],
    }
    return result, corpora, anchor


def normalize_plan(plan):
    if plan["status"] != "ready":
        return {"status": plan["status"]}
    return {
        "status": "ready",
        "corpora": [
            {
                "name": c["name"]["text"],
                "args": [[n["text"], remove_loc(ty)] for n, ty in c["args"]],
                "cases": remove_loc(c["cases"]),
            }
            for c in plan["corpora"]
        ],
    }


def check_properties_source(driver, completed, corpora, anchor):
    properties = []
    first_error = False
    has_false = False
    original = runner.aeon_eval
    output = io.StringIO()
    try:
        with contextlib.redirect_stdout(output):
            for corpus in corpora:
                trials = []

                def counted(term, ctx):
                    try:
                        value = original(term, ctx)
                    except Exception as error:
                        trials.append({"status": "error", "category": type(error).__name__})
                        raise
                    trials.append(
                        {"status": "passed" if value is True else "false" if value is False else "non_boolean"}
                    )
                    return value

                runner.aeon_eval = counted
                score = runner.make_property_fitness(corpus, driver.evaluation_ctx, target=anchor)(completed)
                first_error = first_error or any(t["status"] == "error" for t in trials)
                has_false = has_false or score != 0
                properties.append({"name": corpus.spec.name.name, "trials": trials, "failures": int(score)})
    finally:
        runner.aeon_eval = original
    return {
        "status": "error" if first_error else "rejected" if has_false else "passed",
        "properties": properties,
        "output": output.getvalue(),
    }


def normalize_property_report(report):
    return {
        "status": report["end"]["status"],
        "properties": [
            {
                "name": c["name"]["text"],
                "trials": [{k: v for k, v in t.items() if k != "reason"} for t in c["trials"]],
                "failures": c["failures"],
            }
            for c in report["properties"]
        ],
        "output": report["output"],
    }
