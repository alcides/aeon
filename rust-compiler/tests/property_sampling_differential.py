"""Deterministic minimal scalar property generation and source corpus oracle.

Use actual TypeSampler and original property_corpora_for_targets /
make_property_fitness, not a reconstruction of random choices.
"""

import contextlib
import io
from aeon.core import types as Y
from aeon.synthesis.pbt.generators import TypeSampler, build_base_context, is_base_type
from aeon.core.substitutions import substitution_in_type
from aeon.core.terms import Literal
from aeon.typechecking.typeinfer import check_type
from collections import Counter
from aeon.synthesis.pbt import runner
from aeon.synthesis.api import UnsupportedSynthesisGoal
from aeon.synthesis.identification import incomplete_functions_and_holes
from aeon.utils.name import Name
from ast_differential import encode, decode


MODEL_CHOICES: Counter[str] = Counter()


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

    from core_typing_differential import ab, app, n, var_entry, vr

    for ty, value in [
        (Y.t_int, 7),
        (Y.t_int, -93),
        (Y.t_bool, True),
        (Y.t_bool, False),
        (Y.t_float, 0.5),
        (Y.t_float, -0.5),
        (Y.t_string, "hello"),
        (Y.t_string, "Ω"),
    ]:
        entries = [var_entry(n("=="), ab(ty, ab(ty, Y.t_bool, n("b", 222)), n("a", 221)))]
        for seed in (0, 7919):
            yield {
                "op": "verification_driver",
                "request": {
                    "kind": "property_samples",
                    "ty": encode("type", ref(ty, app("==", vr("v", 133), lit(value)))),
                    "seed": str(seed),
                    "count": 6,
                    "entries": entries,
                },
            }
    entries = [
        var_entry(n(op), ab(Y.t_int, ab(Y.t_int, Y.t_bool, n("b", 222)), n("a", 221))) for op in ("==", ">=", "<=")
    ]
    entries.append(var_entry(n("&&"), ab(Y.t_bool, ab(Y.t_bool, Y.t_bool, n("b", 224)), n("a", 223))))
    for seed in (0, 7919):
        yield {
            "op": "verification_driver",
            "solver_choice": True,
            "request": {
                "kind": "property_samples",
                "ty": encode(
                    "type", ref(Y.t_int, app("&&", app(">=", vr("v", 133), lit(0)), app("<=", vr("v", 133), lit(2))))
                ),
                "seed": str(seed),
                "count": 12,
                "entries": entries,
            },
        }

    # Genuine no-model fallback: a reflected predicate belongs to the
    # validation context but not the source's minimal generation context.
    # The source first returns no completions, then rejects invalid
    # closed literals through its ordinary checker; exact RNG stream.
    formal, function = n("arg", 95), n("accept", 96)
    declaration = {
        "name": encode("name", function),
        "data": {
            "category": "reflected",
            "ty": encode("type", ab(Y.t_int, Y.t_bool, formal)),
            "params": encode("names", [formal]),
            "body": encode("liquid", app(">", vr("arg", 95), lit(0))),
        },
    }
    validation = [declaration, var_entry(n(">"), ab(Y.t_int, ab(Y.t_int, Y.t_bool, n("b", 222)), n("a", 221)))]
    for seed in (0, 7919, -42):
        yield {
            "op": "verification_driver",
            "expect_fallback": True,
            "request": {
                "kind": "property_samples",
                "ty": encode("type", ref(Y.t_int, app("accept", vr("v", 133), ident=96))),
                "seed": str(seed),
                "count": 9,
                "entries": validation,
            },
        }
    # Unsatisfiable domain: actual source attempts fail; no empty
    # corpus can be interpreted as a complete property check.
    yield {
        "op": "verification_driver",
        "empty_domain": True,
        "request": {
            "kind": "property_samples",
            "ty": encode("type", ref(Y.t_int, lit(False))),
            "seed": "0",
            "count": 1,
        },
    }


def scalar_oracle(query):
    r = query["request"]
    ty = decode("type", r["ty"])
    if r["count"] > 1024:
        return {"status": "resource_limit"}
    if not is_base_type(ty):
        return {"status": "unsupported"}
    from core_typing_differential import ctx

    validation_ctx = ctx(r.get("entries", []))
    sampler = TypeSampler(
        build_base_context(), ty, Name("p", 0), {}, seed=int(r["seed"]), validation_ctx=validation_ctx
    )
    if query.get("expect_fallback"):
        from aeon.synthesis.modules.native_search import literal_completions

        assert literal_completions(sampler.initial) == []
    try:
        samples = [remove_loc(encode("term", sampler.sample())) for _ in range(r["count"])]
    except RuntimeError:
        if query.get("empty_domain"):
            return {"status": "unsupported"}
        raise
    return {"status": "ready", "samples": samples}


def compare_scalar(query, native):
    observed, expected = normalize_scalar(native), scalar_oracle(query)
    if not query.get("solver_choice") or observed["status"] != "ready" or expected["status"] != "ready":
        return observed, expected
    # The independently executed Z3 versions may return different concrete
    # model sequences. Retain the difference count and compare the actual
    # native terms under the source checker, rather than inventing equality.
    from core_typing_differential import ctx

    r = query["request"]
    ty = decode("type", r["ty"])
    validation_ctx = ctx(r.get("entries", []))
    native_samples = [decode("term", term) for term in native["samples"]]
    valid = [isinstance(term, Literal) and check_type(validation_ctx, term, ty) for term in native_samples]
    MODEL_CHOICES["scalar_sequences"] += 1
    MODEL_CHOICES["scalar_different"] += observed["samples"] != expected["samples"]
    MODEL_CHOICES["scalar_values"] += len(native_samples)
    return {"status": "ready", "valid": valid}, {"status": "ready", "valid": [True] * len(expected["samples"])}


def normalize_scalar(native):
    if native["status"] != "ready":
        return {"status": native["status"]}
    return {"status": "ready", "samples": remove_loc(native["samples"])}


def specialised_types(corpus):
    types = []
    for case in corpus.cases:
        chosen = []
        specialised = []
        for (name, ty), term in zip(corpus.spec.arg_specs, case, strict=True):
            for prev_name, prev_term in chosen:
                ty = substitution_in_type(ty, prev_term, prev_name)
            chosen.append((name, term))
            specialised.append(remove_loc(encode("type", ty)))
        types.append(specialised)
    return types


def property_plan_expected(driver, ctx, program, native_plan=None, solver_choice=False):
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
    if any(any(not is_base_type(t) for _, t in spec.arg_specs) for spec in relevant):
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
    if solver_choice and native_plan is not None and native_plan["status"] == "ready":
        # Independently generate source cases FIRST. Then evaluate the
        # exact native corpus using the source's actual typed and runtime
        # input validation and source fitness. This is a solver-choice
        # comparison, not exact equality of independently selected cases.
        assert len(native_plan["corpora"]) == len(corpora)
        validator = runner._input_validator(program, driver.evaluation_ctx, runner.DEFAULT_TIMEOUT)
        actual_corpora = []
        for native, reference in zip(native_plan["corpora"], corpora, strict=True):
            assert native["name"]["text"] == reference.spec.name.name
            assert len(native["cases"]) == len(reference.cases)
            cases = []
            for native_case in native["cases"]:
                assert len(native_case) == len(reference.spec.arg_specs)
                chosen = []
                terms = []
                for (name, ty), encoded in zip(reference.spec.arg_specs, native_case, strict=True):
                    for prev_name, term in chosen:
                        ty = substitution_in_type(ty, term, prev_name)
                    term = decode("term", encoded)
                    assert isinstance(term, Literal) and check_type(ctx, term, ty) and validator(term), (ty, term)
                    chosen.append((name, term))
                    terms.append(term)
                cases.append(tuple(terms))
            MODEL_CHOICES["property_corpora"] += 1
            MODEL_CHOICES["property_different"] += tuple(cases) != reference.cases
            MODEL_CHOICES["property_values"] += sum(len(case) for case in cases)
            actual_corpora.append(runner.PropertyCorpus(reference.spec, tuple(cases)))
        corpora = actual_corpora
    result = {
        "status": "ready",
        "corpora": [
            {
                "name": corpus.spec.name.name,
                "args": [[n.name, remove_loc(encode("type", ty))] for n, ty in corpus.spec.arg_specs],
                "cases": [[remove_loc(encode("term", t)) for t in case] for case in corpus.cases],
                "case_types": specialised_types(corpus),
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
                "case_types": remove_loc(c["case_types"]),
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
