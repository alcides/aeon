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


def property_plan_expected(
    driver, ctx, program, native_plan=None, solver_choice=False, backends=("random_search",), member_scope=None
):
    """Use source relevance helpers to distinguish stage restrictions from
    actual source corpus generation for the implemented scalar domain."""
    targets = incomplete_functions_and_holes(ctx, program)
    if member_scope is None:
        names = {f for f, _ in targets}
        originally_open = names
        anchor = targets[0][0]
    else:
        names, originally_open = member_scope
        anchor = next(iter(names))
    other_targets = originally_open - names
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

    if member_scope is None and any(dependencies(s.name) & names for s in skipped):
        return {"status": "unsupported"}, None, anchor
    relevant = [
        spec for spec in collected if dependencies(spec.name) & names and not dependencies(spec.name) & other_targets
    ]
    if member_scope is None and not relevant:
        return {"status": "ready", "corpora": []}, [], anchor
    if any(spec.samples > 1024 for spec in relevant):
        return {"status": "resource_limit"}, None, anchor
    driver.prepare_execution()
    try:
        corpora = runner.property_corpora_for_targets(
            ctx,
            program,
            driver.metadata,
            names,
            originally_open,
            constructor_names=driver.constructor_names,
            input_synthesizers=backends,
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
        from aeon.synthesis.pbt.generators import build_adt_context
        from aeon.typechecking.context import TypingContext, VariableBinder

        unavailable = set(originally_open)
        while True:
            added = {n for n, body in values.items() if runner._term_references(body) & unavailable} - unavailable
            if not added:
                break
            unavailable.update(added)
        adt_ctx = build_adt_context(
            TypingContext(
                [e for e in ctx.entries if not isinstance(e, VariableBinder) or e.name not in unavailable],
                trusted_names=ctx.trusted_names,
            ),
            [VariableBinder(n, t) for n, t in runner._iter_top_level(program) if n not in unavailable],
        )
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
                    assert not (runner._term_references(term) & unavailable)
                    assert check_type(adt_ctx, term, ty) and validator(term), (ty, term)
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


def adt_corpus():
    from llvm_cpu_differential import request

    for source, solver_choice in (
        (
            "inductive Choice | a : Choice | b : Choice\ndef f:Int:=?h; @property(6) def law(x:Choice):Bool:=f=1;",
            False,
        ),
        (
            "inductive Nat | zero : {v:Nat | size v = 0} | succ (prev:Nat) : {v:Nat | size v = size prev + 1} "
            "+ size (v:Nat) : Int\ndef f:Int:=?h; @property(3) def law(x:{v:Nat | Nat.size v = 1}):Bool:=f=1;",
            True,
        ),
        (
            "inductive PosList | pnil : PosList | pcons (hd:{v:Int | v>10}) (tl:PosList) : PosList\n"
            "def valid_pos:PosList:=PosList.pcons 11 PosList.pnil; def f:Int:=?h; "
            "@property(5) def law(x:PosList):Bool:=f=1;",
            True,
        ),
        (
            "inductive Choice | a : Choice | b : Choice\ndef f:Int:=?h; "
            "def dependent:Choice:=if f=0 then Choice.a else Choice.b; "
            "@property(6) def law(x:Choice)(b:Bool):Bool:=(f=1)||b;",
            False,
        ),
        (
            "inductive Nat | zero : {v:Nat | size v = 0} | succ (prev:Nat) : {v:Nat | size v = size prev + 1} "
            "+ size (v:Nat) : Int\ndef f:Int:=?h; "
            "@property(2) def law(n:{v:Int | v=1})(x:{v:Nat | Nat.size v = n}):Bool:=f=1;",
            True,
        ),
        (
            "inductive Choice | a : Choice | b : Choice\ndef logical : (x:Bool) -> Choice := uninterpreted; "
            "def f:Int:=?h; @property(8) def law(x:Choice):Bool:=f=1;",
            False,
        ),
    ):
        q = request(source)
        q["op"] = "verification_driver"
        q["request"].update(kind="property_source_plan", timeout_ms=15000)
        q["solver_choice"] = solver_choice
        yield q

    q = request("type Empty; def f:Int:=?h; @property(1) def law(x:Empty):Bool:=f=1;")
    q["op"] = "verification_driver"
    q["request"].update(kind="property_source_plan", timeout_ms=15000)
    q["empty_adt_domain"] = True
    yield q


def backend_corpus():
    from llvm_cpu_differential import request

    for source, backends in (
        ("def f:Int:=?h; @property(6) def law(x:Int):Bool:=f=1;", ("enumerative",)),
        ("def f:Int:=?h; @property(8) def law(x:Int):Bool:=f=1;", ("random_search", "enumerative")),
        ("def f:Int:=?h; @property(8) def law(x:Int):Bool:=f=1;", ("enumerative", "random_search")),
        ("def f:Int:=?h; @property(6) def law(x:Int)(y:{v:Int|v=x}):Bool:=f=1;", ("enumerative", "random_search")),
        (
            "inductive Choice | a : Choice | b : Choice\ndef f:Int:=?h; @property(2) def law(x:Choice):Bool:=f=1;",
            ("enumerative",),
        ),
        (
            "inductive Choice | a : Choice | b : Choice\ndef f:Int:=?h; @property(4) def law(x:Choice):Bool:=f=1;",
            ("random_search", "enumerative"),
        ),
        (
            "inductive Choice | a : Choice | b : Choice\ndef f:Int:=?h; def hidden:Choice:=if f=0 then Choice.a else Choice.b; @property(4) def law(x:Choice)(b:Bool):Bool:=(f=1)||b;",
            ("enumerative", "random_search"),
        ),
    ):
        q = request(source)
        q["op"] = "verification_driver"
        q["request"].update(kind="property_source_plan", timeout_ms=15000, backends=list(backends))
        yield q

    for backend in ("tdsyn", "tdsyn_enumerative", "tdsyn_backward", "tdsyn_random"):
        for source, backends in (
            ("def f:Int:=?h; @property(6) def law(x:Int):Bool:=f=1;", (backend,)),
            ("def f:Int:=?h; @property(8) def law(x:Bool):Bool:=f=1;", ("random_search", backend)),
            ("def f:Int:=?h; @property(4) def law(x:Int)(y:{v:Int|v=x}):Bool:=f=1;", (backend, "enumerative")),
            (
                "inductive Choice | a : Choice | b : Choice\ndef f:Int:=?h; @property(2) def law(x:Choice):Bool:=f=1;",
                (backend,),
            ),
        ):
            q = request(source)
            q["op"] = "verification_driver"
            q["request"].update(kind="property_source_plan", timeout_ms=15000, backends=list(backends))
            yield q

    # Equivalent source BFS aliases have distinct persistent streams;
    # all configured modes can rotate without resetting a previously used one.
    for backends in (
        ("tdsyn", "tdsyn_enumerative"),
        ("tdsyn", "tdsyn_random", "tdsyn_backward", "tdsyn_enumerative", "enumerative", "random_search"),
    ):
        q = request("def f:Int:=?h; @property(12) def law(x:Int):Bool:=f=1;")
        q["op"] = "verification_driver"
        q["request"].update(kind="property_source_plan", timeout_ms=15000, backends=list(backends))
        yield q

    # Real source linked input plans with named actions. Scalar input
    # generation intentionally has an empty executable context.
    scalar_source = "def f:Int:=?h; @property(2) def law(x:Bool):Bool:=f=1;"
    adt_source = (
        "inductive Choice | a : Choice | b : Choice\n"
        "def choose(x:Choice):Choice:=x; def seed:Choice:=Choice.a; "
        "def f:Int:=?h; @property(2) def law(x:Choice):Bool:=f=1;"
    )
    for mode, source, exhausted in (
        ("backward_lit", scalar_source, False),
        ("backward_if", scalar_source, False),
        ("backward_abs", scalar_source, True),
        ("backward_app", scalar_source, True),
        ("backward_close", scalar_source, True),
        ("forward_close", scalar_source, True),
        ("forward_let_app", scalar_source, True),
        ("forward_let_tapp", scalar_source, True),
        ("forward_let_if", scalar_source, False),
        ("forward_let_abs", scalar_source, False),
        ("forward_let_tabs", scalar_source, False),
        ("backward_app", adt_source, False),
        ("backward_close", adt_source, False),
        ("forward_close", adt_source, False),
        ("forward_let_app", adt_source, True),
        ("forward_let_app", adt_source.replace("@property(2)", "@property(1)"), True),
    ):
        q = request(source)
        q["op"] = "verification_driver"
        q["request"].update(kind="property_source_plan", timeout_ms=15000, backends=[mode])
        if exhausted:
            q["named_exhausted"] = mode
        yield q
    q = request("def f:Int:=?h; @property(6) def law(x:Bool):Bool:=f=1;")
    q["op"] = "verification_driver"
    q["request"].update(
        kind="property_source_plan", timeout_ms=15000, backends=["backward_lit", "tdsyn", "backward_if"]
    )
    yield q

    for backend, source in (
        ("backward_abs", "def f:Int:=?h; @property(2) def law(g:(x:Int)->Int):Bool:=f=1;"),
        ("forward_let_tapp", "inductive Box | box(v:Int):Box\ndef f:Int:=?h; @property(1) def law(x:Box):Bool:=f=1;"),
        (
            "forward_let_tapp",
            "inductive Choice | a : Choice | b : Choice\ndef f:Int:=?h; @property(1) def law(x:Choice):Bool:=f=1;",
        ),
    ):
        q = request(source)
        q["op"] = "verification_driver"
        q["request"].update(kind="property_source_plan", timeout_ms=15000, backends=[backend])
        yield q

    for source, modes in (
        (
            "def f:Int:=?h; @property(10) def law(x:Bool):Bool:=f=1;",
            ["backward_lit", "forward_let_abs", "forward_let_tabs", "forward_let_if", "tdsyn"],
        ),
        (adt_source.replace("@property(2)", "@property(4)"), ["backward_close", "forward_close"]),
    ):
        q = request(source)
        q["op"] = "verification_driver"
        q["request"].update(kind="property_source_plan", timeout_ms=15000, backends=modes)
        yield q
    q = request("def f:Int:=?h; @property(1) def law(x:{v:Int|v=37}):Bool:=f=1;")
    q["op"] = "verification_driver"
    q["request"].update(kind="property_source_plan", timeout_ms=15000, backends=["backward_lit"])
    q["named_exhausted"] = "backward_lit"
    yield q

    # Distinct bounded stream: an uninhabited domain must report
    # exhaustion rather than passing an empty corpus.
    q = request("type Empty; def f:Int:=?h; @property(1) def law(x:Empty):Bool:=f=1;")
    q["op"] = "verification_driver"
    q["request"].update(kind="property_source_plan", timeout_ms=15000, backends=["enumerative"])
    q["enum_exhausted"] = True
    yield q


def member_corpus():
    from llvm_cpu_differential import request
    from ast_differential import encode_literal

    # A true mutual declaration with a relational property plus per-member,
    # unrelated and transitive properties. Fills are actual bound hole
    # substitutions, not metadata-only edits.
    base = """mutual
def f(n:Int):Int := ?hf;
def g(n:Int):Int := ?hg;
end
def relay(n:Int):Int := f n;
@property(4) def onlyf(x:Bool):Bool := f 0 = 0;
@property(3) def indirect(x:Int):Bool := relay x = 0;
@property(5) def onlyg(x:Bool):Bool := g 0 = 0;
@property(2) def pair(x:Int):Bool := f x = g x;
@property(2) def unrelated(x:Bool):Bool := x;
"""

    def case(source, selected, fills=(), *, solver_choice=False):
        q = request(source)
        q["op"] = "verification_driver"
        q["request"].update(
            kind="property_source_plan",
            timeout_ms=15000,
            member={"selected": list(selected), "fills": [(n, encode_literal(v)) for n, v in fills]},
        )
        q["solver_choice"] = solver_choice
        return q

    for selected, fills in [
        (["f"], []),
        (["g"], []),
        (["f", "g"], []),
        (["f"], [("hg", 0)]),
        (["f"], [("hg", 1)]),
        (["g"], [("hf", 0)]),
        (["f", "g"], [("hg", 0)]),
        (["f"], [("hf", 0), ("hg", 0)]),
        (["g"], [("hf", 0), ("hg", 1)]),
    ]:
        yield case(base, selected, fills)
    # Malformed properties reaching the selected owner reject even when
    # reaching the other original owner as well; only irrelevant malformed
    # properties can be skipped during single-member corpus generation.
    for broken in [
        "@property(3) def wrong(x:Int):Int := f x;",
        "@property(3) def wrong(x:Int):Int := g x;",
        "@property(3) def wrong(x:Int):Int := f x + g x;",
    ]:
        for selected, fills in [(["f"], [("hg", 0)]), (["g"], [("hf", 1)])]:
            yield case(base + broken, selected, fills)
    # Excluded cross-target property does not consume any sample budget.
    yield case(base.replace("@property(2) def pair", "@property(2000) def pair"), ["f"], [("hg", 0)])
    # Transitive lexical references from the actual current candidate may
    # change after replacing a hole, but original open owners remain excluded.
    dependent = """mutual
def f(n:{x:Int|x>=0}):Int decreasing_by [n] := if n=0 then ?hf else g (n-1);
def g(n:{x:Int|x>=0}):Int decreasing_by [n] := ?hg;
end
@property(3) def onlyf(x:Bool):Bool:=f 0=0;
@property(3) def onlyg(x:Bool):Bool:=g 0=0;
"""
    yield case(dependent, ["f"], [("hg", 0)])
    yield case(dependent, ["g"], [("hf", 0)])
    adt = """inductive Choice | a : Choice | b : Choice
mutual
def f(n:Int):Int:=?hf;
def g(n:Int):Int:=?hg;
end
def hidden:Choice:=if g 0=0 then Choice.a else Choice.b;
def stable:Choice:=Choice.a;
@property(4) def member(x:Choice)(b:Bool):Bool:=(f 0=0)||b;
@property(4) def combined(x:Choice):Bool:=f 0=g 0;
"""
    yield case(adt, ["f"], [("hg", 0)])
    yield case(adt, ["f", "g"], [("hg", 0)])
    dependent_types = base + """@property(3) def dependent(x:Bool)(y:{v:Bool|v=x}):Bool:= f 0=0;"""
    yield case(dependent_types, ["f"], [("hg", 0)])


def compare_adt(q, native):
    """Actual source-linked corpus generation independent of the joint solver."""
    import os
    from aeon.facade.driver import AeonConfig, AeonDriver
    from aeon.synthesis.uis.api import SilentSynthesisUI
    from aeon.synthesis.fitness_eval import without_main_placeholder
    from aeon.utils.name import fresh_counter

    r = q["request"]
    old, cwd = fresh_counter.counter, os.getcwd()
    fresh_counter.counter = 0
    try:
        os.chdir(r["cwd"])
        driver = AeonDriver(AeonConfig("none", SilentSynthesisUI(), 0, no_main=True, check_only=True))
        errors = driver.parse(r["path"])
        if errors:
            return {"error": native.get("error")}, {"error": "SourceRejected"}
        with driver.session.activate():
            program = without_main_placeholder(driver.core)
            member_scope = None
            if "member" in r:
                from aeon.core.substitutions import substitution
                from ast_differential import decode_literal

                original = incomplete_functions_and_holes(driver.typing_ctx, program)
                all_owners = {n for n, _ in original}
                selected = {n for n in all_owners if n.name in r["member"]["selected"]}
                assert len(selected) == len(r["member"]["selected"])
                holes = {h.name: h for _, hs in original for h in hs}
                for hole, raw in r["member"]["fills"]:
                    value = decode_literal(raw)
                    ty = {int: Y.t_int, bool: Y.t_bool, float: Y.t_float, str: Y.t_string}[type(value)]
                    program = substitution(program, Literal(value, ty), holes[hole])
                member_scope = (selected, all_owners)
            try:
                expected, _, _ = property_plan_expected(
                    driver,
                    driver.typing_ctx,
                    program,
                    native.get("property_plan"),
                    q.get("solver_choice", False),
                    tuple(r.get("backends", ("random_search",))),
                    member_scope,
                )
            except RuntimeError as error:
                if q.get("enum_exhausted"):
                    assert "exhausted its bounded candidate stream" in str(error)
                    assert "enumerative exhausted" in native.get("property_plan", {}).get("reason", "")
                elif q.get("named_exhausted"):
                    assert "exhausted its bounded candidate stream" in str(error)
                    assert q["named_exhausted"] + " exhausted" in native.get("property_plan", {}).get("reason", "")
                elif q.get("empty_adt_domain"):
                    assert "within 128 attempts" in str(error)
                    assert "128 checked ADT attempts" in native.get("property_plan", {}).get("reason", "")
                else:
                    raise
                expected = {"status": "unsupported"}

            if "property_plan" not in native:
                return native, expected
            return normalize_plan(native["property_plan"]), expected
    finally:
        os.chdir(cwd)
        fresh_counter.counter = old
