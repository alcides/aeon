"""Independent actual Python bundled runtime fitness and float conversion."""

import contextlib
import io
import unicodedata
import struct
from unittest.mock import patch

from aeon.core import terms as T, types as Y
from aeon.synthesis import fitness_eval
from aeon.synthesis.api import InvalidIndividualException, SpecificationViolation
from aeon.synthesis.decorators import Goal
from aeon.backend.evaluator import EvaluationContext
from aeon.prelude.prelude import evaluation_vars
from ast_differential import encode, decode, encode_literal, decode_literal
from core_typing_differential import n

I, B, F, S = Y.t_int, Y.t_bool, Y.t_float, Y.t_string
FUN, H, PRE, REQ, OBJ, SHARED, EXTRA = [
    n(s, 800 + i) for i, s in enumerate(("f", "h", "pre", "req", "obj", "shared", "extra"))
]


def q(kind, **kwargs):
    return {"op": "assessment", "request": {"kind": kind, **kwargs}}


def term(t):
    return encode("term", t)


def int_lit(x):
    return T.Literal(x, I)


def app(name, *args):
    out = T.Var(n(name) if isinstance(name, str) else name)
    for arg in args:
        out = T.Application(out, arg)
    return out


def printed(value, result):
    return T.Let(n("printed", 819), app("print", value), result)


def chain(entries):
    result = int_lit(0)
    for name, value in reversed(entries):
        result = T.Let(name, value, result)
    return result


def goal(name, length=1, kind="expression", minimize=True):
    return {
        "function": encode("name", name),
        "kind": kind,
        "length": length if isinstance(length, bool) else str(length),
        "minimize": minimize,
    }


def score_bits(values):
    return [str(int.from_bytes(struct.pack("!d", v), "big")) for v in values]


def corpus():
    for value in (
        None,
        False,
        True,
        0,
        -2,
        2**53 + 1,
        2**1023,
        10**400,
        0.0,
        -0.0,
        0.1,
        float("nan"),
        float("inf"),
        float("-inf"),
        "0",
        " -0.0 ",
        "12_345.6_7",
        "1e1_2",
        ".1",
        "1.",
        "1e-500",
        "1e500",
        "NaN",
        "inf",
        "",
        "  ",
        "1__2",
        "_1",
        "1_",
        "1e_1",
        "1._2",
        "0x1p0",
        "1,5",
        "²",
        "１.２",
        "\x1c1",
        "\u00851\u0085",
        "\u20031.25\u2003",
        "\x00",
        [],
        [7],
        [True],
        [False, 2],
        [1, 2.5, "3.5"],
        [None],
        [[1]],
        ["-0.0"],
        [1, float("inf")],
    ):
        for length in (1, 2):
            yield q("objective_vector", value=encode_literal(value), tuple=False, length=str(length))
        if isinstance(value, list):
            yield q("objective_vector", value=encode_literal(value), tuple=True, length=str(len(value)))
    for length in (False, True, -2, 0, 1, 3):
        yield q(
            "objective_vector",
            value=encode_literal([7]),
            tuple=False,
            length=length if isinstance(length, bool) else str(length),
        )
    # Derive every Decimal_Number block from the actual pinned Python Unicode
    # tables, not from the native table. Both leading/trailing and mixed digits.
    for point in range(0x110000):
        char = chr(point)
        if char.isdecimal() and unicodedata.decimal(char) == 0:
            s = chr(point + 1) + "." + chr(point + 2) + "e" + chr(point + 3)
            yield q("objective_vector", value=encode_literal(s), tuple=False, length="1")

    def scenario(entries, goals, values=(1, 2, 1, 1, 0), dynamic=False):
        original = chain(
            [
                (name, T.Hole(H) if name == FUN else T.Hole(n("earlier", 830)) if dynamic and name == PRE else val)
                for name, val in entries
            ]
        )
        completed = []
        for v in values:
            completed.append(
                chain(
                    [
                        (
                            name,
                            int_lit(v)
                            if name == FUN
                            else printed(int_lit(v + 10), int_lit(v))
                            if dynamic and name == PRE
                            else val,
                        )
                        for name, val in entries
                    ]
                )
            )
        return q(
            "bundled_fitness",
            original=term(original),
            function=encode("name", FUN),
            goals=goals,
            completed=[term(t) for t in completed],
        )

    add = app("+", T.Var(FUN), int_lit(1))
    guard = T.If(app("==", T.Var(FUN), int_lit(1)), int_lit(0), int_lit(1))
    print_shared = printed(T.Var(FUN), add)
    prefix = printed(int_lit(99), int_lit(5))
    good = [(PRE, prefix), (FUN, int_lit(0)), (SHARED, print_shared), (REQ, guard), (OBJ, T.Var(SHARED))]
    for goals in (
        [goal(OBJ)],
        [goal(OBJ), goal(OBJ, minimize=False)],
        [goal(OBJ, kind="example"), goal(OBJ, kind="csv"), goal(OBJ, kind="constraint"), goal(FUN, kind="size")],
        [goal(FUN, kind="size")],
        [],
        [goal(REQ, 0, "require"), goal(OBJ)],
        [goal(OBJ), goal(REQ, 0, "require"), goal(OBJ, kind="example")],
        [goal(REQ, 0, "require")],
        [goal(REQ, 0, "require"), goal(REQ, 0, "require"), goal(FUN, kind="size"), goal(OBJ)],
        [goal(PRE)],  # missing suffix value invokes the source fallback
    ):
        yield scenario(good, goals)
    # Mandatory checks run first even when metadata puts a broken objective
    # before them. Ordinary errors do not become finite penalties.
    bad = app("native", T.Literal("1 // 0", S))
    for goals in (
        [goal(OBJ)],
        [goal(OBJ), goal(REQ, 0, "require")],
        [goal(REQ, 0, "require")],
        [goal(FUN, kind="size")],
        [goal(REQ, 0, "require"), goal(OBJ), goal(OBJ)],
    ):
        yield scenario([(PRE, prefix), (FUN, int_lit(0)), (OBJ, bad), (REQ, guard)], goals)
    # Without a requirement all suffix bindings execute; with one, unrelated
    # errors do not run. Dynamic prefix is evaluated per argument, even on a
    # repeated completed program whose require-cache already holds values.
    for goals in ([goal(OBJ)], [goal(REQ, 0, "require"), goal(OBJ)]):
        yield scenario(good + [(EXTRA, bad)], goals)
        yield scenario(good, goals, dynamic=True)
    for value, ty, count in (
        ([1, 2.0], I, 2),
        ([True, "-0.0"], I, 2),
        ([1], I, 1),
        ([1, 2], I, 1),
        ([1], I, 2),
        (float("inf"), F, 1),
        (" 1_0.5 ", S, 1),
    ):
        yield scenario([(FUN, int_lit(0)), (OBJ, T.Literal(value, ty))], [goal(OBJ, count)])
    # Actual native display evaluation and exact lexical reads when
    # requirement slicing skips unrelated bindings; no host eval in Rust.
    for expr, count in (("[f, f+1]", 2), ("(f, -f)", 2), ("[f]", 1), ("[[f]]", 1), ("[f, f+1]", 1)):
        for checks in ([], [goal(REQ, 0, "require")]):
            yield scenario(
                [(FUN, int_lit(0)), (REQ, guard), (OBJ, app("native", T.Literal(expr, S)))], checks + [goal(OBJ, count)]
            )
    # Static prefix failure occurs at construction (unless no runtime goal).
    yield scenario([(PRE, bad), (FUN, int_lit(0)), (OBJ, T.Var(FUN))], [goal(OBJ)])
    yield scenario([(PRE, bad), (FUN, int_lit(0)), (OBJ, T.Var(FUN))], [goal(FUN, kind="size")])
    # Post-construction unresolved programs are invalid, not evaluated.
    original = chain([(PRE, prefix), (FUN, T.Hole(H)), (OBJ, T.Var(FUN))])
    yield q(
        "bundled_fitness",
        original=term(original),
        function=encode("name", FUN),
        goals=[goal(OBJ)],
        completed=[term(original), term(chain([(PRE, prefix), (FUN, int_lit(2)), (OBJ, T.Var(FUN))]))],
    )

    # Raw mandatory comparison preserves Python equality to numeric 0,
    # not float conversion (e.g. the string "0" does not satisfy require).
    for value, ty in ((False, B), (True, B), (-0.0, F), (0.5, F), ("0", S), ([], I), ([0], I)):
        yield scenario(
            [(FUN, int_lit(0)), (REQ, T.Literal(value, ty)), (OBJ, T.Var(FUN))], [goal(REQ, 0, "require"), goal(OBJ)]
        )
    # Observe a real mutable prefix alias across consecutive calls. Use a
    # supported source native list constructor, not mutation of core AST.
    arr, v, count, idx, x = [n(s, 850 + j) for j, s in enumerate(("arr", "v", "n", "i", "x"))]
    pre = [(v, int_lit(0)), (count, int_lit(1)), (idx, int_lit(0)), (arr, app("native", T.Literal("[v] * n", S)))]
    suffix = [
        (x, app("+", T.Var(FUN), int_lit(1))),
        (OBJ, app("native", T.Literal("(arr.__setitem__(i, x), arr)[1]", S))),
    ]
    original = chain(pre + [(FUN, T.Hole(H))] + suffix)
    completed = chain(pre + [(FUN, app("native", T.Literal("arr[0]", S)))] + suffix)
    yield q(
        "bundled_fitness",
        original=term(original),
        function=encode("name", FUN),
        goals=[goal(OBJ)],
        completed=[term(completed)] * 4,
    )

    # Custom Aeon NDArray and read-only view are not list/tuple or
    # float-convertible. ManagedArray is an actual Python list subclass.
    arr_owner = n("arr", 866)
    make_nd = app("native", T.Literal("__import__('aeon.bindings.ndarray', fromlist=['full']).full((n,), value)", S))
    nd_prefix = [(n("n", 867), int_lit(2)), (n("value", 868), int_lit(3))]
    for expr in (
        T.Var(arr_owner),
        app("native", T.Literal("arr.snapshot()", S)),
        app("native", T.Literal("arr.to_array()", S)),
    ):
        for length in (1, 2):
            yield scenario(nd_prefix + [(FUN, int_lit(0)), (arr_owner, make_nd), (OBJ, expr)], [goal(OBJ, length)])
    # Property prefix is run per candidate per property, unlike the bundled
    # numeric prefix. Each case executes the whole suffix, including errors.
    law, law2, arg = [n(s, 880 + j) for j, s in enumerate(("law", "law2", "arg"))]
    fixture = {
        "name": encode("name", law),
        "args": [[encode("name", arg), encode("type", I)]],
        "cases": [[term(int_lit(v))] for v in (0, 1, 2, 1)],
        "case_types": [[encode("type", I)]] * 4,
    }
    fixture2 = {**fixture, "name": encode("name", law2)}
    for expr in (
        app("==", T.Var(FUN), T.Var(arg)),
        T.If(app("==", T.Var(arg), int_lit(0)), app("native", T.Literal("1 // 0", S)), T.Literal(True, B)),
        T.Var(FUN),
        T.Literal(True, B),
    ):
        entries = [
            (PRE, prefix),
            (FUN, int_lit(0)),
            (SHARED, printed(T.Var(FUN), int_lit(1))),
            (REQ, guard),
            (OBJ, T.Var(SHARED)),
            (law, T.Abstraction(arg, expr)),
            (law2, T.Abstraction(arg, T.Literal(False, B))),
        ]
        for goals, corpora in (
            ([goal(law, kind="property")], [fixture]),
            ([goal(law, kind="property"), goal(law2, kind="property")], [fixture, fixture2]),
            ([goal(OBJ), goal(law, kind="property"), goal(FUN, kind="size")], [fixture]),
            ([goal(REQ, 0, "require"), goal(law, kind="property"), goal(OBJ)], [fixture]),
        ):
            query = scenario(entries, goals)
            query["request"]["corpora"] = corpora
            yield query

    yield from mutual_corpus()

    # Real counters in a controlled temporary directory (no host writes).
    yield q("resource_backend")
    for initial, before, after, fail in (
        (["10", "20"], ["10", "20"], ["30", "60"], False),
        (["10", "20"], ["10", "20"], ["5", "50"], False),
        (["0"], ["0"], ["0"], False),
        (["18446744073709551600"], ["18446744073709551600"], ["18446744073709551615"], False),
        (["1", None, "3"], ["1", None, "3"], ["2", "11", "5"], False),
        (["1"], ["2"], [None], False),
        (["1"], ["bad"], ["2"], False),
        (["1"], ["1"], ["bad"], False),
        (["1"], ["1"], ["2"], True),
        (["bad"], ["1"], ["2"], False),
        ([], [], [], False),
        ([None], [None], ["40"], False),
        (["bad"], ["bad"], ["2"], True),
    ):
        yield q("resource_powercap", initial=initial, before=before, after=after, fail_thunk=fail)
    # Measurements are nondeterministic by design. Preserve dimensions,
    # exact other score bits, output, binding order and rejection class.
    measured = [(PRE, prefix), (FUN, int_lit(0)), (SHARED, print_shared), (REQ, guard), (OBJ, T.Var(SHARED))]
    for goals in (
        [goal(OBJ, kind="cputime")],
        [goal(OBJ, kind="energy")],
        [goal(OBJ, kind="cputime"), goal(OBJ, kind="energy")],
        [goal(OBJ), goal(OBJ, kind="cputime"), goal(FUN, kind="size")],
        [goal(REQ, 0, "require"), goal(OBJ, kind="cputime"), goal(OBJ, kind="energy")],
        [goal(OBJ, kind="energy"), goal(OBJ, kind="cputime"), goal(OBJ)],
        [goal(REQ, 0, "require"), goal(OBJ), goal(OBJ, kind="cputime")],
        [goal(OBJ, length=2, kind="cputime")],
    ):
        yield scenario(measured, goals)
    yield scenario(
        [(PRE, prefix), (FUN, int_lit(0)), (SHARED, print_shared), (OBJ, app("native", T.Literal("1 // 0", S)))],
        [goal(OBJ, kind="cputime")],
    )

    # Actual compiled, QTT+CNF and independent source validator/evaluator.
    from llvm_cpu_differential import request as source_request

    for source in (
        "@minimize_int(f) @maximize_int(f+1) def f:Int:=?h;",
        "@require(f = 1) @minimize_int(f) def f:Int:=?h;",
        "@require(f = 1) def f:Int:=?h;",
        "@example(f = 2) def f:Int:=?h;",
        r'@csv_data("0,1\n2,1") def f(x:Int):Int:=?h;',
        r'@require(f >= 1) @csv_data("1") @csv_data("2") def f:Int:=?h;',
        "@minimize_size @minimize_int(f) def f:Int:=?h;",
        '@maximize_int(native "1 // 0") @require(f = 1) def f:Int:=?h;',
        'open Array; @multi_minimize_int(native "[1,2]", 2) def f:Int:=?h;',
        "open Array; @multi_minimize_int(Array.mk_2{Int} f (f+1), 2) def f:Int:=?h;",
        "open Array; @require(f >= 1) @multi_minimize_int(Array.mk_2{Int} f (f+1), 2) def f:Int:=?h;",
        "@minimize_int(f 0) def f(n:Int):Int:=?h;",
        "def f:Int:=?h; @property(6) def law(x:Bool):Bool:=(f=1)||x;",
        "def f:Int:=?h; @property(6) def law(x:Int):Bool:=f=x;",
        "@minimize_int(f) def f:Int:=?h; @property(6) def law(x:Bool):Bool:=(f=1)||x;",
        "@require(f >= 1) @minimize_size def f:Int:=?h; @property(6) def law(x:Bool):Bool:=(f=1)||x;",
        "def f:Int:=?h; @property(6) def law(x:Bool):Bool:=(f=1)||x; @property(4) def law2(x:Bool):Bool:=(f=2)||x;",
        "def f:Int:=?h; @property(6) def irrelevant(x:Bool):Bool:=x;",
        "type Empty; def f:Int:=?h; @property(3) def irrelevant(x:Empty):Bool:=true;",
        "def f:Int:=?h; @property(3) def law(x:{v:Int|v=1}):Bool:=f=x;",
    ):
        query = source_request(source)
        query["op"] = "assessment"
        query["request"].update(
            kind="source", candidates=[term(int_lit(v)) for v in (0, 1, 2, 1, 3)], capacity=4, seed="7"
        )
        yield query

    # Single candidate per linked query: no assertion of identical timing
    # or noisy Pareto ordering, but real native checker/scores must run.
    for source, value in (
        ("@minimize_cputime(f) def f:Int:=?h;", 1),
        ("@minimize_energy(f) def f:Int:=?h;", 1),
        ("@minimize_cputime(f) @minimize_energy(f) @minimize_int(f) def f:Int:=?h;", 2),
        ("@minimize_cputime(f) @minimize_size def f:Int:=?h;", 1),
        ("@require(f=1) @minimize_cputime(f) def f:Int:=?h;", 0),
        ("@require(f=1) @minimize_cputime(f) def f:Int:=?h;", 1),
        ("def f:Int:=?h; @minimize_cputime(f) def bench:Int:=f;", 1),
        ("def f:Int:=?h; @minimize_energy(f) @minimize_int(f) def bench:Int:=f;", 2),
        ("@minimize_cputime(f) def f:Int:=?h; @property(4) def law(x:Bool):Bool:=(f=1)||x;", 1),
    ):
        query = source_request(source)
        query["op"] = "assessment"
        query["request"].update(kind="source", candidates=[term(int_lit(value))], capacity=4, seed="7", resource=True)
        yield query


def mutual_corpus():
    # The source requirement cache reconstructs a whole contiguous mutual
    # suffix once per member. It does NOT share the singleton prefix and
    # expression-collection semantics. Exercise both, including source's
    # later-member split quirk, with real executable core closures/effects.
    f, g, x, y, h, h2, req, objective, prop, z, side = [
        n(t, 900 + i)
        for i, t in enumerate(("f", "g", "x", "y", "hf", "hg", "require", "objective", "property", "z", "side"))
    ]
    fn = Y.AbstractionType(x, I, I)
    fn2 = Y.AbstractionType(y, I, I)
    gid = 77

    def rec(name, ty, value, body):
        return T.Rec(name, ty, value, body, mutual_group_id=gid)

    def call(name, arg):
        return T.Application(T.Var(name), arg)

    def arithmetic(op, l, r):
        return app(op, l, r)

    def program(value, *, anchor, sibling_call, recursive=False, eager=False, unrelated=False):
        candidate = T.Hole(h if anchor == f else h2) if value is None else int_lit(value)
        f_body = candidate if anchor == f else int_lit(2)
        g_body = candidate if anchor == g else int_lit(1)
        if sibling_call == "forward":
            f_body = arithmetic("+", f_body, call(g, T.Var(x)))
        elif sibling_call == "backward":
            g_body = arithmetic("+", g_body, call(f, T.Var(y)))
        elif recursive:
            f_body = T.If(
                arithmetic("==", T.Var(x), int_lit(0)), f_body, call(g, arithmetic("-", T.Var(x), int_lit(1)))
            )
            g_body = T.If(
                arithmetic("==", T.Var(y), int_lit(0)), g_body, call(f, arithmetic("-", T.Var(y), int_lit(1)))
            )
        which = f if sibling_call != "backward" else g
        score = call(which, int_lit(2))
        tail = chain(
            [
                (req, T.If(arithmetic(">=", score, int_lit(3)), int_lit(0), int_lit(1))),
                (objective, score),
                (prop, T.Abstraction(z, arithmetic("==", call(which, T.Var(z)), int_lit(3)))),
            ]
        )
        if unrelated:
            tail = T.Let(EXTRA, app("native", T.Literal("1 // 0", S)), tail)
        if eager:
            tail = rec(side, I, printed(T.Literal("group", S), int_lit(0)), tail)
        return rec(f, fn, T.Abstraction(x, f_body), rec(g, fn2, T.Abstraction(y, g_body), tail))

    corpus = {
        "name": encode("name", prop),
        "args": [[encode("name", z), encode("type", I)]],
        "cases": [[term(int_lit(v))] for v in (0, 1, 2)],
        "case_types": [[encode("type", I)]] * 3,
    }
    for anchor, sibling, recursive in (
        (f, "forward", False),
        (f, "backward", False),
        (f, "none", True),
        (g, "forward", False),
        (g, "backward", False),
        (g, "none", True),
    ):
        for mode, goals in (
            ("cache", [goal(req, 0, "require"), goal(objective)]),
            ("require_only", [goal(req, 0, "require")]),
            ("expression", [goal(objective)]),
            ("property", [goal(prop, kind="property")]),
        ):
            kwargs = dict(anchor=anchor, sibling_call=sibling, recursive=recursive)
            yield q(
                "bundled_fitness",
                original=term(program(None, **kwargs)),
                function=encode("name", anchor),
                goals=goals,
                completed=[term(program(v, **kwargs)) for v in (0, 2, 2, 3, 2)],
                corpora=[corpus] if mode == "property" else [],
            )
    for eager, unrelated in ((True, False), (False, True), (True, True)):
        kwargs = dict(anchor=f, sibling_call="forward", eager=eager, unrelated=unrelated)
        yield q(
            "bundled_fitness",
            original=term(program(None, **kwargs)),
            function=encode("name", f),
            goals=[goal(req, 0, "require"), goal(objective), goal(objective)],
            completed=[term(program(v, **kwargs)) for v in (0, 2, 2, 3, 2)],
        )


def resource_oracle(r):
    from aeon.synthesis import resource_meters as meters
    from tempfile import TemporaryDirectory
    from pathlib import Path

    if r["kind"] == "resource_backend":
        calls = 0

        def thunk():
            nonlocal calls
            calls += 1

        chosen = meters.default_energy_meter()
        cpu, energy = meters.measure_cputime(thunk), meters.measure_energy(thunk)
        return {
            "backend": "powercap" if isinstance(chosen, meters.PowercapMeter) else "cpu_time_proxy",
            "calls": calls,
            "cpu": score_bits([cpu])[0],
            "energy": score_bits([energy])[0],
        }
    with TemporaryDirectory() as root:
        count = max(map(len, (r["initial"], r["before"], r["after"])))

        def install(values):
            for i in range(count):
                zone = Path(root) / f"intel-rapl:{i}"
                zone.mkdir(exist_ok=True)
                path = zone / "energy_uj"
                if i < len(values) and values[i] is not None:
                    path.write_text(values[i])
                else:
                    path.unlink(missing_ok=True)

        install(r["initial"])
        meter = meters.PowercapMeter()
        meter.PATTERN = root + "/intel-rapl:*/energy_uj"
        backend = "powercap" if meter.available() else "cpu_time_proxy"
        chosen = meter if backend == "powercap" else meters.CPUTimeProxyMeter()
        install(r["before"])
        calls = 0

        def thunk():
            nonlocal calls
            calls += 1
            install(r["after"])
            if r["fail_thunk"]:
                raise RuntimeError("actual thunk error")

        try:
            bits = score_bits([chosen.measure(thunk)])[0]
            status = "passed"
        except RuntimeError:
            status, bits = "evaluation_error", None
        except (OSError, ValueError):
            status, bits = "read_error", None
        return {"backend": backend, "calls": calls, "status": status, "score_bits": bits}


def measured_bit(bits):
    import math

    score = struct.unpack("!d", int(bits).to_bytes(8, "big"))[0]
    assert math.isfinite(score) and score >= 0.0, score
    return "finite_nonnegative_observation"


def mask_resource_scores(report, indices):
    # Independently validate every measured score; never replace a missing
    # dimension or an invalid score with a successful observation.
    if isinstance(report, dict):
        for key, value in report.items():
            if key == "score_bits" and isinstance(value, list) and value:
                for i in indices:
                    assert i < len(value)
                    value[i] = measured_bit(value[i])
            else:
                mask_resource_scores(value, indices)
    elif isinstance(report, list):
        for item in report:
            mask_resource_scores(item, indices)


def resource_indices(goals):
    result, offset = [], 0
    for goal in goals:
        if goal.kind in ("cputime", "energy"):
            result.extend(range(offset, offset + max(0, goal.length)))
        offset += max(0, goal.length)
    return result


def compare_resource(r, native, expected):
    if r["kind"] == "resource_backend":
        for data in (native, expected):
            for key in ("cpu", "energy"):
                data[key] = measured_bit(data[key])
    elif r["kind"] == "resource_powercap":
        for data in (native, expected):
            if data["backend"] == "cpu_time_proxy" and data["status"] == "passed":
                data["score_bits"] = measured_bit(data["score_bits"])
    elif r["kind"] == "bundled_fitness":
        goals = [Goal(g["minimize"], int(g["length"]), decode("name", g["function"]), g["kind"]) for g in r["goals"]]
        indices = resource_indices(goals)
        if indices:
            for data in (native, expected):
                mask_resource_scores(data, indices)
    return native, expected


def oracle(r):
    if r["kind"] in ("resource_backend", "resource_powercap"):
        return resource_oracle(r)
    if r["kind"] == "objective_vector":
        raw = decode_literal(r["value"])
        if r["tuple"]:
            raw = tuple(raw)
        length = r["length"] if isinstance(r["length"], bool) else int(r["length"])
        try:
            return {"status": "passed", "score_bits": score_bits(fitness_eval.as_objective_vector(raw, length))}
        except InvalidIndividualException:
            return {"status": "invalid"}
    goals = [
        Goal(
            g["minimize"],
            g["length"] if isinstance(g["length"], bool) else int(g["length"]),
            decode("name", g["function"]),
            g["kind"],
        )
        for g in r["goals"]
    ]
    original = decode("term", r["original"])
    target = decode("name", r["function"])
    order = []
    actual = fitness_eval.aeon_eval

    def observe(t, ctx):
        result = actual(t, ctx)
        if isinstance(t, (T.Let, T.Rec)) and isinstance(t.body, T.Var) and t.body.name == t.var_name:
            order.append(encode("name", t.var_name))
        elif isinstance(t, T.Rec) and t.mutual_group_id is not None:
            # Cache invokes the actual full group with the requested
            # member as tail. Record the observable query, not root name.
            members = []
            node = t
            while isinstance(node, T.Rec) and node.mutual_group_id == t.mutual_group_id:
                members.append(node.var_name)
                node = node.body
            if isinstance(node, T.Var) and node.name in members:
                order.append(encode("name", node.name))
        return result

    with patch.object(fitness_eval, "aeon_eval", observe):
        setup = io.StringIO()
        try:
            with contextlib.redirect_stdout(setup):
                from aeon.synthesis.pbt.runner import PropertyCorpus, PropertySpec, make_property_fitness

                ectx = EvaluationContext(evaluation_vars, reject_holes=True)
                properties = [
                    make_property_fitness(
                        PropertyCorpus(
                            PropertySpec(
                                decode("name", c["name"]),
                                tuple((decode("name", n), decode("type", t)) for n, t in c["args"]),
                                len(c["cases"]),
                            ),
                            tuple(tuple(decode("term", t) for t in case) for case in c["cases"]),
                        ),
                        ectx,
                        target=target,
                    )
                    for c in r.get("corpora", [])
                ]
                scorer = fitness_eval.make_bundled_fitness_evaluator(goals, ectx, target, original, properties)
        except Exception as e:
            return {"setup_status": type(e).__name__}
        result = {"setup_output": setup.getvalue(), "setup_bindings": order.copy(), "scores": []}
        order.clear()
        for raw in r["completed"]:
            output = io.StringIO()
            status = "passed"
            bits = []
            try:
                with contextlib.redirect_stdout(output):
                    bits = score_bits(scorer(decode("term", raw)))
            except SpecificationViolation:
                status = "rejected"
            except Exception:
                status = "invalid"
            result["scores"].append(
                {"status": status, "score_bits": bits, "output": output.getvalue(), "evaluated_bindings": order.copy()}
            )
            order.clear()
        return result


def normalize_status(end):
    if end["status"] == "error":
        return "invalid"
    return end["status"]


def normalize_native(r, native):
    if r["kind"] == "objective_vector":
        return native if "status" in native else {"status": normalize_status(native["end"])}
    if "setup_end" in native:
        end = native["setup_end"]
        return {"setup_status": end.get("category", end["status"])}
    result = {"setup_output": native["setup_output"], "setup_bindings": native["setup_bindings"], "scores": []}
    for score in native["scores"]:
        result["scores"].append(
            {
                "status": normalize_status(score["end"]),
                "score_bits": score["score_bits"],
                "output": score["output"],
                "evaluated_bindings": score["evaluated_bindings"],
            }
        )
    return result
