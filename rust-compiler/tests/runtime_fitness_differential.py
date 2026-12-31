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


def oracle(r):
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
