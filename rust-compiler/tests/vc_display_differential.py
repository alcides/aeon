"""Actual source display-only constraint simplification and rendering.

These tests do not solve the displayed VC or confuse a presentation rewrite
with a proof. Use source helper functions independently on the same typed
constraint wire; compare exact structure, locations, rendering and IDs.
"""

import ast
import itertools
from pathlib import Path
import random

from aeon.core import liquid as L, types as Y
from aeon.core.bind import bind_lq
from aeon.utils.name import Name, fresh_counter
from aeon.utils.location import FileLocation, SynthesizedLocation
from aeon.verification import helpers as H, vcs as V
from aeon.errors import _source_excerpt
from ast_differential import encode, decode, encode_location, decode_location
from subtyping_differential import enc_c, dec_c


def oracle(r):
    q = r["request"]
    kind = q["kind"]
    if kind == "excerpt":
        loc = decode_location(q["location"])
        ex = _source_excerpt(loc, q["source"], q["filename"])
        return dict(excerpt=ex, short=ex if ex is None or len(ex) <= 120 else ex[:117] + "...", repr=str(loc))
    old = fresh_counter.counter
    fresh_counter.counter = 0
    try:
        try:
            if kind == "expr":
                expr = H.simplify_expr(decode("liquid", q["expr"]))
                value = dict(expr=encode("liquid", expr), text=str(expr))
            else:
                vc = dec_c(q["vc"])
                if kind == "prepare":
                    displayed = H.prepare_vc_for_display(vc, preserve_goal=q["preserve"])
                    goal = H.constraint_goal(displayed)
                    value = dict(vc=enc_c(displayed), goal=encode("liquid", goal) if goal is not None else None)
                elif kind == "render":
                    value = dict(text=H.render_constraint_for_display(vc))
                elif kind == "pretty":
                    value = dict(text=H.pretty_print_constraint(vc, preserve_goal=q["preserve"]))
                elif kind == "steps":
                    value = dict(steps=[list(x) for x in H.vc_simplification_steps(vc, q["max_steps"])])
                else:
                    raise AssertionError(kind)
            return dict(value=value, fresh=str(fresh_counter.counter))
        except (AssertionError, IndexError) as e:
            return dict(error=type(e).__name__, fresh=str(fresh_counter.counter))
    finally:
        fresh_counter.counter = old


def request(kind, **kwargs):
    return dict(op="vc_display", request=dict(kind=kind, **kwargs))


def expression_corpus():
    # Real expression examples from the source simplifier test file.
    tree = ast.parse((Path(__file__).resolve().parents[2] / "tests/simplification_constraints_test.py").read_text())
    seen = set()
    for node in ast.walk(tree):
        if (
            isinstance(node, ast.Call)
            and isinstance(node.func, ast.Name)
            and node.func.id == "parse_liquid"
            and len(node.args) == 1
            and isinstance(node.args[0], ast.Constant)
            and isinstance(node.args[0].value, str)
        ):
            expr = H.parse_liquid(node.args[0].value)
            if expr is not None and node.args[0].value not in seen:
                seen.add(node.args[0].value)
                yield request("expr", expr=encode("liquid", expr))
    for op, a, b in itertools.product(
        ("+", "-", "*", "/", "%", ">", ">=", "<", "<=", "!=", "=="), (-7, 0, 7, 2**80), (-2, 0, 2)
    ):
        expr = L.LiquidApp(Name(op, 0), [L.LiquidLiteralInt(a), L.LiquidLiteralInt(b)])
        yield request("expr", expr=encode("liquid", expr))
    for op, a, b in itertools.product(
        ("+", "-", "*", "/", ">", ">=", "<", "<=", "!=", "=="), (-1.25, -0.0, 1.25), (-0.0, 0.5)
    ):
        expr = L.LiquidApp(Name(op, 0), [L.LiquidLiteralFloat(a), L.LiquidLiteralFloat(b)])
        yield request("expr", expr=encode("liquid", expr))
    # Nonzero function id still uses source constant-fold operator spelling.
    for op in ("+", "/", "%", "==", "&&", "||", "!"):
        args = [L.LiquidLiteralInt(-7), L.LiquidLiteralInt(2)] if op != "!" else [L.LiquidLiteralBool(True)]
        yield request("expr", expr=encode("liquid", L.LiquidApp(Name(op, 91), args)))
    for op in ("&&", "||"):
        yield request("expr", expr=encode("liquid", L.LiquidApp(Name(op, 0), [L.LiquidLiteralBool(True)])))


def constraints():
    # Explicit bound identities; preserve actual source locations of usages.
    x, y, z = Name("x", 10), Name("y", 20), Name("z", 30)
    cond = Name("condition", 123)
    f = Name("size", 4)
    scope = [("x", x), ("y", y), ("z", z), ("condition", cond), ("size", f)]

    def liquid(s):
        return bind_lq(H.parse_liquid(s), scope)

    def end(expr, loc=None):
        return V.LiquidConstraint(liquid(expr), loc)

    def imp(n, p, c, loc=None, ty=Y.t_int):
        return V.Implication(n, ty, liquid(p), c, loc)

    span = FileLocation("contract.ae", (2, 3), (2, 9))
    goal_span = FileLocation("contract.ae", (5, 1), (5, 5))
    yield end("x > 0")
    yield V.Conjunction(end("true && true"), end("x > 0"), span)
    yield imp(x, "true", end("y > 0"))
    yield imp(x, "x > 0", end("y > 0"))
    yield imp(x, "x == 0", end("x != 0", goal_span), span)
    yield imp(x, "x == 12", end("x < 12"))
    yield imp(x, "x == 1.0", end("x < 1.0"), ty=Y.t_float)
    yield imp(x, "x == 5", end("x < 0 || x > 10"))
    yield imp(cond, "condition == false", end("condition"), ty=Y.t_bool)
    yield imp(cond, "condition == true", end("condition"), ty=Y.t_bool)
    yield imp(x, "x == 1 && x > 0", end("x + 1 > 0"))
    yield imp(y, "y == x", imp(z, "z == y + 1", end("x > 0")))
    yield imp(x, "x > 10", imp(x, "x < 0", end("x == 5")))
    yield imp(x, "x > 10", imp(x, "x > 0", end("x == 5")))
    yield imp(x, "false", end("x > 0"))
    yield imp(x, "x > 0", end("x > 0 && y > 0"))
    yield imp(x, "size x == 3", end("size x > 0"))
    yield imp(x, "size x == 3 && x > 0", end("size x > 0"))
    yield imp(x, "size x == 3", end("x > 0 && size x > 0"))
    yield imp(x, "x == y", imp(y, "y == 0", end("x != 0")))
    yield imp(x, "x > 0", imp(y, "y > 0", imp(z, "z > 0", end("x > 1 && z > 1"))))
    yield V.UninterpretedFunctionDeclaration(
        f, Y.AbstractionType(x, Y.t_int, Y.t_int), imp(x, "size x == 3", end("size x > 0")), is_refinement=False
    )
    yield V.ReflectedFunctionDeclaration(
        f, Y.AbstractionType(x, Y.t_int, Y.t_int), (x,), liquid("x+1"), imp(y, "size y == 3", end("size y > 0"))
    )
    yield V.TypeVarDeclaration(Name("a", 1), end("x > 0"))
    # Source substitution inherits each use site and propagates outer file
    # spans only when no better original constraint span exists.
    var = L.LiquidVar(x, loc=goal_span)
    rep = L.LiquidLiteralInt(0, loc=span)
    pred = L.LiquidApp(Name("==", 0), [L.LiquidVar(x), rep], loc=span)
    goal = L.LiquidApp(Name("!=", 0), [var, L.LiquidLiteralInt(0)], loc=goal_span)
    yield V.Implication(x, Y.t_int, pred, V.LiquidConstraint(goal), span)
    rng = random.Random(12345)
    for _ in range(24):
        op = rng.choice(("==", "!=", "<", "<=", ">", ">="))
        value, limit = rng.randrange(-1000, 1001), rng.randrange(-1000, 1001)
        n = Name("renamed_argument", 987)
        pred = L.LiquidApp(Name("==", 0), [L.LiquidVar(n), L.LiquidLiteralInt(value)])
        conclusion = L.LiquidApp(Name(op, 0), [L.LiquidVar(n), L.LiquidLiteralInt(limit)])
        yield V.Implication(n, Y.t_int, pred, V.LiquidConstraint(conclusion))


def corpus():
    yield from expression_corpus()
    for c in constraints():
        wire = enc_c(c)
        for preserve in (False, True):
            yield request("prepare", vc=wire, preserve=preserve)
            yield request("pretty", vc=wire, preserve=preserve)
        yield request("render", vc=wire)
        yield request("steps", vc=wire, max_steps=32)
    source = "aé😀b\r\nnext\u2028  third\n"
    for filename, loc in (
        ("unicode.ae", FileLocation("unicode.ae", (1, 2), (1, 4))),
        ("unicode.ae", FileLocation("unicode.ae", (1, 3), (3, 7))),
        ("unicode.ae", FileLocation("unicode.ae", (3, 1), (3, 3))),
        ("unicode.ae", FileLocation("unicode.ae", (0, 1), (1, 1))),
        ("unicode.ae", FileLocation("unicode.ae", (1, 1), (12, 4))),
        ("elsewhere.ae", FileLocation("unicode.ae", (1, 1), (1, 4))),
        ("unicode.ae", SynthesizedLocation("generated")),
    ):
        yield request("excerpt", location=encode_location(loc), source=source, filename=filename)
    yield request(
        "excerpt",
        location=encode_location(FileLocation("long.ae", (1, 1), (1, 151))),
        source="😀" * 150,
        filename="long.ae",
    )
