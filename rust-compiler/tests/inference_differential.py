"""Actual elaboration type graph constraints, instantiation and identity traces."""

from dataclasses import fields
from unittest.mock import patch
from itertools import product
import random

import aeon.elaboration as E
from aeon.elaboration.instantiation import (
    AppliedType,
    apply_constructor,
    free_type_var_names,
    type_substitution,
    type_variable_instantiation,
)
from aeon.elaboration.context import ElaborationTypingContext, ElabTypeVarBinder
from aeon.errors import UnificationSubtypingError, UnificationFailedError
from aeon.sugar.bind import bind_sterm
from aeon.sugar.parser import mk_parser
from aeon.sugar.stypes import SType
from aeon.core.types import Kind
from aeon.utils.location import SynthesizedLocation
from aeon.utils.name import fresh_counter
from surface_ast_differential import encode
from surface_ops_differential import decode, kind
from lark.exceptions import UnexpectedCharacters, UnexpectedToken, VisitError
from aeon.errors import AeonError


def oracle(r):
    req = r["request"]
    old = fresh_counter.counter
    fresh_counter.counter = 0
    ty = mk_parser("type", filename="test.ae")
    expr = mk_parser("expression", filename="test.ae")
    if req["kind"] == "forall":
        try:
            try:
                term = expr(req["source"])
            except (UnexpectedCharacters, UnexpectedToken, VisitError, AeonError):
                return {"error": "ParseError"}
            if req["bind"]:
                term = bind_sterm(term, [])
            try:
                result = {"term": encode(E.elaborate_foralls(term))}
            except AssertionError:
                result = {"error": "AssertionError"}
            return {"result": result, "fresh": str(fresh_counter.counter)}
        finally:
            fresh_counter.counter = old
    ts, variables = [], []

    def label(v):
        return next(i for i, t in enumerate(variables) if t is v)

    def wire(v):
        if isinstance(v, E.UnificationVar):
            return {"uvar": label(v)}
        if isinstance(v, SType):
            return {"tag": type(v).__name__, **{f.name: wire(getattr(v, f.name)) for f in fields(v)}}
        if isinstance(v, (tuple, list)):
            return [wire(x) for x in v]
        return encode(v)

    def internal(t):
        return isinstance(t, (E.UnificationVar, E.Union, E.Intersection, AppliedType)) or any(
            internal(v)
            for f in fields(t)
            for v in (
                [getattr(t, f.name)]
                if isinstance(getattr(t, f.name), SType)
                else getattr(t, f.name)
                if isinstance(getattr(t, f.name), list)
                else []
            )
            if isinstance(v, SType)
        )

    def diagnostic(error, types):
        if error.context is not None:
            types = [r.type for r in error.context.requirements]
        if any(internal(t) for t in types):
            return None
        try:
            return {"message": str(error), "loc": encode(error.position())}
        except AttributeError:
            return None

    def conflict(c):
        return (
            None
            if c is None
            else {
                "requirements": [[wire(r.type), encode(r.source)] for r in c.requirements],
                "parameter": c.parameter,
                "function": encode(c.function),
            }
        )

    def state():
        return [
            {
                "name": encode(v.name),
                "kind": encode(v.kind),
                "parameter": v.parameter,
                "function": encode(v.function),
                "lower": [[wire(t), encode(v.lower_sources.get(id(t)))] for t in v.lower],
                "upper": [[wire(t), encode(v.upper_sources.get(id(t)))] for t in v.upper],
            }
            for v in variables
        ]

    original = E._polymorphic_variable

    def track(*args, **kwargs):
        v = original(*args, **kwargs)
        variables.append(v)
        return v

    memo_token = E._direction_memo.set({})
    dependency_token = E._direction_dependencies.set(set())
    try:
        for s in req["nodes"]:
            match s["kind"]:
                case "type":
                    t = ty(s["source"])
                case "var":
                    t = E.UnificationVar(
                        decode(s["name"]),
                        kind=kind(s["k"]) if s.get("k") else None,
                        parameter=s.get("parameter"),
                        function=expr(s["function"]) if s.get("function") else None,
                    )
                    variables.append(t)
                case "applied":
                    t = AppliedType(ts[s["head"]], [ts[i] for i in s["args"]])
                case "union":
                    t = E.Union([ts[i] for i in s["items"]])
                case "intersection":
                    t = E.Intersection([ts[i] for i in s["items"]])
                case _:
                    raise AssertionError(s)
            ts.append(t)
        ctx = ElaborationTypingContext([ElabTypeVarBinder(decode(n), Kind.BASE) for n in req.get("type_vars", [])])
        out = []
        with patch.object(E, "_polymorphic_variable", track):
            for s in req["steps"]:
                source = expr(s["source"]) if s.get("source") else None
                try:
                    match s["kind"]:
                        case "unify":
                            result = {"types": wire(E.unify(ctx, ts[s["sub"]], ts[s["sup"]], source))}
                        case "bound":
                            v = ts[s["var"]]
                            t = ts[s["ty"]]
                            if s["upper"]:
                                v.upper.append(t)
                                if source is not None:
                                    v.upper_sources[id(t)] = source
                            else:
                                v.lower.append(t)
                                if source is not None:
                                    v.lower_sources[id(t)] = source
                            E._invalidate_direction_memo(v)
                            result = {"ok": True}
                        case "constrain":
                            ts[s["var"]].constrain_upper(ts[s["ty"]])
                            result = {"ok": True}
                        case "direction":
                            result = {"types": wire(E.extract_direction(ts[s["ty"]]))}
                        case "substitute":
                            op = type_variable_instantiation if s["inst"] else type_substitution
                            t = op(ts[s["ty"]], decode(s["alpha"]), ts[s["beta"]])
                            result = {"type": wire(t), "alias": next((i for i, v in enumerate(ts) if t is v), None)}
                            ts.append(t)
                        case "free":
                            names = free_type_var_names(ts[s["ty"]], include_bound=s["bound"])
                            result = {"names": [encode(n) for n in sorted(names, key=lambda n: (n.name, n.id))]}
                        case "export":
                            # Explicit native boundary: inference-internal types cannot escape.
                            t = ts[s["ty"]]
                            result = {"error": "InternalType"} if internal(t) else {"type": wire(t)}
                        case "apply":
                            t = apply_constructor(
                                ts[s["head"]], [ts[i] for i in s["args"]], SynthesizedLocation("default")
                            )
                            result = {"type": wire(t)}
                            ts.append(t)
                        case "resolve" | "replace" | "collapse" | "remove":
                            t = ts[s["ty"]]
                            if s["kind"] == "resolve":
                                t = E._resolve_uvars(t)
                            elif s["kind"] == "replace":
                                t = E.replace_unification_variables(ctx, t)[0]
                            elif s["kind"] == "collapse":
                                t = E.handle_unification_in_type(ctx, t)
                            else:
                                t = E.remove_unions_and_intersections(ctx, t)
                            result = {"type": wire(t)}
                            ts.append(t)
                        case "merge":
                            result = {"type": wire(E._merge_inferred_refinements(ts[s["left"]], ts[s["right"]]))}
                        case "same":
                            result = {"same": E._same_inferred_type(ts[s["left"]], ts[s["right"]])}
                        case "base_subtype":
                            result = {"subtype": E._base_subtype(ts[s["sub"]], ts[s["sup"]])}
                        case "equal":
                            a, b = ts[s["left"]], ts[s["right"]]
                            result = {"equal": a == b, "identity": a is b}
                        case _:
                            raise AssertionError(s)
                except UnificationSubtypingError as error:
                    result = {
                        "error": "UnificationSubtypingError",
                        "sub": wire(error.subtype),
                        "sup": wire(error.suptype),
                        "source": encode(error.expr),
                        "context": conflict(error.context),
                        "diagnostic": diagnostic(error, [error.subtype, error.suptype]),
                    }
                except UnificationFailedError as error:
                    result = {
                        "error": "UnificationFailedError",
                        "first": wire(error.conflict1),
                        "second": wire(error.conflict2),
                        "resolved": wire(error.resolved_types),
                        "context": conflict(error.context),
                        "source": encode(error.expr),
                        "diagnostic": diagnostic(error, error.resolved_types or (error.conflict1, error.conflict2)),
                    }
                except AssertionError:
                    result = {"error": "AssertionError"}
                out.append({"result": result, "variables": state(), "fresh": str(fresh_counter.counter)})
        return out
    finally:
        E._direction_memo.reset(memo_token)
        E._direction_dependencies.reset(dependency_token)
        fresh_counter.counter = old


def corpus():
    def n(text, ident=-1):
        return {"text": text, "id": str(ident)}

    def t(s):
        return {"kind": "type", "source": s}

    def v(i, k=None):
        return {"kind": "var", "name": n("uv", 100 + i), "k": k}

    def app(h, *args):
        return {"kind": "applied", "head": h, "args": list(args)}

    def u(sub, sup, source=None):
        return {"kind": "unify", "sub": sub, "sup": sup, "source": source}

    def b(var, ty, upper=False, source=None):
        return {"kind": "bound", "var": var, "ty": ty, "upper": upper, "source": source}

    def d(ty):
        return {"kind": "direction", "ty": ty}

    def s(ty, beta, alpha="a", inst=False):
        return {"kind": "substitute", "ty": ty, "alpha": n(alpha), "beta": beta, "inst": inst}

    def f(ty, bound=False):
        return {"kind": "free", "ty": ty, "bound": bound}

    def a(head, *args):
        return {"kind": "apply", "head": head, "args": list(args)}

    def req(nodes, steps, vars=()):
        return {
            "op": "inference",
            "request": {"kind": "graph", "nodes": nodes, "steps": steps, "type_vars": list(vars)},
        }

    types = [
        "Int",
        "Bool",
        "Top",
        "a",
        "b",
        "List Int",
        "List Bool",
        "List a",
        "(x:Int)->Int",
        "(y:Int)->Top",
        "(1 x:Int)->Bool",
        "{v:Int | v>0}",
        "forall a:B, (x:a)->a",
        "forall a:B, a",
        "forall b:B, (x:a)->b",
        "forall b:B, forall a:B, (x:b)->a",
        "forall <p:Int -> Bool>, {v:Int | p v}",
    ]
    for left, right in product(types, repeat=2):
        yield req([t(left), t(right)], [u(0, 1, "x"), d(0), d(1)])
    for src, rep, inst in product(types, ["Int", "a", "b", "List", "List b", "{v:Int | v>0}"], [False, True]):
        yield req([t(src), t(rep)], [s(0, 1, inst=inst), f(0), f(1, True)])
    for src in types:
        yield req([t(src), v(1), v(2), t("Bool")], [s(0, 1), b(1, 3), d(1), s(0, 2, inst=True), f(1), f(2, True)])
    yield req(
        [v(0), v(1), v(2), t("Int"), t("Int"), t("Bool")],
        [u(3, 0, "x"), u(0, 1), u(1, 2), u(2, 0), d(0), d(1), u(0, 4, "y"), u(5, 1, "z"), d(0), d(2), u(3, 0), d(1)],
    )
    yield req(
        [v(0), t("Int"), t("Int"), t("{v:Int | v>0}")],
        [
            b(0, 1),
            d(0),
            b(0, 1, source="x"),
            d(0),
            b(0, 2, source="y"),
            d(0),
            {"kind": "constrain", "var": 0, "ty": 3},
            d(0),
        ],
    )
    for k in (None, {"Arrow": ["Base", "Base"]}):
        for x, y in product(["List", "Pair Int", "a", "b", "Int"], repeat=2):
            yield req([v(0, k), t(x), t(y)], [u(1, 0, "x"), u(0, 2, "y"), d(0)])
    for constructor in ("List Int", "Pair Int Bool", "List", "a Int", "Int"):
        yield req(
            [v(0, {"Arrow": ["Base", "Base"]}), v(1), app(0, 1), t(constructor)],
            [u(2, 3, "x"), d(0), d(1), a(0, 1), f(2, True)],
            vars=[n("a")],
        )
        yield req([v(0), v(1), app(0, 1), t(constructor)], [u(3, 2), d(0), d(1)])
    yield req(
        [
            v(0),
            t("a"),
            t("b"),
            app(0, 1),
            app(3, 2),
            {"kind": "union", "items": [3, 2]},
            {"kind": "intersection", "items": [1, 3]},
        ],
        [
            a(3, 2),
            s(4, 2),
            s(5, 2),
            s(6, 2, inst=True),
            f(5),
            f(6, True),
            {"kind": "export", "ty": 3},
            {"kind": "export", "ty": 2},
        ],
    )
    for seed in range(90):
        rng = random.Random(seed)
        nodes = [v(i) for i in range(3)] + [t(q) for q in ["Int", "Bool", "a", "List Int", "{v:Int | v>0}", "Top"]]
        steps = []
        for _ in range(12):
            i = rng.randrange(3)
            j = rng.randrange(len(nodes))
            # Direct graph edges exercise cyclic direction traversal without
            # triggering the source's known recursive diagnostic formatter.
            steps.extend([b(i, j, rng.choice([True, False])), d(rng.randrange(3)), f(i, True)])
        yield req(nodes, steps)
    for source in [
        "let x : a := 3; x",
        "let x : Int := 3; x",
        "let x : (List a) := ?h; x",
        "let x : forall a:B, (x:a)->a := ?h; x",
        "let x : {v:a | true} := ?h; x",
        "fun x => x",
        "1",
        "?h",
        "let x = 1; x",
        "if true then 1 else 2",
        "let x : a := ?h; let y : b := ?g; y",
    ]:
        for bind in (False, True):
            yield {"op": "inference", "request": {"kind": "forall", "source": source, "bind": bind}}

    # Source inference collapse, alpha-equivalent dependent arrows and
    # inferred element refinements. Concrete conflicting refinements remain
    # distinct; successful inference is not SMT verification.
    comparisons = types + [
        "(y:Int)->Int",
        "(y:Int)->{v:Int | v>y}",
        "(x:Int)->{v:Int | v>x}",
        "{x:Int | x>1}",
        "{v:Int | ?p v}",
        "List {v:Int | ?p v}",
        "List {v:Int | v>0}",
    ]
    for left, right in product(comparisons, repeat=2):
        yield req(
            [t(left), t(right)],
            [
                {"kind": "same", "left": 0, "right": 1},
                {"kind": "merge", "left": 0, "right": 1},
                {"kind": "base_subtype", "sub": 0, "sup": 1},
            ],
        )
    for left, right in product(comparisons, repeat=2):
        yield req(
            [v(0), t(left), t(right)],
            [b(0, 1, source="x"), b(0, 2, source="y"), {"kind": "replace", "ty": 0}, {"kind": "collapse", "ty": 0}],
        )
    for left, right in product(["Int", "Bool", "Top", "List Int", "List Bool"], repeat=2):
        poly = v(0)
        poly.update(parameter="a", function="f")
        yield req([poly, t(left), t(right)], [u(1, 0, "f 1"), u(0, 2, "f true"), {"kind": "collapse", "ty": 0}])
    yield req(
        [v(0), v(1), app(0, 1), t("List"), t("Int")],
        [b(0, 3), b(1, 4), {"kind": "resolve", "ty": 2}, {"kind": "collapse", "ty": 2}],
    )
