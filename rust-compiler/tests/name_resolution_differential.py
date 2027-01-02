"""Imported-name resolution and module scope parity over typed ASTs and
independently parsed source definitions. Scope iteration order is observable
for patterns and ambiguity, so compare ordered entry lists.
"""

import json
import random
from aeon.sugar import name_resolution as R
from aeon.sugar.desugar import build_module_scopes, _refresh_inductive_constructor_scopes, _add_unqualified
from aeon.sugar.parser import parse_main_program
from aeon.sugar.bind import bind_program
from aeon.utils.name import fresh_counter
from aeon.errors import NameResolutionError, AeonError
from lark.exceptions import UnexpectedToken, UnexpectedCharacters, VisitError
from surface_ast_differential import encode
from surface_ops_differential import decode, corpus as surface_corpus


def oracle(req):
    r = req["request"]
    q = {tuple(k): decode(v) for k, v in r["qualified"]}
    u = {k: decode(v) for k, v in r["unqualified"]}
    ctors = None if r["constructors"] is None else {k: decode(v) for k, v in r["constructors"]}
    op = r["operation"]
    kind = op["kind"]
    old = fresh_counter.counter
    fresh_counter.counter = 0
    try:
        try:
            if kind == "term":
                return {
                    "value": encode(
                        R.resolve_qualified_names_in_sterm(decode(op["value"]), q, u, ctors, frozenset(op["bound"]))
                    )
                }
            if kind == "type":
                return {
                    "value": encode(
                        R.resolve_qualified_names_in_stype(decode(op["value"]), q, u, ctors, frozenset(op["bound"]))
                    )
                }
            if kind == "open":
                for bare, n in op["additions"]:
                    _add_unqualified(u, bare, decode(n))
                return {"unqualified": encode(u)}
            try:
                p = parse_main_program(op["source"], filename="test.ae")
            except (UnexpectedToken, UnexpectedCharacters, VisitError, AeonError):
                return {"error": "ParseError"}
            if op["bind"]:
                try:
                    p = bind_program(p, [], expand_classes=False)
                except AssertionError:
                    return {"error": "BindingError"}
            if kind == "definitions":
                value = [R.resolve_qualified_names_in_definition(d, q, u, ctors) for d in p.definitions]
                return {"value": encode(value), "fresh": str(fresh_counter.counter)}
            value = build_module_scopes(p.definitions, op["module"], q, u, p.inductive_decls)
            if op["refresh"]:
                if ctors is None:
                    ctors = {}
                _refresh_inductive_constructor_scopes(p.inductive_decls, value, op["module"], q, ctors)
            result = {"value": encode(value)}
        except NameResolutionError as e:
            result = {"error": "NameResolutionError", "message": str(e), "loc": encode(e.position())}
            if kind == "definitions":
                result["fresh"] = str(fresh_counter.counter)
            if kind != "module":
                return result
        result.update(
            qualified=encode(q), unqualified=encode(u), constructors=encode(ctors), fresh=str(fresh_counter.counter)
        )
        return result
    finally:
        fresh_counter.counter = old


def corpus():
    def n(text, ident=-1):
        return {"text": text, "id": str(ident)}

    loc = {"Synthesized": {"reason": "default"}}

    def node(tag, **kw):
        return {"tag": tag, "loc": loc, **kw}

    def var(text):
        return node("SVar", name=n(text))

    def qual(q, text):
        return node("SQualifiedVar", qualifier=q, name=n(text))

    def request(operation, q=(), u=(), c=None):
        return {
            "op": "resolve_names",
            "request": {"operation": operation, "qualified": list(q), "unqualified": list(u), "constructors": c},
        }

    imported = n("M_x", 31)
    q1 = [
        (("A", "x"), imported),
        (("B", "f"), n("B_f", 32)),
        (("Pair", "mk"), n("Pair_mk", 40)),
        (("Pair", "rec"), n("Pair_rec", 41)),
    ]
    u1 = [
        ("x", imported),
        ("y", n("A_y", 33)),
        ("f", n("B_f", 32)),
        ("p", n("M_p", 34)),
        ("C", n("Pair_mk", 40)),
        ("mk", n("Pair_mk", 40)),
    ]
    amb = [("x", n("__ambiguous__x")), ("mk", n("__ambiguous__mk")), ("C", n("__ambiguous__C"))]
    scopes = [
        ([], [], None),
        (q1, u1, [("mk", n("Pair_mk", 40))]),
        (q1, amb, None),
        ([(("First", "mk"), n("Pair_mk", 40)), (("First", "rec"), n("First_rec", 42)), *q1], u1, None),
        (
            [
                (("Pair", "mk"), n("Pair_mk", 40)),
                (("Pair", "rec"), n("Pair_rec", 41)),
                (("First", "mk"), n("Pair_mk", 40)),
                (("First", "rec"), n("First_rec", 42)),
            ],
            u1,
            None,
        ),
    ]
    values = {"type": [], "term": []}
    seen = set()
    for req in surface_corpus():
        r = req["request"]
        k = r["kind"]
        if k not in ("type_equal", "term_equal"):
            continue
        domain = k.removesuffix("_equal")
        for value in (r["a"], r["b"]):
            s = json.dumps(value, sort_keys=True)
            if s not in seen:
                seen.add(s)
                values[domain].append(value)
    values["term"].extend(
        [
            qual("A", "x"),
            qual("A", "missing"),
            qual("a", "m"),
            qual("n.double", "double"),
            qual("A.x", "m"),
            node("SAnonConstructor", name="mk"),
            var("x"),
            node(
                "SMatch",
                scrutinee=var("x"),
                branches=[
                    {"constructor": n("mk"), "binders": [n("x")], "body": var("x"), "qualifier": None, "loc": loc}
                ],
            ),
            node(
                "SMatch",
                scrutinee=var("x"),
                branches=[
                    {"constructor": n("mk"), "binders": [], "body": var("mk"), "qualifier": "Explicit", "loc": loc}
                ],
            ),
        ]
    )
    for domain, vs in values.items():
        for v in vs:
            for q, u, c in scopes:
                for bound in ([], ["x", "p", "mk"]):
                    yield request({"kind": domain, "value": v, "bound": bound}, q, u, c)
    sources = [
        "def f(x:Int):Int := x+y; def g(x:Int | x > 0):{y:Int|y>x} := y;",
        "def f(x:Int):(y:Int) -> {v:Int|v>x} := fun y => y;",
        "def f(x:Int):Int decreasing_by [x] := A.x x;",
        "def f(x:Int):Int := A.missing;",
        "private def f:Int:=x; theorem g(x:Int):x=x:=by smt;",
        "mutual def f(x:Int):Int := g x; def g(x:Int):Int := f x; end",
        'def native_dep:Unit:=native_import "math"; def f:Int:=x;',
        "def M_g:Int:=x; def g:Int:=M.g; def f:Int:=g;",
        "inductive Pair a | mk (x:a):Pair a; def Pair_rec:Int:=1; def Pair_mk:Int:=2; def f:Int:=Pair.mk;",
        "@label(x:=x) def f(x:Int):Int := x;",
        "def f [C Int] (x:Int):Int := x;",
        "def f(x:Int)(y:Int|y>x):Int:=x;",
        "def f:Int:= let x := x in x;",
    ]
    for source in sources:
        for q, u, c in scopes[:3]:
            for bind in (False, True):
                yield request({"kind": "definitions", "source": source, "bind": bind}, q, u, c)
                yield request(
                    {"kind": "module", "source": source, "module": "M", "bind": bind, "refresh": True}, q, u, c
                )
    for seed in range(75):
        rng = random.Random(seed)
        adds = [
            (rng.choice(["x", "y", "mk"]), n(rng.choice(["A_x", "B_x", "C_x"]), rng.randrange(4))) for _ in range(10)
        ]
        yield request({"kind": "open", "additions": adds}, q1, u1)
