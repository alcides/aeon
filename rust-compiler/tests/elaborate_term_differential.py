"""Actual bidirectional elaboration, before inference/dictionary removal."""

from dataclasses import fields
from itertools import product
from unittest.mock import patch

import aeon.elaboration as E
from aeon.elaboration.context import ElaborationTypingContext
from aeon.sugar.ast_helpers import st_top
from aeon.sugar.parser import mk_parser
from aeon.sugar.program import STerm, SLiteral
from aeon.sugar.stypes import SType
from aeon.errors import (
    UnificationSubtypingError,
    UnificationFailedError,
    UnificationUnknownTypeError,
    MethodResolutionError,
    InstanceResolutionError,
    TypeClassError,
    NonOrderableComparisonError,
)
from aeon.utils.name import fresh_counter
from surface_ast_differential import encode
from surface_ops_differential import decode
from lark.exceptions import UnexpectedCharacters, UnexpectedToken, VisitError
from aeon.errors import AeonError


def run(ctx, term, expected, spine=False, complete=False):
    """Observe actual allocations; never prepopulate or replay native bounds."""
    variables = []
    orig = E.UnificationVar.__init__

    def track(v, *args, **kwargs):
        orig(v, *args, **kwargs)
        variables.append(v)

    def wire(v):
        if isinstance(v, E.UnificationVar):
            return {"uvar": next(i for i, t in enumerate(variables) if t is v)}
        if isinstance(v, (SType, STerm)):
            if isinstance(v, SLiteral):
                return encode(v)
            return {"tag": type(v).__name__, **{f.name: wire(getattr(v, f.name)) for f in fields(v)}}
        if isinstance(v, (tuple, list)):
            return [wire(x) for x in v]
        return encode(v)

    def internal(t):
        if isinstance(t, (E.UnificationVar, E.Union, E.Intersection, E.AppliedType)):
            return True
        if isinstance(t, (SType, STerm)):
            return any(internal(getattr(t, f.name)) for f in fields(t))
        if isinstance(t, (list, tuple)):
            return any(internal(x) for x in t)
        return False

    def diagnostic(error, types):
        if error.context is not None:
            types = [r.type for r in error.context.requirements]
        if (
            any(internal(t) for t in types)
            or internal(error.expr)
            or (error.context is not None and any(internal(r.source) for r in error.context.requirements))
        ):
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
                "requirements": [[wire(r.type), wire(r.source)] for r in c.requirements],
                "parameter": c.parameter,
                "function": encode(c.function),
            }
        )

    def error(e):
        if isinstance(e, UnificationUnknownTypeError):
            return {"error": type(e).__name__, "term": wire(e.term)}
        if isinstance(e, InstanceResolutionError):
            return {"error": type(e).__name__, "class_name": e.class_name, "head": e.head, "loc": encode(e.loc)}
        if isinstance(e, TypeClassError):
            return {"error": type(e).__name__, "message": str(e), "loc": encode(e.loc)}
        if isinstance(e, NonOrderableComparisonError):
            return {"error": type(e).__name__, "operator": e.operator, "type_name": e.type_name, "loc": encode(e.loc)}

        if isinstance(e, MethodResolutionError):
            return {"error": type(e).__name__, "method": e.method, "base": e.type_name, "loc": encode(e.loc)}
        if isinstance(e, UnificationSubtypingError):
            return {
                "error": type(e).__name__,
                "sub": wire(e.subtype),
                "sup": wire(e.suptype),
                "source": wire(e.expr),
                "context": conflict(e.context),
                "diagnostic": diagnostic(e, [e.subtype, e.suptype]),
            }
        if isinstance(e, UnificationFailedError):
            return {
                "error": type(e).__name__,
                "first": wire(e.conflict1),
                "second": wire(e.conflict2),
                "resolved": wire(e.resolved_types),
                "source": wire(e.expr),
                "context": conflict(e.context),
                "diagnostic": diagnostic(e, e.resolved_types or (e.conflict1, e.conflict2)),
            }
        return {"error": type(e).__name__}

    errors = []
    memo = E._direction_memo.set({})
    deps = E._direction_dependencies.set(set())
    try:
        with patch.object(E.UnificationVar, "__init__", track):
            try:
                if expected is None:
                    result, ty = E.elaborate_synth(ctx, term)
                elif spine:
                    result, ty = E._elaborate_check_spine(ctx, term, expected, errors), None
                    if complete:
                        if not errors:
                            result = E._remove_unification_spine(ctx, result, errors)
                        if errors:
                            result = None
                else:
                    result, ty = E.elaborate_check(ctx, term, expected), None
                result = {"term": wire(result), "type": wire(ty)}
            except (AeonError, AssertionError, ValueError, RecursionError) as e:
                result = error(e)
            return {
                "result": result,
                "errors": [error(e) for e in errors],
                "vars": [
                    {
                        "name": encode(v.name),
                        "kind": encode(v.kind),
                        "parameter": v.parameter,
                        "function": encode(v.function),
                        "lower": [[wire(t), wire(v.lower_sources.get(id(t)))] for t in v.lower],
                        "upper": [[wire(t), wire(v.upper_sources.get(id(t)))] for t in v.upper],
                    }
                    for v in variables
                ],
                "fresh": str(fresh_counter.counter),
            }
    finally:
        E._direction_memo.reset(memo)
        E._direction_dependencies.reset(deps)


def connected(ctx, term, complete=False):
    try:
        term = E.elaborate_foralls(term)
    except AssertionError:
        return {"error": "AssertionError"}
    return run(ctx, term, st_top, True, complete)


def oracle(r):
    req = r["request"]
    old = fresh_counter.counter
    fresh_counter.counter = 0
    try:
        ty = mk_parser("type", filename="test.ae")
        expr = mk_parser("expression", filename="test.ae")
        ctx = ElaborationTypingContext()
        try:
            for n, s in req.get("bindings", []):
                ctx = ctx.with_var(decode(n), ty(s))
            term = expr(req["source"])
            expected = ty(req["expected"]) if req["expected"] is not None else None
        except (UnexpectedCharacters, UnexpectedToken, VisitError, AeonError):
            return {"error": "ParseError"}
        if req.get("foralls"):
            try:
                term = E.elaborate_foralls(term)
            except AssertionError:
                return {"error": "AssertionError"}
        return run(ctx, term, expected, req.get("spine", False), req.get("complete", False))
    finally:
        fresh_counter.counter = old


def corpus():
    def n(s, ident=-1):
        return {"text": s, "id": str(ident)}

    bindings = [
        (n("x", 20), "Int"),
        (n("x", 21), "Bool"),
        (n("i"), "Int"),
        (n("p"), "Bool"),
        (n("id"), "forall a:B, (x:a) -> a"),
        (n("choose"), "forall a:B, (x:a) -> (y:a) -> a"),
        (n("neg"), "(x:Int) -> Int"),
        (n("k"), "(x:Int) -> (y:Bool) -> Int"),
        (n("+"), "(x:Int) -> (y:Int) -> Int"),
        (n("&&"), "(x:Bool) -> (y:Bool) -> Bool"),
        (n("Box.map"), "(f:(x:Int) -> Int) -> (b:Box) -> Box"),
        (n("Box_get"), "(b:Box) -> Int"),
        (n("b"), "Box"),
        (n("dep"), "(x:Int) -> {y:Int | y > x}"),
        (n("pred"), "forall <r:Int -> Bool>, (x:{v:Int | r v}) -> Int"),
    ]

    def req(source, expected=None, *, bs=bindings, foralls=False, spine=False):
        return {
            "op": "elaborate_term",
            "request": {"source": source, "expected": expected, "bindings": bs, "foralls": foralls, "spine": spine},
        }

    expressions = [
        "1",
        "true",
        "1.5",
        '"é😀"',
        "x",
        "absent",
        "?todo",
        "id",
        "id 1",
        "id true",
        "choose 1 2",
        "choose 1 true",
        "choose true 1",
        "choose (id 1) (id true)",
        "id{Int}",
        "id{Int} 2",
        "id{Bool} 2",
        "neg{Int}",
        "neg 1",
        "neg true",
        "fun x => x",
        "fun x => 1",
        "fun x => neg x",
        "fun x => x 1",
        "fun x => choose x 1",
        "if true then 1 else 2",
        "if 1 then 1 else 2",
        "if p then i else true",
        "if p then ?a else ?b",
        "let x := 1 in x",
        "let f := id in f 1",
        "let x := id 1 in choose x true",
        "let f := fun x => x in f true",
        "(1 : Int)",
        "(true : Int)",
        "(id 1 : Int)",
        "(fun x => x : (x:Int) -> Int)",
        "(b).get",
        "(b).map neg",
        "(b).map",
        "(i).get",
        "(absent).get",
        "(if p then b else b).get",
        "let x : Int := 1 in x",
        "let x : Bool := 1 in x",
        "let f : forall a:B, (x:a) -> a := Λ a:B => fun x => x in f 1",
        "let x : {v:Int | v>0} := 1 in x",
        "dep 1",
        "pred 1",
        "pred{|fun x => true|} 1",
        "id (pred 1)",
        "id ?",
        "1 2",
        "true 1",
    ]
    for source, expected in product(expressions, [None, "Int", "Bool", "Top", "(x:Int) -> Int", "{v:Int | v>0}"]):
        yield req(source, expected)
    for source, expected in product(
        ["fun x => x", "id", "fun x => neg x", "let f := fun x => x in f"],
        ["forall a:B, (x:a) -> a", "forall a:B, (x:a) -> Int"],
    ):
        yield req(source, expected, foralls=True)
    for src, ty in product(["1", "true", "x", "id 1", "neg true", "choose 1 true"], ["Int", "Bool"]):
        yield req(
            src,
            ty,
            bs=[
                (n("x"), "Int"),
                (n("id"), "forall a:B, (x:a) -> a"),
                (n("choose"), "forall a:B, (x:a) -> (y:a) -> a"),
                (n("neg"), "(x:Int) -> Int"),
            ],
        )


def connected_corpus():
    from module_differential import fixture

    root = fixture()
    project = root / "project"
    package = root / "installed/aeon"

    def req(source):
        return {
            "op": "desugar",
            "request": {
                "source": source,
                "cwd": str(project),
                "package": str(package),
                "main_hole": True,
                "module": None,
                "bind_result": True,
                "elaborate": True,
            },
        }

    for source in [
        "",
        "def main:Int:=1;",
        "def main:Bool:=1;",
        "def f(x:Int):Int:=x+1; def main:Int:=f 0;",
        "def f(x:Int):Int:=true; def g(x:Bool):Bool:=1; def h:Int:=f 2;",
        "def f(x:a):a:=x; def main:Int:=f 1;",
        "def f(x:a):a:=x; def main:Int:=f true;",
        "def f(x:a)(y:a):a:=x; def main:Int:=f 1 true;",
        "def f(x:Int):{v:Int | v>x}:=x+1; def main:Int:=f 1;",
        "def f(x:Int):{v:Int | v>x}:=x+1; def main:Int:=f true;",
        "def f(x:Int):Int:=if x=0 then 1 else f (x-1);",
        "def f(x:Int):Int:=?hole;",
        "def f(x:Int):Int:=unknown;",
        "def Int.double(x:Int):Int:=x+x; def main:Int:=1.double;",
        "def Int.double(x:Int):Int:=x+x; def main:Int:=let x:Int:=1 in x.double;",
        "def Int.plus(x:Int)(y:Int):Int:=x+y; def main:Int:=(1.plus 2).plus 4;",
        "def Int.apply(f:(y:Int) -> Int)(x:Int):Int:=f x; def main:Int:=1.apply (fun x => x+1);",
        "def Int.apply(f:(y:Int) -> Int)(x:Int):Int:=f x; def main:(x:Int) -> Int:=1.apply;",
        "def main:Int:=1.nope;",
        "def main:Int:=?a.nope;",
        'type Box; def Box.get(x:Box):Int:=native "lambda x: x"; def main(x:Box):Int:=x.get;',
        "inductive T | mk (x:Int):T\nopen T; def f(t:T):Int:=match t with | mk x => x;",
        "inductive T | mk:T\n def f:T:=.mk;",
        "def id : forall t:B, forall <p:t -> Bool>, (x:t<p>) -> t<p> := Λ t:B => Λ <p:t -> Bool> => fun x => x; def main:Int:=id 1;",
        "class Eq (a:B) where eq : (x:a) -> (y:a) -> Bool; instance : Eq Int where eq x y := x=y; def main:Bool:=eq 1 2;",
        "class Eq (a:B) where eq : (x:a) -> (y:a) -> Bool; def f [Eq Int](x:Int):Bool:=eq x x;",
        'def f(x:Int):Int:=native "lambda x: x"; def main:Int:=f 1;',
        "theorem ok(x:Int):x=x:=by smt;",
        "def f(x:Int):Int:=let 1 y:=x in y;",
    ]:
        yield req(source)
    for a, b, expected in product(["0", "true", "1.5", "?hole"], ["0", "true", "1.5"], ["Int", "Bool", "Float"]):
        yield req(f"def choose(x:a)(y:a):a:=x; def main:{expected}:=choose {a} {b};")
    for a, b in product(["Int", "Bool", "Float"], ["1", "true", "1.5"]):
        yield req(f"namespace M\ndef id(x:a):a:=x;\nend M\ndef main:{a}:=M.id {b};")
    eq = "class Eq (a:B) where eq:(x:a)->(y:a)->Bool; "
    inst = "instance : Eq Int where eq x y := x = y; "
    for a, b in product(["0", "true", "1.5", "?hole"], ["0", "true", "1.5"]):
        yield req(eq + inst + f"def main:Bool:=eq {a} {b};")
    yield req(eq + "instance : Eq Bool where eq x y := if x then y else false; def main:Bool:=eq true false;")
    yield req(eq + "def main:Bool:=eq 1 1;")
    yield req(eq + inst + "def f [Eq a](x:a):Bool:=eq x x; def main:Bool:=f 7;")
    yield req(
        eq
        + inst
        + "inductive Box a | box(x:a):Box a\ninstance [Eq a]:Eq (Box a) where eq x y := true; def main:Bool:=eq (box 1) (box 2);"
    )
    # Actual source fixtures for class dictionaries, constraints, default
    # methods and higher-kinded class signatures, not just invented syntax.
    import typeclass_differential

    seen = set()
    for fixture_request in typeclass_differential.corpus():
        source = fixture_request["source"]
        if source not in seen and "class " in source:
            seen.add(source)
            yield req(source)
    # Pull method and refinement examples from source tests. This exercises
    # actual desugar/name resolution of a receiver, not an already-resolved AST.
    import ast
    from pathlib import Path

    root = Path(__file__).resolve().parents[2]
    for filename in (
        "method_call_test.py",
        "parametric_refinements_test.py",
        "nary_refinements_test.py",
        "multiple_errors_test.py",
    ):
        parsed = ast.parse((root / "tests" / filename).read_text())
        for node in ast.walk(parsed):
            if isinstance(node, ast.Constant) and isinstance(node.value, str):
                source = node.value
                if ("def " in source or "inductive " in source) and ";" in source and source not in seen:
                    seen.add(source)
                    yield req(source)
    yield req(
        "def bad(x:Int):Int:=missing; def later(x:Int):Int:=bad x; def ordering(x:Int):Int:=if true < false then 0 else 1;"
    )
    # A real source import supplies the library's receiver-position method.
    yield req(
        "open List\ndef inc(x:Int):Int:=x+1; def main:Int:=let xs:List Int:=cons 1 (cons 2 nil) in (xs.map inc).sum;"
    )

    # Real main takes the process argument. Retain the deliberately invalid
    # nullary main tests as separate negatives, but also check valid entry
    # signatures through the complete first-pass pipeline.
    for source in [
        "def main(args:Int):Int:=1;",
        "def id(x:a):a:=x; def Int.double(x:Int):Int:=x+x; def main(args:Int):Int:=id (1.double);",
        "def Int.apply(f:(y:Int)->Int)(x:Int):Int:=f x; def main(args:Int):Int:=1.apply (fun x => x+1);",
        "def Int.apply(f:(y:Int)->Int)(x:Int):Int:=f x; def main(args:Int):Int:=let f:(y:Int)->Int:=1.apply in f 2;",
        "def f(x:Int):{v:Int | v>x}:=x+1; def main(args:Int):Int:=f 1;",
        "def id : forall t:B, forall <p:t -> Bool>, (x:t<p>) -> t<p> := Λ t:B => Λ <p:t -> Bool> => fun x => x; def main(args:Int):Int:=id 1;",
        eq + inst + "def main(args:Int):Bool:=eq 1 2;",
        eq + inst + "def main(args:Int):Bool:=eq 1 true;",
        eq + "def main(args:Int):Bool:=eq 1 2;",
        "def bad(x:Int):Int:=missing; def later(x:Int):Int:=bad x; def ordering(x:Int):Int:=if true < false then 0 else 1; def main(args:Int):Int:=later 1;",
    ]:
        yield req(source)
    for a, b, expected in product(["0", "true", "1.5"], ["0", "true", "1.5"], ["Int", "Bool"]):
        yield req(f"def choose(x:a)(y:a):a:=x; def main(args:Int):{expected}:=choose {a} {b};")


def second_pass_corpus():
    for r in connected_corpus():
        yield {**r, "request": {**r["request"], "complete_elaboration": True}}
    for r in corpus():
        req = r["request"]
        if req.get("expected") is not None:
            yield {**r, "request": {**req, "spine": True, "complete": True}}
    # Real installed library sources, not intentionally incomplete import
    # fixtures. Exercise native name resolution all the way through phase two.
    from pathlib import Path
    from module_differential import fixture

    root = fixture()
    package = Path(__file__).resolve().parents[2] / "aeon"
    for src in [
        "open List\ndef inc(x:Int):Int:=x+1; def main(args:Int):Int:=let xs:List Int:=cons 1 (cons 2 nil) in (xs.map inc).sum;",
        "open List\ndef main(args:Int):Int:=let xs:List Int:=cons 1 (cons 2 nil) in xs.length;",
        "open List\ndef main(args:Int):Int:=let xs:List Int:=cons 1 nil in let ys:List Int:=cons 2 nil in (xs.append ys).sum;",
        "open Either\ndef main(args:Int):Int:=0;",
        "open Math\ndef main(args:Int):Int:=0;",
        "open Refinement\ndef main(args:Int):Int:=1;",
    ]:
        yield {
            "op": "desugar",
            "request": {
                "source": src,
                "cwd": str(root / "project"),
                "package": str(package),
                "main_hole": True,
                "module": None,
                "bind_result": True,
                "elaborate": True,
                "complete_elaboration": True,
            },
        }
    # These are concrete refinement-method cases from the test template.
    prefix = "type Box; def Box.at(box:Box)(index:Int):Int:=uninterpreted; def Box.shifted(offset:Int)(box:Box):Int:=uninterpreted; "
    for pred in [
        "r.at 0 = box.at 0",
        "r.shifted 1 = box.shifted 1",
        "if flag then r.at 0 = box.at 0 else true",
        "r.missing = box.missing",
    ]:
        src = prefix + f"def keep(box:Box)(flag:Bool):{{r:Box | {pred}}}:=box; def main(args:Int):Int:=0;"
        yield {
            "op": "desugar",
            "request": {
                "source": src,
                "cwd": str(root / "project"),
                "package": str(package),
                "main_hole": True,
                "module": None,
                "bind_result": True,
                "elaborate": True,
                "complete_elaboration": True,
            },
        }
    wrapper = "def id : (x : t<p>) -> t<p> := fun x => x; def wrap : (x : t<p>) -> t<p> := fun x => id{t}{|fun v => v = x|} x;"
    for value, bound in [(4, 0), (1, 10), (4, 10)]:
        src = wrapper + f"def main(args:Int):Unit:=a : Int | a>0 := {value}; b : Int | b>{bound} := wrap a; print b;"
        yield {
            "op": "desugar",
            "request": {
                "source": src,
                "cwd": str(root / "project"),
                "package": str(package),
                "main_hole": True,
                "module": None,
                "bind_result": True,
                "elaborate": True,
                "complete_elaboration": True,
            },
        }
