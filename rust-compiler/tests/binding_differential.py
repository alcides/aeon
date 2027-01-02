"""Source → parse → bind, independently on both implementations.

The surface program comparison intentionally uses expand_classes=False: it
covers the renaming phase after expansion, not the still-unported typeclass
expansion. Incoming bindings exercise existing IDs and textual shadowing.
"""

import surface_ast_differential
import parser_differential
import ast_differential
import json
from copy import deepcopy


def corpus():
    # The complete semantic parser corpus also reaches the binder on valid
    # inputs. Invalid syntax and semantic failures must still reject.
    for req in surface_ast_differential.corpus():
        yield {**req, "bind": True}
    for req in parser_differential.corpus():
        yield {**req, "bind": True}
    seen = set()
    for req in ast_differential.corpus():
        r = req["request"]
        if r["kind"] not in ("term", "type", "liquid"):
            continue
        for value in (r["a"], r["b"]):
            key = (r["kind"], json.dumps(value, sort_keys=True))
            if key in seen:
                continue
            seen.add(key)
            for scope in ([], [["x", {"text": "incoming", "id": "99"}], ["a", {"text": "a", "id": "100"}]]):
                yield {
                    "op": "ast",
                    "request": {"kind": "bind_core_" + r["kind"], "value": value, "incoming": scope, "populate": False},
                }
    # Concrete source tests include mutual forward calls and decreasing measures.
    from pathlib import Path
    import ast as python_ast

    root = Path(__file__).resolve().parents[2]
    for filename in ("mutual_recursion_test.py", "decreasing_by_test.py"):
        for node in python_ast.walk(python_ast.parse((root / "tests" / filename).read_text())):
            if (
                isinstance(node, python_ast.Constant)
                and isinstance(node.value, str)
                and "def " in node.value
                and "decreasing_by" in node.value
            ):
                yield {"op": "parse_surface_ast", "source": node.value, "bind": True}

    # Native core binding sees already lowered, prebound mutual definitions.
    def name(text, ident=-1):
        return {"text": text, "id": str(ident)}

    loc = {"Synthesized": {"reason": "default"}}

    def node(tag, **fields):
        return {"loc": loc, "node": {"tag": tag, **fields}}

    def var(n):
        return node("var", name=n)

    integer = node("constructor", name=name("Int", 0), args=[], refinements=[])
    f, g, x, y = name("f", 91), name("g", 92), name("x"), name("y")

    def rec(n, arg, callee, body, group, metrics):
        return node(
            "rec",
            var_name=n,
            var_type=node("abstraction", var_name=arg, var_type=integer, result=integer, multiplicity="Omega"),
            var_value=node("abstraction", var_name=arg, body=node("application", fun=var(callee), arg=var(arg))),
            body=body,
            decreasing_by=metrics,
            multiplicity="Omega",
            mutual_group_id=group,
            companions=[],
        )

    term = rec(f, x, g, rec(g, y, f, var(f), "123", [var(y)]), "123", [var(x)])
    scope = [["f", f], ["g", g]]
    for populate in (False, True):
        yield {
            "op": "ast",
            "request": {"kind": "bind_core_term", "value": term, "incoming": scope, "populate": populate},
        }
    for group in (None, "123", "124"):
        v = deepcopy(term)
        v["node"]["body"]["node"]["mutual_group_id"] = group
        yield {"op": "ast", "request": {"kind": "populate_mutual", "value": v}}
    cases = {
        "program": [
            "type String; type Int; def f(x:String):String := x;",
            "def f(x:Int):Int := x; def g(x:Bool):Bool := x; def h:Int:=x;",
            "mutual def even(n:Int):Bool := odd (n-1); def odd(n:Int):Bool := even (n-1); end",
            "inductive Tree | leaf : Tree | node (xs:Forest):Tree; inductive Forest | empty:Forest | cons(t:Tree)(ts:Forest):Forest",
            "inductive A | a(n:Int): {x:A | size x == n} + size (x:A):Int; inductive B | b(n:Int): {x:B | size x == n} + size(x:B):Int;",
            "def f forall <p:Int -> Bool> (x:Int<p>):Int<p> := x;",
            "def id (x:Int): Int := x; def g:Int := let x := 1 in let x := x in x;",
            "def g:Int := match x with | .C x => x | .D x => x;",
            "def f (x:Int) : Int := ?h; def g:Int:=?h;",
            "def f (x:Int): Int := fun x => x;",
        ],
        "expression": [
            "fun x => fun x => x",
            "let x := x in x",
            "let x : Int := x; x",
            "fun x => (x : {x:Int | p x})",
            "f x",
            "x",
            "A.x",
            "match x with | C x => x | D x => x",
            "Λ a:B => fun x => (x : a)",
            "Λ <p:Int -> Bool> => f {| p |}",
            "?h",
            "by simp []",
        ],
        "type": [
            "forall a:B, (x:a) -> {y:a | p x y}",
            "forall <p:Int -> Bool>, (x: Int<p>) -> Int<p>",
            "(x:{x:Int|x>0}) -> {x:Int|p x}",
            "C a",
            "Int",
        ],
    }
    incoming = [
        [],
        [["x", {"text": "x", "id": "900"}], ["p", {"text": "p", "id": "901"}]],
        [
            ["x", {"text": "outer", "id": "800"}],
            ["x", {"text": "inner", "id": "801"}],
            ["Int", {"text": "Int", "id": "802"}],
            ["a", {"text": "a", "id": "803"}],
            ["C", {"text": "C", "id": "804"}],
        ],
    ]
    for domain, sources in cases.items():
        for scope in incoming:
            for source in sources:
                yield {"op": "parse_surface_ast", "domain": domain, "source": source, "bind": True, "incoming": scope}
