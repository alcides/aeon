"""Pure definition signature, metric inference, spine and match lowering
against actual source helpers, without inventing verification."""

from aeon.sugar.desugar import (
    determine_main_function,
    type_of_definition,
    definition_with_inferred_decreasing,
    update_program_and_context,
    lower_match_to_inductive_rec,
    _dedupe_type_decls,
)
from aeon.elaboration.context import ElaborationTypingContext
from aeon.sugar.parser import parse_main_program
from aeon.sugar.bind import bind_program
from aeon.errors import AeonError
from aeon.utils.name import fresh_counter
from lark.exceptions import UnexpectedToken, UnexpectedCharacters, VisitError
from surface_ast_differential import encode
from surface_ops_differential import decode
import inductive_differential


def oracle(r):
    req = r["request"]
    old = fresh_counter.counter
    fresh_counter.counter = 0
    try:
        try:
            p = parse_main_program(req["source"], filename="test.ae")
        except (UnexpectedToken, UnexpectedCharacters, VisitError, AeonError):
            return {"error": "ParseError"}
        try:
            if req["bind"]:
                p = bind_program(p, [], expand_classes=False)
            main = determine_main_function(p, req["main_hole"])
            signatures = [type_of_definition(d) for d in p.definitions]
            inferred = [definition_with_inferred_decreasing(d) for d in p.definitions]
            ctx, spine = update_program_and_context(main, p.definitions, ElaborationTypingContext())
            lowered = lower_match_to_inductive_rec(
                spine, p.inductive_decls, {n: decode(v) for n, v in req["recursors"]}
            )
            entries = [{"category": "uninterpreted", "name": encode(e.name), "ty": encode(e.type)} for e in ctx.entries]
            return {
                "main": encode(main),
                "signatures": encode(signatures),
                "inferred": encode(inferred),
                "spine": encode(spine),
                "lowered": encode(lowered),
                "context": entries,
                "types": encode(_dedupe_type_decls(p.type_decls)),
                "fresh": str(fresh_counter.counter),
            }
        except AssertionError:
            return {"error": "AssertionError"}
    finally:
        fresh_counter.counter = old


def corpus():
    programs = []
    for req in inductive_differential.corpus():
        for step in req["steps"]:
            source = step["source"]
            if len(source) < 14000 and "induction " not in source:
                programs.append(source)
    programs += [
        "",
        "def main:Int:=1;",
        "def f:Int:=1;",
        "type List; type List a; type List b; type C; type C a b;",
        "def f(n:Int):Int := if n=0 then 0 else f (n-1);",
        "def f(n:Int):Int decreasing_by [n+1] := f n;",
        "def f(n:{x:Int | x>=0}):Int := f (n-1);",
        "def f(n:Bool):Int := f n;",
        "def f(n:Int)(m:Int):Int := f n m;",
        "def f:Int := uninterpreted;",
        "def f(x:Int):Int := uninterpreted; def g(x:Int):Int := uninterpreted;",
        "mutual def f(n:Int):Int := g n; def g(n:Int):Int := f n; end",
        "def f [C Int] (borrow x:Int) (1 y:Int):Int := x;",
        "inductive T | nil:T | cons(x:Int)(tail:T):T\ndef f(t:T):Int:=match t with |cons x tail=>x |nil=>0;",
        "inductive T | nil:T | cons(x:Int)(tail:T):T\ndef f(t:T):Int:=match t with |nil=>0;",
        "inductive A | mk:A\ninductive B | mk:B\ndef f(t:B):B := match t with | B.mk => t;",
        "inductive A | mk:A\ndef f(t:A):Int:=match t with |unknown=>0;",
        "inductive A | mk(x:Int):A\ndef f(t:A):Int:=match t with |mk=>0;",
        "def f(t:Int):Int:=match t with |unknown=>match t with |other=>0;",
    ]

    def n(text, ident):
        return {"text": text, "id": str(ident)}

    for source in dict.fromkeys(programs):
        for bind in (False, True):
            yield {
                "op": "desugar_helpers",
                "request": {"source": source, "bind": bind, "main_hole": True, "recursors": []},
            }
        if "match " in source or "main" not in source:
            yield {
                "op": "desugar_helpers",
                "request": {
                    "source": source,
                    "bind": True,
                    "main_hole": False,
                    "recursors": [
                        ["T", n("module_T_rec", 30)],
                        ["A", n("module_A_rec", 31)],
                        ["IntList", n("module_IntList_rec", 32)],
                    ],
                },
            }
