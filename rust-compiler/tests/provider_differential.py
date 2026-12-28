"""Python symtable global projection vs native syntax-only lexical analysis.

No native expression is evaluated; provider order is compared using the real
source hoister over independently parsed programs.
"""

import symtable
from dataclasses import fields, is_dataclass
from pathlib import Path
from aeon.compilation.session import CompilationSession
from aeon.sugar import desugar as D
from aeon.sugar.parser import parse_main_program
from aeon.sugar.bind import bind_program
from aeon.sugar.typeclasses import expand_typeclasses
from aeon.sugar.inductives import infer_inductive_rforall_decls, expand_inductive_decls
from aeon.sugar.program import SApplication, SVar, SLiteral, STypeApplication, SRefinementApplication
from aeon.utils.name import fresh_counter
from aeon.errors import AeonError, TypeClassError
from lark.exceptions import UnexpectedToken, UnexpectedCharacters, VisitError
from surface_ast_differential import encode


def oracle(r):
    req = r["request"]
    if req["kind"] == "globals":
        try:
            scopes = [symtable.symtable(req["source"], "<native>", "eval")]
        except SyntaxError:
            return {"globals": None}
        names = set()
        while scopes:
            scope = scopes.pop()
            names.update(sym.get_name() for sym in scope.get_symbols() if sym.is_global())
            scopes.extend(scope.get_children())
        return {"globals": sorted(names)}
    old = fresh_counter.counter
    fresh_counter.counter = 0
    session = CompilationSession()
    try:
        with session.activate():
            try:
                p = parse_main_program(req["source"], filename="test.ae")
            except (UnexpectedToken, UnexpectedCharacters, VisitError, AeonError):
                return {"error": "ParseError"}
            if req["bind"]:
                try:
                    p = bind_program(p, [], expand_classes=False)
                except AssertionError:
                    return {"error": "AssertionError"}
            original = {d.name for d in p.definitions}
            generated = set()
            if req["expand_classes"]:
                try:
                    p = expand_typeclasses(p)
                except TypeClassError as e:
                    return {"error": "TypeClassError", "message": e.message, "loc": encode(e.loc)}
                generated = {d.name for d in p.definitions} - original
            if req["expand_inductives"]:
                try:
                    p = expand_inductive_decls(infer_inductive_rforall_decls(p))
                except (TypeError, ValueError, AssertionError, KeyError):
                    return {"error": "InductiveError"}
            names = {d.name for d in p.definitions if d.name.name in req["providers"]} | generated
            defs = p.definitions
            partitioned = [d for d in defs if D._is_native_import_def(d)] + [
                d for d in defs if not D._is_native_import_def(d)
            ]
            return {
                "partitioned": encode(partitioned),
                "direct": encode(D._hoist_typeclass_providers(defs, names)),
                "ordered": encode(D._hoist_typeclass_providers(partitioned, names)),
                "fresh": str(fresh_counter.counter),
            }
    finally:
        fresh_counter.counter = old


def expressions():
    strings = [
        "np.zeros(1)",
        "lambda x: x + np",
        "lambda x=foo: x+bar",
        "[f(x) for x in xs if test(x)]",
        "[(y:=f(x)) for x in xs]",
        "lambda a: [(y:=f(x)) for x in a if y]",
        "(x:=foo)",
        "[x for x in x]",
        "[x for x in xs for y in x if y]",
        "lambda x: (lambda: x + y)",
        "lambda x: [x for x in x]",
        "{x:y for x,y in pairs}",
        "[x for x in xs if (z:=x)]",
        "(x for x in xs)",
        "lambda a: (x for x in a if z)",
        "lambda x: (x:=1)",
        "[y:=x for x in xs for y in ys]",
        "lambda: (x,[x for x in xs])",
        "lambda: ([x for x in xs],x)",
        "lambda: [lambda: x for x in xs]",
        "[lambda: x for x in xs]",
        "[lambda: x+y for x in xs]",
        "[y for x in xs for y in (z:=x)]",
        "await x",
        "yield x",
        "(yield x)",
        "lambda: (yield x)",
        "lambda: [x for x in xs if (z:=x)]",
        "lambda: ((z:=1),[z for z in zs])",
        "lambda: [(x:=y) for y in ys]",
        "f'{x}:{y!r:>{width}}'",
        "lambda x, /, y=z, *args, **kwargs: fun(x,y,args,kwargs)",
        "lambda x,x: y",
        "{**d, x: y}",
        "array[i:j:k]",
        "f(*xs, **kwargs)",
        "x +",
        "not valid python",
        " ",
        "  x + y",
        "\tx",
        "lambda: ((x:=y), (lambda: x))",
        "[x for obj.attr in xs]",
        "[x for *xs,x in ys]",
        "[x for x in xs for x in ys]",
        "[x async for x in xs]",
        "[x for x in xs if (x:=1)]",
        "lambda: (x := [x for x in xs])",
        "{x for x in xs}",
        "(x for x in xs if (z:=x))",
        "lambda x: (y for y in x if (z:=y))",
        "lambda: [(lambda y=x: y) for x in xs]",
        "(lambda: (x:=1))() + x",
        "(lambda: (x:=y, x))()",
        "𝒙 + K",
        "λ + café",
    ]
    root = Path(__file__).resolve().parents[2]

    def walk(v):
        if isinstance(v, SApplication) and isinstance(v.arg, SLiteral) and isinstance(v.arg.value, str):
            h = v.fun
            while isinstance(h, (STypeApplication, SRefinementApplication)):
                h = h.body
            if isinstance(h, SVar) and h.name.name == "native":
                strings.append(v.arg.value)
        if is_dataclass(v):
            for f in fields(v):
                if f.name != "loc":
                    walk(getattr(v, f.name))
        elif isinstance(v, (list, tuple)):
            for x in v:
                walk(x)

    old = fresh_counter.counter
    try:
        for path in sorted(root.glob("aeon/libraries/**/*.ae")) + sorted(root.glob("examples/syntax/**/*.ae")):
            try:
                data = path.read_text()
                if "native" in data and len(data) < 50000:
                    walk(parse_main_program(data, filename=path.name))
            except (UnexpectedToken, UnexpectedCharacters, VisitError, AeonError):
                pass
    finally:
        fresh_counter.counter = old
    return list(dict.fromkeys(strings))


def corpus():
    for s in expressions():
        yield {"op": "provider_hoist", "request": {"kind": "globals", "source": s}}

    def req(source, bind=False, providers=("provider",), expand_classes=False, expand_inductives=False):
        return {
            "op": "provider_hoist",
            "request": {
                "kind": "hoist",
                "source": source,
                "bind": bind,
                "providers": list(providers),
                "expand_classes": expand_classes,
                "expand_inductives": expand_inductives,
            },
        }

    programs = [
        "def consumer:Int:=provider; def provider:Int:=depend; def depend:Int:=1; def unrelated:Int:=2;",
        "def consumer:Int:=provider; def depend:Int:=1; def provider:Int:=depend;",
        "def provider:Int:=depend; def depend:Int:=provider;",
        'def consumer:Int:=provider; def provider:Int:=native "np.array(x)"; def x:Int:=1; def np:Top:=native_import "numpy as np";',
        'def provider:Int:=native "(lambda local: local + g)(x)"; def g:Int:=1; def local:Int:=2; def x:Int:=4;',
        'def provider:Int:=native "[f(x) for x in xs]"; def f:Int:=1; def x:Int:=2; def xs:Int:=4;',
        'def provider:Int:=native "(f(x) for x in xs)"; def f:Int:=1; def x:Int:=2; def xs:Int:=4;',
        'def provider:Int:=native "x +"; def x:Int:=1;',
        'def provider:Int:=native[Int] "helper(1)"; def helper:Int:=1;',
        "def provider(x:{v:Int | predicate v}):Int:=x; def predicate(x:Int):Bool:=true;",
        "def provider(x:Depend):Int:=0; def Depend:Int:=1;",
        "def provider:Int:=let local := 1 in local; def local:Int:=2;",
        "def provider:Int:=1; def provider:Int:=2; def consumer:Int:=provider;",
        'def provider:Int:=helper; def helper:Int:=native_import "math"; def other:Int:=native_import "random";',
        "def provider:Int:=1; def consumer:Int:=2; def helper:Int:=3;",
        "class C (a:B) where f:(x:a)->a; instance : C Int where f x := helper x; def consumer(x:Int):Int:=f x; def helper(x:Int):Int:=x;",
        "type List a; class H (f : B -> B) where h: (x:f Int)->Int; instance : H List where h x := helper x; def helper(x:List Int):Int:=0;",
    ]
    for src in programs:
        for bind in (False, True):
            for providers in ((), ("provider",), ("consumer", "provider")):
                yield req(src, bind, providers)
            if "class " in src:
                for ex in (False, True):
                    yield req(src, bind, (), True, ex)
