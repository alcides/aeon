"""Type preparation across source definitions and explicit elaboration contexts.

Actual reference helpers supply all outputs, including partial phase results.
"""

from aeon.compilation.session import CompilationSession
from aeon.elaboration.context import (
    ElaborationTypingContext,
    ElabTypeDecl,
    ElabVariableBinder,
    ElabUninterpretedBinder,
    ElabTypeVarBinder,
)
from aeon.errors import AeonError, TypeClassError
from aeon.sugar import desugar as D
from aeon.sugar.parser import parse_main_program, mk_parser
from aeon.sugar.bind import bind_program
from aeon.sugar.typeclasses import expand_typeclasses
from aeon.sugar.inductives import infer_inductive_rforall_decls, expand_inductive_decls
from aeon.utils.name import fresh_counter
from lark.exceptions import UnexpectedToken, UnexpectedCharacters, VisitError
from surface_ast_differential import encode
from surface_ops_differential import decode, kind
import surface_ops_differential
import typeclass_differential
import desugar_helpers_differential


def context(req):
    ty = mk_parser("type", filename="test.ae")
    entries = []
    for e in req["context"]:
        n = decode(e["name"])
        if e["category"] == "constructor":
            entries.append(
                ElabTypeDecl(
                    n,
                    decode(e.get("args", [])),
                    [(decode(k), ty(v)) for k, v in e.get("rforalls", [])],
                    e.get("linear", False),
                    tuple(kind(k) for k in e.get("arg_kinds", [])),
                    e.get("is_typeclass", False),
                )
            )
        elif e["category"] == "type_variable":
            entries.append(ElabTypeVarBinder(n, kind(e["kind"])))
        else:
            entries.append(
                (ElabVariableBinder if e["category"] == "variable" else ElabUninterpretedBinder)(n, ty(e["ty"]))
            )
    constructors = {k: decode(v) for k, v in req["constructors"]}
    return ElaborationTypingContext(
        entries, constructors.copy(), constructors.copy(), [(decode(n), ty(s)) for n, s in req["instances"]]
    )


def encode_context(c):
    out = []
    for e in c.entries:
        obj = {"name": encode(e.name)}
        if isinstance(e, ElabTypeDecl):
            obj.update(
                category="constructor",
                args=encode(e.args),
                rforalls=encode(e.rforalls),
                linear=e.linear,
                arg_kinds=encode(e.arg_kinds),
                is_typeclass=e.is_typeclass,
            )
        elif isinstance(e, ElabTypeVarBinder):
            obj.update(category="type_variable", kind=encode(e.type))
        else:
            obj.update(category="variable" if isinstance(e, ElabVariableBinder) else "uninterpreted", ty=encode(e.type))
        out.append(obj)
    return {
        "entries": out,
        "constructor_to_type": encode(c.constructor_to_type),
        "constructor_defs": encode(c.constructor_defs),
        "instances": encode(c.instances),
    }


def oracle(r):
    req = r["request"]
    old = fresh_counter.counter
    fresh_counter.counter = 0
    session = CompilationSession()
    outputs = []
    try:
        with session.activate():
            if req["kind"] == "definitions":
                defs, types = [], []
                for file, source in req["sources"]:
                    p = parse_main_program(source, filename=file)
                    if req["bind"]:
                        p = bind_program(p, [], expand_classes=False)
                    if req["classes"]:
                        p = expand_typeclasses(p)
                    if req["expand_inductives"]:
                        p = expand_inductive_decls(infer_inductive_rforall_decls(p))
                    defs.extend(p.definitions)
                    types.extend(p.type_decls)
                for phase in req["phases"]:
                    if phase == "bare":
                        defs = D.expand_bare_parametric_type_ctors(defs, types)
                    elif phase == "forall":
                        defs = D.introduce_forall_in_types(defs, types, set(req["known"]))
                    elif phase == "rforall":
                        defs = D.introduce_rforall_in_types(defs, set(decode(req["imports"])))
                    elif phase == "canonical":
                        defs = D._canonicalize_definition_types(defs, decode(req["canonical"]))
                    outputs.append({"definitions": encode(defs), "fresh": str(fresh_counter.counter)})
            else:
                term = (
                    mk_parser("expression", filename="test.ae")(req["source"])
                    if req["source"] is not None
                    else decode(req["term"])
                )
                ctx = context(req)
                types = decode(req["types"])
                for phase in req["phases"]:
                    if phase == "canonical":
                        term, ctx = D.canonicalize_imported_type_constructors(term, ctx, types)
                    elif phase == "concrete":
                        term, ctx = D.replace_concrete_types(term, ctx, types)
                    outputs.append(
                        {"term": encode(term), "ctx": encode_context(ctx), "fresh": str(fresh_counter.counter)}
                    )
            return {"outputs": outputs}
    except TypeClassError as e:
        return {"error": "TypeClassError", "message": e.message, "loc": encode(e.loc)}
    except (UnexpectedToken, UnexpectedCharacters, VisitError, AeonError):
        return {"error": "ParseError"}
    except TypeError as e:
        return {"error": "TypeError", "message": str(e), "fresh": str(fresh_counter.counter), "outputs": outputs}
    except (AssertionError, ValueError) as e:
        if req["kind"] == "context":
            return {
                "substitution_error": "AssertionError" if isinstance(e, AssertionError) else {"ValueError": str(e)},
                "fresh": str(fresh_counter.counter),
                "outputs": outputs,
            }
        return {"error": "AssertionError"}
    finally:
        fresh_counter.counter = old


def corpus():
    def n(text, ident=-1):
        return {"text": text, "id": str(ident)}

    names = [n("List", 21), n("List", 22), n("Int", 0), n("a", 27), n("C", 29), n("f", 30), n("Tree", 31)]

    def defs(
        sources,
        bind=False,
        classes=False,
        phases=("bare", "forall", "rforall", "canonical"),
        known=(),
        imports=(),
        expand_inductives=False,
    ):
        return {
            "op": "desugar_types",
            "request": {
                "kind": "definitions",
                "sources": sources,
                "bind": bind,
                "classes": classes,
                "expand_inductives": expand_inductives,
                "phases": list(phases),
                "known": list(known),
                "imports": list(imports),
                "canonical": names,
            },
        }

    programs = [
        r["request"]["source"] for r in desugar_helpers_differential.corpus() if len(r["request"]["source"]) < 10000
    ]
    programs.extend(
        [
            "type List a; def f(x:List)(y:List):List := x; def g(x:List):List:=x;",
            "type List a; type H (f:(B -> B)); def f(x:(H List)):List := ?h;",
            "type List a; def f(x:List):List := g[List] x;",
            "type List a; def f:Int := let x:List = ?h in 1;",
            "type List a; def f(x:(List List)):List := x;",
            "def f(x:a)(y:b):a := x;",
            "def f(x:f a)(y:g a b):b:=?h;",
            "def f(x:List):List := x;",
            "def f(x:{v:Int | p v}):Int:=x;",
            "def f(x:{v:Int | p v})(y:{v:Bool | p v}):Int:=x;",
            "def f(x:Int<p>):Int<p> := x;",
            "def f(x:Int<p>): forall a:B, a := ?h;",
            "def f(x:Int<p>):Int := x; def p(x:Int):Bool:=true;",
            "def f(x:{v:Int | p v}):Int:=x; def p(x:Int):Bool:=true;",
            "type List a; type List a b; def f(x:List):List:=x;",
            "type List a; private def f(x:List):List:=x;",
            "type List a; mutual def f(x:List):List:=g x; def g(x:List):List:=f x; end",
            "type List a; theorem t(x:List):Bool := true;",
            "def f [C a] (borrow x:a):a := x;",
            "def f(x:forall a:B, a):a := ?h;",
        ]
    )
    for s in dict.fromkeys(programs):
        for bind in (False, True):
            yield defs([["A.ae", s]], bind)
        yield defs([["A.ae", s]], False, False, ("canonical", "forall"), known=("List", "a"))
    for s in dict.fromkeys(r["source"] for r in typeclass_differential.corpus() if len(r["source"]) < 10000):
        yield defs([["A.ae", s]], False, True)
    # Actual higher-kinded dictionary TypeDecls are produced by class and
    # inductive expansion; bare type declarations cannot encode ArrowKind.
    for src in [
        "type List a; class H (f : B -> B) where h: (x:f Int)->Int; def f(x:H List):List:=?h;",
        "type List a; type Pair a b; class H (f : B -> B) where h: (x:f Int)->Int; def f(x:H List)(y:H (Pair Int)):List:=?h;",
        "inductive Box a | box(x:a):(Box a)\nclass H (f : B -> B) where h: (x:f Int)->Int; def f(x:H Box):Box:=?h;",
        "type List a; theorem t(x:List): true := by smt;",
    ]:
        for bind in (False, True):
            yield defs([["A.ae", src]], bind, True, expand_inductives=True)
    for bind in (False, True):
        for filename in ("A.ae", "B.ae"):
            for imports in ([], [n("p")], [n("p", 20)]):
                yield defs(
                    [["A.ae", "def f(x:{v:Int | p v}):Int:=x;"], [filename, "def p(x:Int):Bool:=true;"]],
                    bind,
                    False,
                    ("rforall",),
                    imports=imports,
                )
    entries = [
        {"category": "variable", "name": n("x", 3), "ty": "List"},
        {"category": "uninterpreted", "name": n("p", 4), "ty": "(borrow x:List a)->Bool"},
        {"category": "type_variable", "name": n("a", 5), "kind": "Base"},
        {"category": "constructor", "name": n("List", 7), "args": [n("a")], "rforalls": [], "arg_kinds": ["Base"]},
        {"category": "variable", "name": n("poly", 6), "ty": "forall a:B, List a"},
    ]

    def ctx(source=None, term=None, types=names, context=entries, phases=("canonical", "concrete")):
        return {
            "op": "desugar_types",
            "request": {
                "kind": "context",
                "source": source,
                "term": term,
                "types": types,
                "context": context,
                "constructors": [["mk", n("List", 7)], ["leaf", n("Tree", 9)]],
                "instances": [[n("given", 6), "C a"]],
                "phases": list(phases),
            },
        }

    for source in [
        "1",
        "x",
        "x : List",
        "x : (List a)",
        "fun x => x : List",
        "let x:List = ?h in x",
        "let rec f(x:List):List = f x in f",
        "if true then x else y",
        "f[List]",
        "f[List a]",
        "f (x : List)",
        "match x with | mk a => (a : Tree)",
        "x : {v:{u:List | true} | true}",
    ]:
        for phases in (("canonical",), ("concrete",), ("canonical", "concrete"), ("concrete", "canonical")):
            for types in (names, [], [n("'List?", 43), n("List", 21), n("a", 5)]):
                yield ctx(source=source, types=types, phases=phases)
    # Generated typed inputs exercise flags/companions/elaboration-only syntax
    # not necessarily representable by the surface parser. No reference output
    # is used to design the native response; both transform the same AST.
    seen = set()
    import json

    for r in surface_ops_differential.corpus():
        req = r["request"]
        if req["kind"] not in ("substitute_term", "substitute_type_in_term", "term_equal"):
            continue
        for key in ("term", "value", "a", "b"):
            term = req.get(key)
            if (
                not isinstance(term, dict)
                or not term.get("tag", "").startswith("S")
                or term["tag"]
                in (
                    "STypeVar",
                    "STypeConstructor",
                    "SAbstractionType",
                    "SRefinedType",
                    "STypePolymorphism",
                    "SRefinementPolymorphism",
                )
            ):
                continue
            signature = json.dumps(term, sort_keys=True)
            if signature in seen:
                continue
            seen.add(signature)
            yield ctx(term=term, context=[], phases=("concrete", "canonical"))
            if len(seen) >= 100:
                return
