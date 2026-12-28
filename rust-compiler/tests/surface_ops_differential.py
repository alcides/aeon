"""Typed surface AST transformation fixtures; no parser parity is claimed here."""

import itertools
import json
from copy import deepcopy
from dataclasses import fields
from aeon.core.types import Kind, ArrowKind
from aeon.core import multiplicity
from aeon.sugar import program as P, stypes as S, equality as E, substitutions as U
from aeon.sugar.parser import mk_parser
from aeon.utils.name import Name, fresh_counter
from aeon.utils.location import FileLocation, SynthesizedLocation
from ast_differential import decode_literal
from surface_ast_differential import encode


def decode(x):
    if x is None:
        return None
    if isinstance(x, list):
        return [decode(v) for v in x]
    if not isinstance(x, dict):
        return x
    if set(x) == {"text", "id"}:
        return Name(x["text"], int(x["id"]))
    if "Synthesized" in x:
        return SynthesizedLocation(x["Synthesized"]["reason"])
    if "File" in x:
        d = x["File"]
        return FileLocation(
            d["file"], (d["start"]["line"], d["start"]["column"]), (d["end"]["line"], d["end"]["column"])
        )
    if "Arrow" in x:
        return ArrowKind(*[kind(k) for k in x["Arrow"]])
    tag = x.get("tag")
    if tag in ("int", "float", "bool", "unit", "string"):
        return decode_literal(x)
    cls = getattr(S, tag, None) or getattr(P, tag, None) if tag else P.SMatchBranch
    args = {}
    for f in fields(cls):
        v = x[f.name]
        if f.name == "kind":
            args[f.name] = kind(v)
        elif f.name == "multiplicity":
            args[f.name] = multiplicity.from_token(
                {"Zero": "0", "One": "1", "Omega": "ω", "Borrow": "borrow", "Polymorphic": "n"}[v]
            )
        elif f.name in ("steps", "decreasing_by"):
            args[f.name] = tuple(decode(v))
        elif f.name == "companions":
            args[f.name] = tuple((decode(n), decode(t)) for n, t in v)
        elif f.name == "mutual_group_id":
            args[f.name] = None if v is None else int(v)
        else:
            args[f.name] = decode(v)
    return cls(**args)


def kind(v):
    if v == "Base":
        return Kind.BASE
    if v == "Star":
        return Kind.STAR
    return ArrowKind(*map(kind, v["Arrow"]))


def oracle(r):
    r = r["request"]
    k = r["kind"]
    old = fresh_counter.counter
    fresh_counter.counter = 0
    try:
        if k == "analyze":
            v = decode(r["value"])
            # Same ordering independent of source set iteration.
            vals = [encode(t) for t in S.get_type_vars(v)]
            return {
                "vars": sorted(
                    vals, key=lambda t: json.dumps(t, sort_keys=True, ensure_ascii=False, separators=(",", ":"))
                ),
                "display": str(v),
            }
        if k in ("type_equal", "term_equal"):
            a, b = decode(r["a"]), decode(r["b"])
            rename = {decode(x): decode(y) for x, y in r["rename"]}
            return {
                "alpha": (E.type_equality if k == "type_equal" else E.term_equality)(a, b, rename),
                "source": a == b,
            }
        v = decode(r["value"])
        if k == "normalize":
            return {"value": encode(U.normalize(v))}
        if k == "refinement_param":
            return {"value": encode(U.substitute_refinement_param_in_stype(v, decode(r["old"]), decode(r["new"])))}
        if k == "align_refined":
            return {"value": encode(U.align_refined_binder(v, decode(r["name"])))}
        rep, n = decode(r["replacement"]), decode(r["name"])
        if k in ("type_in_type", "type_in_term"):
            if r["by_text"]:
                fn = (
                    U.substitute_svartype_in_stype_by_name
                    if k == "type_in_type"
                    else U.substitution_svartype_in_sterm_by_name
                )
                return {"value": encode(fn(v, rep, n.name))}
            fn = U.substitute_svartype_in_stype if k == "type_in_type" else U.substitution_svartype_in_sterm
        else:
            fn = U.substitution_sterm_in_stype if k == "value_in_type" else U.substitution_sterm_in_sterm
        return {"value": encode(fn(v, rep, n))}
    except ValueError as exc:
        return {"error": "ValueError", "message": str(exc)}
    except AssertionError:
        return {"error": "AssertionError"}
    finally:
        fresh_counter.counter = old


def corpus():
    def req(kind, **kwargs):
        return {"op": "surface_ops", "request": {"kind": kind, **kwargs}}

    def name(text, ident=-1):
        return {"text": text, "id": str(ident)}

    loc = {"Synthesized": {"reason": "default"}}

    def node(tag, **kw):
        return {"tag": tag, "loc": loc, **kw}

    def var(n):
        return node("SVar", name=n)

    def tv(n):
        return node("STypeVar", name=n)

    def ctor(n, *args, refs=()):
        return node("STypeConstructor", name=n, args=list(args), refinements=list(refs))

    def ab(n, domain, result, m="Omega", is_instance=False):
        return node(
            "SAbstractionType", var_name=n, var_type=domain, type=result, multiplicity=m, is_instance=is_instance
        )

    x, y, a, b, p, q = (name(n) for n in ("x", "y", "a", "b", "p", "q"))
    integer, boolean = ctor(name("Int", 0)), ctor(name("Bool", 0))

    def lit(value, ty):
        return node("SLiteral", value=value, type=ty)

    one = lit({"tag": "int", "value": "1"}, integer)
    pi = node("SApplication", fun=var(p), arg=var(x))
    refined = node("SRefinedType", name=x, type=integer, refinement=pi)
    nested = node("SRefinedType", name=y, type=refined, refinement=var(y))
    types = [
        tv(a),
        tv(b),
        tv(name("'a?")),
        tv(name("a", 17)),
        integer,
        boolean,
        ctor(a, tv(b)),
        ctor(name("F"), tv(a), refs=[pi]),
        refined,
        nested,
        ab(x, refined, tv(a), "One"),
        ab(y, tv(a), tv(b), "Borrow", True),
        node("STypePolymorphism", name=a, kind="Base", body=ctor(a, tv(b))),
        node("SRefinementPolymorphism", name=p, sort=ab(x, integer, boolean), body=refined),
    ]
    terms = [
        var(x),
        var(y),
        var(a),
        one,
        lit({"tag": "bool", "value": True}, integer),
        lit({"tag": "float", "value": 4607182418800017408}, integer),
        node("SHole", name=x),
        node("SImplicitRefinementHole", name=p),
        node("SInstanceHole", class_type=ctor(name("Eq"), tv(a))),
        node("SQualifiedVar", qualifier="A", name=x),
        node("SAnonConstructor", name="mk"),
        node("SMethodSelector", method=x),
        node("SBy", steps=["smt"]),
        node("SApplication", fun=var(x), arg=var(y)),
        node("SAbstraction", var_name=x, body=var(x)),
        node("SLet", var_name=x, var_value=var(x), body=var(x), multiplicity="One"),
        node("SLet", var_name=x, var_value=None, body=var(x), multiplicity="Omega"),
        node(
            "SRec",
            var_name=x,
            var_type=refined,
            var_value=var(x),
            body=var(x),
            decreasing_by=[var(x)],
            multiplicity="One",
            mutual_group_id="99",
            companions=[[y, tv(a)]],
        ),
        node("STypeAbstraction", name=a, kind="Base", body=node("SAnnotation", expr=var(x), type=tv(a))),
        node("SRefinementAbstraction", name=p, sort=refined, body=var(p)),
        node("SIf", cond=var(x), then=one, otherwise=var(y)),
        node("STypeApplication", body=var(x), type=tv(a)),
        node("SRefinementApplication", body=var(x), refinement=pi),
        node(
            "SMatch",
            scrutinee=var(x),
            branches=[{"constructor": name("C"), "binders": [x], "body": var(x), "qualifier": "A", "loc": loc}],
        ),
        node("SInduction", scrutinee=x, branches=[]),
    ]
    # Real parser-created ASTs enrich the typed seam; these inputs are
    # serialized independently of the Rust transformation (not a parse claim).
    sources = {
        "type": [
            "forall a:B, (x:a) -> {y:a | p y}",
            "forall <p:Int -> Bool>, Int<p>",
            "(borrow x:Int)->Int",
            "List (F a)",
            "{x:Int|x>0}",
            "(n x:Int)->Int",
        ],
        "expression": [
            "fun (x:Int) => x",
            "let x := 1 in x",
            "f x",
            "x : Int := 1; x",
            "match x with | .C x => x",
            "x.m",
            "1+2",
            "by simp []",
            "A.x",
            "Λ <p:Int -> Bool> => f {| p |}",
        ],
    }
    before = fresh_counter.counter
    try:
        for domain, strings in sources.items():
            for source in strings:
                fresh_counter.counter = 0
                v = mk_parser(domain, filename="sample.ae")(source)
                (types if domain == "type" else terms).append(encode(v))
    finally:
        fresh_counter.counter = before
    for v in types:
        yield req("analyze", value=v)
        yield req("normalize", value=v)
        for rep, n, by_text in itertools.product(
            (integer, tv(b), ctor(name("List"), tv(b)), refined, ab(x, integer, integer)),
            (a, name("a", 17), p),
            (False, True),
        ):
            yield req("type_in_type", value=v, replacement=rep, name=n, by_text=by_text)
        for n in (x, p, a):
            yield req("value_in_type", value=v, replacement=var(y), name=n)
            yield req("refinement_param", value=v, old=n, new=q)
            yield req("align_refined", value=v, name=n)
        for w in types:
            yield req("type_equal", a=v, b=w, rename=[])
            yield req("type_equal", a=v, b=w, rename=[[a, b], [x, y]])
    for v in terms:
        for rep, n, by_text in itertools.product(
            (integer, tv(b), ctor(name("List"), tv(b))), (a, name("a", 17)), (False, True)
        ):
            yield req("type_in_term", value=v, replacement=rep, name=n, by_text=by_text)
        for n in (x, p, a):
            yield req("value_in_term", value=v, replacement=var(y), name=n)
        for w in terms:
            yield req("term_equal", a=v, b=w, rename=[])
            yield req("term_equal", a=v, b=w, rename=[[a, b], [x, y]])
    # Preserve reference distinction between a location-bearing type variable
    # and identical text/ID at a synthesized position.
    v = deepcopy(tv(a))
    v["loc"] = {"File": {"file": "a.ae", "start": {"line": 1, "column": 1}, "end": {"line": 1, "column": 2}}}
    yield req("type_equal", a=v, b=tv(a), rename=[])
