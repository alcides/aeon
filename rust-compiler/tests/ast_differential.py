"""Independent Python core AST oracle; fixture wire is test-only, not a parser.

Construct the real compiler objects, then observe their fields and operations.
No expected outputs are computed using the Rust implementation.
"""

from copy import deepcopy
import itertools
import struct
import random

from aeon.core import liquid as L, terms as T, types as Y, multiplicity as M
from aeon.core.substitutions import substitution_in_liquid
from aeon.utils.location import FileLocation, SynthesizedLocation
from aeon.utils.name import Name, fresh_counter


# Domain type, Python field, and type-specific codec. The Rust probe keeps all
# fields; notably term annotations and recursive companions can differ while
# source == still reports equality.
TYPES = {
    "var": (Y.TypeVar, (("name", "name", "name"),)),
    "top": (Y.Top, ()),
    "abstraction": (
        Y.AbstractionType,
        (
            ("var_name", "var_name", "name"),
            ("var_type", "var_type", "type"),
            ("result", "type", "type"),
            ("multiplicity", "multiplicity", "mult"),
        ),
    ),
    "refined": (
        Y.RefinedType,
        (("name", "name", "name"), ("base", "type", "type"), ("refinement", "refinement", "liquid")),
    ),
    "polymorphism": (
        Y.TypePolymorphism,
        (("name", "name", "name"), ("kind", "kind", "kind"), ("body", "body", "type")),
    ),
    "refinement_polymorphism": (
        Y.RefinementPolymorphism,
        (("name", "name", "name"), ("sort", "sort", "type"), ("body", "body", "type")),
    ),
    "constructor": (
        Y.TypeConstructor,
        (("name", "name", "name"), ("args", "args", "types"), ("refinements", "refinements", "predicates")),
    ),
    "existential": (Y.ExistentialType, (("binders", "binders", "binders"), ("body", "body", "type"))),
}
TERMS = {
    "literal": (T.Literal, (("literal", "value", "literal"), ("ty", "type", "type"))),
    "var": (T.Var, (("name", "name", "name"),)),
    "annotation": (T.Annotation, (("expr", "expr", "term"), ("ty", "type", "type"))),
    "hole": (T.Hole, (("name", "name", "name"),)),
    "implicit_refinement_hole": (T.ImplicitRefinementHole, (("name", "name", "name"),)),
    "application": (T.Application, (("fun", "fun", "term"), ("arg", "arg", "term"))),
    "abstraction": (T.Abstraction, (("var_name", "var_name", "name"), ("body", "body", "term"))),
    "let": (
        T.Let,
        (
            ("var_name", "var_name", "name"),
            ("var_value", "var_value", "term"),
            ("body", "body", "term"),
            ("multiplicity", "multiplicity", "mult"),
        ),
    ),
    "rec": (
        T.Rec,
        (
            ("var_name", "var_name", "name"),
            ("var_type", "var_type", "type"),
            ("var_value", "var_value", "term"),
            ("body", "body", "term"),
            ("decreasing_by", "decreasing_by", "term_tuple"),
            ("multiplicity", "multiplicity", "mult"),
            ("mutual_group_id", "mutual_group_id", "optional_int"),
            ("companions", "companions", "companions"),
        ),
    ),
    "if": (T.If, (("cond", "cond", "term"), ("then", "then", "term"), ("otherwise", "otherwise", "term"))),
    "type_abstraction": (
        T.TypeAbstraction,
        (("name", "name", "name"), ("kind", "kind", "kind"), ("body", "body", "term")),
    ),
    "refinement_abstraction": (
        T.RefinementAbstraction,
        (("name", "name", "name"), ("sort", "sort", "type"), ("body", "body", "term")),
    ),
    "type_application": (T.TypeApplication, (("body", "body", "term"), ("ty", "type", "type"))),
    "refinement_application": (
        T.RefinementApplication,
        (("body", "body", "term"), ("refinement", "refinement", "term")),
    ),
}
LIQUID = {
    "var": (L.LiquidVar, (("name", "name", "name"),)),
    "app": (L.LiquidApp, (("fun", "fun", "name"), ("args", "args", "liquids"))),
    "horn": (Y.LiquidHornApplication, (("name", "name", "name"), ("argtypes", "argtypes", "argtypes"))),
}
PREDICATE = (("parameters", "parameters", "names"), ("body", "body", "liquid"), ("implicit", "implicit", "identity"))
COMPANION = (
    ("name", "name", "name"),
    ("ty", "type", "type"),
    ("decreasing_by", "decreasing_by", "term_tuple"),
    ("formals", "formals", "names"),
    ("value", "value", "optional_term"),
)
LITERALS = {
    "unit": L.LiquidLiteralUnit,
    "bool": L.LiquidLiteralBool,
    "int": L.LiquidLiteralInt,
    "float": L.LiquidLiteralFloat,
    "string": L.LiquidLiteralString,
}
MULTS = {"Zero": M.M0, "One": M.M1, "Omega": M.MOmega, "Polymorphic": M.MN, "Borrow": M.MBorrow}
SCHEMAS = {"type": TYPES, "term": TERMS, "liquid": LIQUID}
LISTS = {
    "types": ("type", list),
    "liquids": ("liquid", list),
    "predicates": ("predicate", list),
    "term_tuple": ("term", tuple),
    "names": ("name", tuple),
    "companions": ("companion", tuple),
}


def decode_fields(fields, d):
    return {py: decode(codec, d[rust]) for rust, py, codec in fields}


def encode_fields(fields, obj):
    return {rust: encode(codec, getattr(obj, py)) for rust, py, codec in fields}


def decode_location(d):
    if d is None:
        return None
    if "File" in d:
        v = d["File"]

        def point(p):
            return p["line"], p["column"]

        return FileLocation(v["file"], point(v["start"]), point(v["end"]))
    return SynthesizedLocation(d["Synthesized"]["reason"])


def encode_location(loc):
    if loc is None:
        return None
    if isinstance(loc, FileLocation):

        def point(p):
            return {"line": p[0], "column": p[1]}

        return {"File": {"file": loc.file, "start": point(loc.start), "end": point(loc.end)}}
    return {"Synthesized": {"reason": loc.reason}}


def decode_literal(d):
    tag = d["tag"]
    if tag == "unit":
        return None
    if tag == "array":
        return [decode_literal(v) for v in d["value"]]
    if tag == "int":
        return int(d["value"])
    if tag == "float":
        return struct.unpack("!d", d["value"].to_bytes(8, "big"))[0]
    return d["value"]


def encode_literal(value):
    if value is None:
        return {"tag": "unit"}
    if type(value) is bool:
        return {"tag": "bool", "value": value}
    if type(value) is int:
        return {"tag": "int", "value": str(value)}
    if type(value) is float:
        return {"tag": "float", "value": int.from_bytes(struct.pack("!d", value), "big")}
    if type(value) is str:
        return {"tag": "string", "value": value}
    if type(value) is list:
        return {"tag": "array", "value": [encode_literal(v) for v in value]}
    raise TypeError(type(value))


def decode(codec, d):
    if codec in SCHEMAS:
        node, loc = d["node"], decode_location(d["loc"])
        tag = node["tag"]
        if codec == "liquid" and tag == "hole":
            result = L.LiquidHole()
            if loc is not None:
                result.loc = loc
            return result
        if codec == "liquid" and tag == "literal":
            literal = node["literal"]
            cls = LITERALS[literal["tag"]]
            return cls(loc=loc) if literal["tag"] == "unit" else cls(decode_literal(literal), loc=loc)
        cls, fields = SCHEMAS[codec][tag]
        return cls(**decode_fields(fields, node), loc=loc)
    if codec in LISTS:
        inner, container = LISTS[codec]
        return container(decode(inner, x) for x in d)
    if codec == "name":
        return Name(d["text"], int(d["id"]))
    if codec == "kind":
        if d == "Base":
            return Y.Kind.BASE
        if d == "Star":
            return Y.Kind.STAR
        return Y.ArrowKind(*(decode("kind", k) for k in d["Arrow"]))
    if codec == "mult":
        return MULTS[d]
    if codec == "literal":
        return decode_literal(d)
    if codec == "predicate":
        return L.LiquidPredicate(**decode_fields(PREDICATE, d))
    if codec == "companion":
        return T.MutualCompanion(**decode_fields(COMPANION, d))
    if codec in ("binders", "argtypes"):
        pairs = [(decode("name" if codec == "binders" else "liquid", a), decode("type", b)) for a, b in d]
        return tuple(pairs) if codec == "binders" else pairs
    if codec == "optional_int":
        return None if d is None else int(d)
    if codec == "optional_term":
        return None if d is None else decode("term", d)
    if codec == "identity":
        return d
    raise ValueError(codec)


def encode(codec, x):
    if codec == "liquid" and x is None:
        return {"node": {"tag": "unliquefiable"}, "loc": None}
    if codec in SCHEMAS:
        loc = encode_location(getattr(x, "loc", None))
        if codec == "liquid" and type(x) is L.LiquidHole:
            return {"node": {"tag": "hole"}, "loc": loc}
        if codec == "liquid" and type(x) in LITERALS.values():
            literal = encode_literal(None if type(x) is L.LiquidLiteralUnit else x.value)
            return {"node": {"tag": "literal", "literal": literal}, "loc": loc}
        for tag, (cls, fields) in SCHEMAS[codec].items():
            if type(x) is cls:
                return {"node": {"tag": tag, **encode_fields(fields, x)}, "loc": loc}
        raise TypeError(type(x))
    if codec in LISTS:
        return [encode(LISTS[codec][0], v) for v in x]
    if codec == "name":
        return {"text": x.name, "id": str(x.id)}
    if codec == "kind":
        if isinstance(x, Y.ArrowKind):
            return {"Arrow": [encode("kind", x.domain), encode("kind", x.codomain)]}
        return "Base" if x == Y.Kind.BASE else "Star"
    if codec == "mult":
        return next(key for key, value in MULTS.items() if value is x)
    if codec == "literal":
        return encode_literal(x)
    if codec == "predicate":
        return encode_fields(PREDICATE, x)
    if codec == "companion":
        return encode_fields(COMPANION, x)
    if codec in ("binders", "argtypes"):
        return [[encode("name" if codec == "binders" else "liquid", a), encode("type", b)] for a, b in x]
    if codec == "optional_int":
        return None if x is None else str(x)
    if codec == "optional_term":
        return None if x is None else encode("term", x)
    if codec == "identity":
        return x
    raise ValueError(codec)


def attempt(f):
    try:
        return f()
    except AssertionError:
        return {"error": "AssertionError"}


def oracle(r):
    r = r["request"]
    codec = r["kind"]
    if codec in ("lift_term", "lift_type", "lift_liquid", "lift_predicate"):
        from aeon.sugar.lifting import lift, lift_type, lift_liquid
        from aeon.core.predicates import predicate_to_term
        from surface_ast_differential import encode as surface_encode

        domain = codec.removeprefix("lift_")
        try:
            val = decode(domain, r["value"])
            result = (
                lift(predicate_to_term(val))
                if domain == "predicate"
                else {"term": lift, "type": lift_type, "liquid": lift_liquid}[domain](val)
            )
            return {"value": surface_encode(result)}
        except (ValueError, AssertionError) as e:
            return {"error": type(e).__name__}
    if codec in ("bind_core_term", "bind_core_type", "bind_core_liquid", "populate_mutual"):
        from aeon.core.bind import bind_term, bind_type, bind_lq, populate_mutual_companions

        before = fresh_counter.counter
        fresh_counter.counter = 0
        try:
            if codec == "populate_mutual":
                return {"ast": encode("term", populate_mutual_companions(decode("term", r["value"])))}
            domain = codec.removeprefix("bind_core_")
            val = decode(domain, r["value"])
            incoming = [(text, decode("name", name)) for text, name in r["incoming"]]
            result = {"term": bind_term, "type": bind_type, "liquid": bind_lq}[domain](val, incoming)
            if r.get("populate", False):
                result = populate_mutual_companions(result)
            return {"ast": encode(domain, result), "fresh": str(fresh_counter.counter)}
        except AssertionError:
            return {"binding_error": "AssertionError", "fresh": str(fresh_counter.counter)}
        finally:
            fresh_counter.counter = before
    if codec in ("substitute_liquid", "apply_predicate", "substitute_predicate"):
        before = fresh_counter.counter
        fresh_counter.counter = 0
        try:
            if codec == "substitute_liquid":
                return encode(
                    "liquid",
                    substitution_in_liquid(
                        decode("liquid", r["value"]), decode("liquid", r["replacement"]), decode("name", r["name"])
                    ),
                )
            predicate = decode("predicate", r["predicate"])
            if codec == "apply_predicate":
                return encode("liquid", predicate.apply(decode("liquids", r["args"])))
            return encode(
                "predicate", predicate.substitute(decode("liquid", r["replacement"]), decode("name", r["name"]))
            )
        except (ValueError, AssertionError) as e:
            return {"error": type(e).__name__}
        finally:
            fresh_counter.counter = before
    try:
        a, b = decode(codec, r["a"]), decode(codec, r["b"])
        extra = decode("binders", r["extra"]) if codec == "type" else None
    except AssertionError:
        return {"error": "AssertionError"}
    result = {"a": encode(codec, a), "b": encode(codec, b), "eq": a == b, "display": str(a) if r["render"] else None}
    if codec == "liquid":
        result.update(free=encode("names", L.liquid_free_vars(a)), safe=L.is_safe_for_application(a))
    elif codec == "type":
        before = fresh_counter.counter
        try:
            fresh_counter.counter = 0

            def parts():
                n, t, l = Y.extract_parts(a)
                return [encode("name", n), encode("type", t), encode("liquid", l)]

            p = attempt(parts)
            fresh_counter.counter = 0
            pred = encode("type", Y.as_predicate_type(a))
        finally:
            fresh_counter.counter = before
        result.update(
            base=encode("type", Y.base(a)),
            free=encode("names", Y.type_free_term_vars(a)),
            vars=attempt(
                lambda: encode("names", sorted((v.name for v in Y.get_type_vars(a)), key=lambda n: (n.name, n.id)))
            ),
            bare=attempt(lambda: Y.is_bare(a)),
            parts=p,
            predicate=pred,
            unrefined=encode("type", Y.refined_to_unrefined_type(a)),
            with_binders=encode("type", Y.with_binders(extra, a)),
        )
    return result


def corpus():
    default = {"Synthesized": {"reason": "default"}}
    file = {"File": {"file": "é/example.ae", "start": {"line": 1, "column": 3}, "end": {"line": 5, "column": 9}}}

    def n(text, id=1):
        return {"text": text, "id": str(id)}

    def node(tag, loc=default, **fields):
        return {"loc": loc, "node": {"tag": tag, **fields}}

    def lit(value):
        return node("literal", literal=encode_literal(value))

    def ctor(name, args=(), refinements=()):
        return node("constructor", name=n(name, 0), args=list(args), refinements=list(refinements))

    a, b, c = n("x", 1), n("x", 2), n("β", 2**100)
    vx, vy = node("var", name=a), node("var", name=b, loc=file)
    hole = node("hole", loc=None)
    float_bits = [0, 0x8000000000000000, 0x7FF0000000000000, 0xFFF0000000000000, 0x7FF8000000000001, 0x7FF8000000000002]
    values = [
        None,
        True,
        False,
        0,
        1,
        -1,
        2**100,
        -(2**100),
        "MiXeD É😀",
        "",
        1.0,
        -0.5,
        1e-4,
        1e-5,
        1e15,
        1e16,
        1.2345678901234567,
    ] + [decode_literal({"tag": "float", "value": i}) for i in float_bits]
    liquids = [lit(v) for v in values] + [vx, vy, hole, node("hole", loc=file)]
    plus = node("app", fun=n("+", 0), args=[vx, lit(1)], loc=file)
    # Prefix-comparator regression: f(x) equals f(x,y) and f(x,z), though
    # the longer applications do not compare equal to each other.
    liquids += [
        plus,
        node("app", fun=n("f", 3), args=[vx]),
        node("app", fun=n("f", 3), args=[vx, vy]),
        node("app", fun=n("f", 3), args=[vx, lit(7)]),
        node("app", fun=n("++", 0), args=[]),
        node("app", fun=n("ƒ", 4), args=[vx, vy]),
    ]
    int_t, bool_t, string_t, float_t, unit_t = (ctor(x) for x in ("Int", "Bool", "String", "Float", "Unit"))
    horn = node("horn", name=n("h", 7), argtypes=[[lit(1), int_t], [vx, int_t]], loc=file)
    liquids += [
        horn,
        node("horn", name=n("h", 7), argtypes=[[lit(False), bool_t]]),
        node("horn", name=n("h", 8), argtypes=[]),
    ]

    def contains_hole(d):
        if isinstance(d, dict):
            return d.get("tag") == "hole" and "name" not in d or any(contains_hole(v) for v in d.values())
        return isinstance(d, list) and any(contains_hole(v) for v in d)

    def request(kind, x, y, extra=()):
        req = {"kind": kind, "a": x, "b": y, "render": not contains_hole(x)}
        if kind == "type":
            req["extra"] = list(extra)
        return {"op": "ast", "request": req}

    for x, y in itertools.product(liquids, repeat=2):
        yield request("liquid", x, y)
    # Type fixtures include constructor predicate binders, polymorphism,
    # both kinds of refinements, nested binders and source-span equality.
    tv = node("var", name=n("a", 9), loc=file)
    tv2 = node("var", name=n("b", 9))
    pred = {"parameters": [a], "body": plus, "implicit": False}
    implicit = {"parameters": [], "body": vx, "implicit": True}
    ref = node("refined", name=a, base=int_t, refinement=plus, loc=file)
    refh = node("refined", name=b, base=tv, refinement=horn)
    refhole = node("refined", name=c, base=int_t, refinement=hole)
    types = [
        int_t,
        bool_t,
        string_t,
        float_t,
        unit_t,
        tv,
        tv2,
        node("top"),
        ref,
        refh,
        refhole,
        ctor("List", [tv], [pred]),
        ctor("List", [tv], [implicit]),
        ctor("F", [ref]),
    ]
    types += [node("abstraction", var_name=a, var_type=ref, result=refh, multiplicity=m, loc=file) for m in MULTS]
    poly = node("polymorphism", name=n("a", 9), kind={"Arrow": ["Base", "Star"]}, body=types[-1], loc=file)
    rpoly = node("refinement_polymorphism", name=c, sort=types[-1], body=ref, loc=file)
    existential = node("existential", binders=[[a, ref], [b, refh]], body=types[-1], loc=file)
    types += [poly, rpoly, existential]
    for x, y in itertools.product(types, repeat=2):
        yield request("type", x, y, [(c, refh)])
    for x in types:
        y = deepcopy(x)
        y["loc"] = default if x["loc"] == file else file
        yield request("type", x, y)

    # Primitive terms; including deliberately noncanonical bool/int with the
    # same type to exercise Python's equality, signed zeros and NaN bits.
    def literal_term(value, ty):
        return node("literal", literal=encode_literal(value), ty=ty)

    terms = [
        literal_term(
            v,
            unit_t
            if v is None
            else bool_t
            if type(v) is bool
            else int_t
            if type(v) is int
            else float_t
            if type(v) is float
            else string_t,
        )
        for v in values
    ]
    terms += [literal_term(True, int_t), vx, vy, node("hole", name=c), node("implicit_refinement_hole", name=c)]
    one = literal_term(1, int_t)
    ann = node("annotation", expr=vx, ty=ref, loc=file)
    ab = node("abstraction", var_name=a, body=ann)
    companion = {"name": c, "ty": types[-4], "decreasing_by": [one], "formals": [b], "value": ab}
    rec = node(
        "rec",
        var_name=b,
        var_type=types[-4],
        var_value=ab,
        body=vx,
        decreasing_by=[one],
        multiplicity="One",
        mutual_group_id=str(2**90),
        companions=[companion],
        loc=file,
    )
    terms += [
        ann,
        node("annotation", expr=vx, ty=bool_t),
        node("application", fun=ab, arg=one),
        ab,
        rec,
        node("rec", **{**{k: v for k, v in rec["node"].items() if k != "tag"}, "companions": []}),
        node("if", cond=literal_term(True, bool_t), then=one, otherwise=vx),
        node("type_abstraction", name=c, kind="Base", body=ab),
        node("refinement_abstraction", name=c, sort=ref, body=ab),
        node("type_application", body=ab, ty=poly),
        node("refinement_application", body=ab, refinement=vx),
    ]
    terms += [node("let", var_name=a, var_value=one, body=vx, multiplicity=m, loc=file) for m in MULTS]
    for x, y in itertools.product(terms, repeat=2):
        yield request("term", x, y)
    for x in terms:
        y = deepcopy(x)
        y["loc"] = default if x["loc"] == file else file
        yield request("term", x, y)
    # Actual source constructor rejection, not inferred intended constraints.
    bad_var = node("var", name=n("Int", 0))
    bad_ex = node("existential", binders=[], body=existential)
    bad_horn = node("horn", name=n("h"), argtypes=[[lit(1), bool_t]])
    yield request("type", bad_var, tv)
    yield request("type", bad_ex, tv)
    yield request("liquid", bad_horn, vx)
    # Broader deterministic nested input controls rather than only shallow
    # Cartesian comparisons; trees carry real binder IDs and source spans.
    rng = random.Random(747)
    for _ in range(100):
        x = rng.choice(liquids)
        y = rng.choice(liquids)
        for _ in range(4):
            x = node(
                "app", fun=n(rng.choice(["+", "f", "β"]), rng.randrange(4)), args=[x, rng.choice(liquids)], loc=file
            )
        yield request("liquid", x, y)

    # Substitution and predicate operations use the actual Python functions,
    # including Horn name preservation, arity rejection and capture avoidance.
    for value, replacement, target in itertools.product(
        liquids, [vx, vy, lit(4), plus, hole], [a, b, n("f", 3), n("h", 7), n("+", 0)]
    ):
        yield {
            "op": "ast",
            "request": {"kind": "substitute_liquid", "value": value, "replacement": replacement, "name": target},
        }
    predicates = [
        pred,
        implicit,
        {"parameters": [a, b], "body": plus, "implicit": False},
        {"parameters": [], "body": plus, "implicit": False},
        {"parameters": [n("+", 0)], "body": plus, "implicit": False},
        {"parameters": [a], "body": horn, "implicit": True},
    ]
    for p in predicates:
        for args in ([], [vx], [vy], [lit(1)], [vy, vx], [lit(2), lit(3)], [hole]):
            yield {"op": "ast", "request": {"kind": "apply_predicate", "predicate": p, "args": args}}
        for target, replacement in itertools.product([a, b, n("+", 0), n("h", 7)], [vx, vy, lit(3), plus, hole]):
            yield {
                "op": "ast",
                "request": {"kind": "substitute_predicate", "predicate": p, "replacement": replacement, "name": target},
            }
    # Inputs previously exercised by the Python core grammar; these cases
    # compare the native AST representation/operations, not parsing yet.
    from aeon.core.parser import parse_term, parse_type
    from core_parser_corpus import TERMS, TYPES

    for source in TERMS:
        parsed = encode("term", parse_term(source))
        yield request("term", parsed, parsed)
    for source in TYPES:
        parsed = encode("type", parse_type(source))
        yield request("type", parsed, parsed, [(c, refh)])
    for _ in range(256):
        value = decode_literal({"tag": "float", "value": rng.getrandbits(64)})
        x = lit(value)
        yield request("liquid", x, x)
        x = literal_term(value, float_t)
        yield request("term", x, x)


def array_corpus():
    """Runtime array values are not logical literals. The source's list
    equality differs from the top-level float-bit comparator."""
    ty = Y.TypeConstructor(Name("Array", 81), [Y.t_int])
    values = [
        [],
        [0],
        [False],
        [True],
        [1],
        [1.0],
        [0.0],
        [-0.0],
        [2**128],
        [float(2**128)],
        [2**128 + 1],
        [float("inf")],
        [float("nan")],
        [1, "É'😀"],
        [["a\n", None], [True, -3]],
        [[1]],
        [[True]],
        [[1.0]],
        None,
        1,
        "scalar",
    ]
    for a, b in itertools.product(values, repeat=2):
        yield {
            "op": "ast",
            "request": {
                "kind": "term",
                "a": encode("term", T.Literal(a, ty)),
                "b": encode("term", T.Literal(b, ty)),
                "render": True,
            },
        }
