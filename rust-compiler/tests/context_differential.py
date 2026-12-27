"""Live binder/name identity and structural snapshot parity (not pickle bytes)."""

import random
from aeon.core.types import TypeConstructor
from aeon.typechecking.context import (
    TypingContext,
    VariableBinder,
    UninterpretedBinder,
    RefinementBinder,
    _ContextSnapshot,
)
from aeon.utils.name import Name
from ast_differential import encode


def name(text, ident=-1):
    return {"text": text, "id": str(ident)}


def oracle(request):
    names, binders, scopes, out = [], [], [], []

    def n(d):
        return Name(d["text"], int(d["id"]))

    def t(s):
        return TypeConstructor(Name(s, 0), [])

    for s in request["steps"]:
        op = s["kind"]
        if op == "name":
            names.append(n(s["value"]))
        elif op == "binder":
            cls = {"variable": VariableBinder, "uninterpreted": UninterpretedBinder, "refinement": RefinementBinder}[
                s["category"]
            ]
            binders.append(cls(names[s["name"]], t(s["ty"])))
        elif op == "root":
            scopes.append(TypingContext([binders[i] for i in s["binders"]], _ensure_builtins=False))
        elif op == "extend":
            parent = scopes[s["scope"]]
            scopes.append(
                TypingContext(
                    _ContextSnapshot.extend_scope(parent.entries, binders[s["binder"]], parent._constructor_entries()),
                    _ensure_builtins=False,
                )
            )
        elif op == "replace_name":
            binders[s["binder"]].name = names[s["name"]]
        elif op == "rename":
            v = n(s["value"])
            names[s["name"]].name, names[s["name"]].id = v.name, v.id
        elif op == "edit_type":
            binders[s["binder"]].type = t(s["ty"])
        elif op == "insert":
            scopes[s["scope"]].entries.insert(s["index"], binders[s["binder"]])
        elif op == "replace_entries":
            scopes[s["scope"]].entries[:] = [binders[i] for i in s["binders"]]
        elif op == "lookup":
            ty = scopes[s["scope"]].type_of(n(s["name"]))
            out.append(None if ty is None else encode("type", ty))
        elif op == "same_name":
            out.append(binders[s["a"]].name is binders[s["b"]].name)
        elif op == "same_binder":
            out.append(scopes[s["scope"]].entries[s["index"]] is binders[s["binder"]])
        else:
            raise AssertionError(op)
    return out


def corpus():
    def op(kind, **fields):
        return {"kind": kind, **fields}

    def q(scope, text, ident=-1):
        return op("lookup", scope=scope, name=name(text, ident))

    def b(n, ty, kind="variable"):
        return op("binder", name=n, ty=ty, category=kind)

    # Exact regression from tests/indexed_bindings_test.py plus shared-name
    # replacement versus mutation and excluded refinement binder.
    steps = [
        op("name", value=name("old", 1)),
        op("name", value=name("new", 2)),
        op("name", value=name("a")),
        op("name", value=name("b")),
        b(0, "Int"),
        b(1, "Bool"),
        b(2, "Int"),
        b(3, "Int"),
        b(1, "Float", "refinement"),
        op("root", binders=[0, 1, 4]),
        op("extend", scope=0, binder=2),
        op("extend", scope=1, binder=3),
        q(1, "new", 2),
        q(2, "new", 2),
        op("same_name", a=0, b=1),
        op("name", value=name("new", 2)),
        op("replace_name", binder=0, name=4),
        q(1, "new", 2),
        q(2, "new", 2),
        op("same_name", a=0, b=1),
        op("rename", name=4, value=name("renamed", 3)),
        q(2, "new", 2),
        q(2, "renamed", 3),
        q(2, "old", 1),
        op("edit_type", binder=0, ty="Float"),
        q(1, "renamed", 3),
        q(2, "renamed", 3),
        op("replace_name", binder=0, name=1),
        op("same_name", a=0, b=1),
        q(2, "new", 2),
        op("rename", name=1, value=name("both", 4)),
        q(2, "new", 2),
        q(2, "both", 4),
        op("replace_entries", scope=0, binders=[]),
        q(0, "both", 4),
        q(1, "both", 4),
        op("same_binder", scope=2, index=0, binder=0),
        op("replace_entries", scope=1, binders=[]),
        q(1, "both", 4),
        q(2, "both", 4),
    ]
    yield {"op": "binding_context", "steps": steps}
    # Repeated lookups warm the parent/child caches before any mutation.
    for seed in range(120):
        rng = random.Random(seed)
        steps = [op("name", value=name(rng.choice(["x", "y", "z"]), rng.randrange(3))) for _ in range(8)]
        steps += [
            b(
                rng.randrange(8),
                rng.choice(["Int", "Bool", "Float"]),
                rng.choice(["variable", "uninterpreted", "refinement"]),
            )
            for _ in range(12)
        ]
        steps += [op("root", binders=list(range(6))), op("extend", scope=0, binder=6), op("extend", scope=1, binder=7)]
        for _ in range(20):
            for scope in range(3):
                steps += [q(scope, x, i) for x in ["x", "y", "z"] for i in range(4)]
            k = rng.randrange(5)
            if k == 0:
                steps.append(
                    op("rename", name=rng.randrange(8), value=name(rng.choice(["x", "y", "z"]), rng.randrange(4)))
                )
            elif k == 1:
                steps.append(op("replace_name", binder=rng.randrange(12), name=rng.randrange(8)))
            elif k == 2:
                steps.append(op("edit_type", binder=rng.randrange(12), ty=rng.choice(["Int", "Bool", "Float"])))
            elif k == 3:
                steps.append(op("insert", scope=rng.randrange(3), index=0, binder=rng.randrange(12)))
            else:
                steps.append(
                    op("replace_entries", scope=rng.randrange(3), binders=rng.sample(range(12), rng.randrange(7)))
                )
            steps += [op("same_name", a=rng.randrange(12), b=rng.randrange(12))]
        yield {"op": "binding_context", "steps": steps}


def bind_oracle(r):
    from aeon.core.bind import bind_ids
    from aeon.core.parser import parse_term, parse_type
    from aeon.core.types import Kind, ArrowKind
    from aeon.typechecking.context import TypeBinder, TypeConstructorBinder
    from aeon.elaboration.context import (
        ElaborationTypingContext,
        ElabVariableBinder,
        ElabUninterpretedBinder,
        ElabTypeVarBinder,
        ElabTypeDecl,
    )
    from aeon.sugar.bind import bind
    from aeon.sugar.parser import mk_parser
    from aeon.utils.name import fresh_counter
    from surface_ast_differential import encode as surface_encode

    core = r["domain"] == "core"

    def n(d):
        return Name(d["text"], int(d["id"]))

    def k(d):
        if isinstance(d, str):
            return Kind.BASE if d == "Base" else Kind.STAR
        return ArrowKind(*map(k, d["Arrow"]))

    def type_parser(s):
        return parse_type(s) if core else mk_parser("type", filename="test.ae")(s)

    categories = {
        "variable": VariableBinder if core else ElabVariableBinder,
        "uninterpreted": UninterpretedBinder if core else ElabUninterpretedBinder,
        "refinement": RefinementBinder,
        "type_variable": TypeBinder if core else ElabTypeVarBinder,
        "constructor": TypeConstructorBinder if core else ElabTypeDecl,
    }
    old = fresh_counter.counter
    fresh_counter.counter = 0
    try:
        entries = []
        for e in r["entries"]:
            cat = e["category"]
            cls = categories[cat]
            if cat == "type_variable":
                entry = cls(n(e["name"]), k(e["kind"]))
            elif cat == "constructor":
                entry = cls(
                    n(e["name"]),
                    [n(a) for a in e.get("args", [])],
                    [(n(x), type_parser(s)) for x, s in e.get("rforalls", [])],
                    linear=e.get("linear", False),
                    arg_kinds=tuple(k(a) for a in e.get("arg_kinds", [])),
                    is_typeclass=e.get("is_typeclass", False),
                )
            else:
                entry = cls(n(e["name"]), type_parser(e["ty"]))
            entries.append(entry)
        term = parse_term(r["source"]) if core else mk_parser("expression", filename="test.ae")(r["source"])
        try:
            ctx, term = (
                bind_ids(TypingContext(entries), term) if core else bind(ElaborationTypingContext(entries), term)
            )
        except AssertionError:
            return {"binding_error": "AssertionError", "fresh": str(fresh_counter.counter)}
        result = []
        for e in ctx.entries:
            cat = next(cat for cat, cls in categories.items() if isinstance(e, cls))
            x = e.type_name if isinstance(e, TypeBinder) else e.name
            obj = {"category": cat, "name": encode("name", x)}
            if cat == "type_variable":
                obj["kind"] = encode("kind", e.type_kind if core else e.type)
            elif cat == "constructor":
                obj.update(
                    args=encode("names", e.args),
                    rforalls=[
                        [encode("name", n), encode("type", s) if core else surface_encode(s)] for n, s in e.rforalls
                    ],
                    linear=e.linear,
                    arg_kinds=[encode("kind", k) for k in e.arg_kinds],
                    is_typeclass=e.is_typeclass,
                )
            else:
                obj["ty"] = encode("type", e.type) if core else surface_encode(e.type)
            result.append(obj)
        return {
            "entries": result,
            "ast": encode("term", term) if core else surface_encode(term),
            "fresh": str(fresh_counter.counter),
        }
    finally:
        fresh_counter.counter = old


def bind_corpus():
    def e(category, x, ident=-1, **fields):
        return {"category": category, "name": name(x, ident), **fields}

    for domain in ("core", "surface"):
        groups = [
            [],
            [e("variable", "x", ty="Int"), e("variable", "x", ty="Bool"), e("variable", "y", ty="{v:Int | v > x}")],
            [
                e("type_variable", "a", kind="Base"),
                e("variable", "x", ty="a"),
                e("uninterpreted", "f", ty="(x:a) -> a"),
            ],
            [
                e("constructor", "String"),
                e(
                    "constructor",
                    "T",
                    args=[name("a", 30)],
                    arg_kinds=["Base"],
                    rforalls=[[name("p", 31), "a"]],
                    linear=True,
                ),
            ],
            [
                e("constructor", "C", args=[name("a", 30)], arg_kinds=["Base"], is_typeclass=True),
                e("variable", "x", ty="C Int"),
            ],
            [e("uninterpreted", "f", ty="Int")],
        ]
        if domain == "core":
            groups.append([e("refinement", "p", ty="(x:Int) -> Bool"), e("variable", "x", ty="{v:Int | p v}")])
        for entries in groups:
            for term in (
                "x",
                "fun x => f x",
                "?h",
                "(x : {v:Int | v > x})" if domain == "core" else "fun (x:Int) => x",
            ):
                yield {"op": "bind_context", "domain": domain, "entries": entries, "source": term}
