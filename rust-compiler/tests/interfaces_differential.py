"""Metadata-only import interfaces and core-to-surface lifting.

Use the actual Python helpers on the same field projection of a compiled
unit. These fixtures are not claims of successful module compilation.
"""

from types import SimpleNamespace
import json
import random

from aeon.compilation.unit import ModuleExport
from aeon.core.parser import parse_type as parse_core_type
from aeon.elaboration.context import (
    ElaborationTypingContext,
    ElabTypeDecl,
    ElabVariableBinder,
    ElabUninterpretedBinder,
    ElabTypeVarBinder,
)
from aeon.sugar.desugar import (
    handle_imports_from_units,
    collect_imported_typeclasses_from_units,
    extend_elabcontext_with_imports,
)
from aeon.sugar.parser import parse_main_program, mk_parser
from aeon.typechecking.context import TypingContext, UninterpretedBinder
from aeon.utils.name import fresh_counter
from surface_ast_differential import encode
from surface_ops_differential import decode, kind
import ast_differential as core


def oracle(r):
    req = r["request"]
    old = fresh_counter.counter
    fresh_counter.counter = 0
    try:
        units = {}
        for spec in req["units"]:
            filename = spec["name"] + ".ae"
            p = parse_main_program(spec["source"], filename=filename)
            ty = mk_parser("type", filename=filename)
            exports = {
                bare: ModuleExport(bare, decode(n), ty(s), parse_core_type("Int")) for bare, n, s in spec["exports"]
            }
            entries = [UninterpretedBinder(decode(n), parse_core_type(s)) for n, s in spec["uninterpreted"]]
            units[spec["name"]] = SimpleNamespace(
                dependencies=spec["dependencies"],
                type_decls=p.type_decls,
                inductive_decls=p.inductive_decls,
                class_decls=p.class_decls,
                instance_decls=p.instance_decls,
                qualified_scope={tuple(k): decode(n) for k, n in spec["qualified"]},
                exports=exports,
                constructor_to_type={k: decode(v) for k, v in spec["constructor_to_type"]},
                typing_ctx=TypingContext(entries, _ensure_builtins=False),
            )
        p = parse_main_program(req["source"], filename="Main.ae")
        ty = mk_parser("type", filename="Main.ae")
        entries = []
        for e in req["context"]:
            n = decode(e["name"])
            if e["category"] == "constructor":
                entries.append(
                    ElabTypeDecl(
                        n,
                        [decode(a) for a in e.get("args", [])],
                        [(decode(k), ty(v)) for k, v in e.get("rforalls", [])],
                        e.get("linear", False),
                        arg_kinds=tuple(kind(k) for k in e.get("arg_kinds", [])),
                        is_typeclass=e.get("is_typeclass", False),
                    )
                )
            elif e["category"] == "type_variable":
                entries.append(ElabTypeVarBinder(n, kind(e["kind"])))
            else:
                entries.append(
                    (ElabVariableBinder if e["category"] == "variable" else ElabUninterpretedBinder)(n, ty(e["ty"]))
                )
        ctx = ElaborationTypingContext(
            entries,
            {k: decode(v) for k, v in req["constructor_to_type"]},
            {k: decode(v) for k, v in req["constructor_defs"]},
            [(decode(n), ty(s)) for n, s in req["instances"]],
        )
        seen = {}
        defs, tds, inds, q, u = handle_imports_from_units(p.imports, p.definitions, p.type_decls, units, seen)
        classes, instances = collect_imported_typeclasses_from_units(
            p.imports, {d.name.name for d in p.inductive_decls}, units
        )
        try:
            c = extend_elabcontext_with_imports(ctx, p.imports, units)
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
                    obj.update(
                        category="variable" if isinstance(e, ElabVariableBinder) else "uninterpreted", ty=encode(e.type)
                    )
                out.append(obj)
            context = {
                "entries": out,
                "constructor_to_type": encode(c.constructor_to_type),
                "constructor_defs": encode(c.constructor_defs),
                "instances": encode(c.instances),
            }
        except (AssertionError, ValueError) as e:
            context = {"error": type(e).__name__}
        return {
            "definitions": encode(defs),
            "type_decls": encode(tds),
            "inductives": encode(inds),
            "qualified": encode(q),
            "unqualified": encode(u),
            "classes": encode(classes),
            "instances": encode(instances),
            "seen": {k: encode(v) for k, v in seen.items()},
            "context": context,
            "fresh": str(fresh_counter.counter),
        }
    finally:
        fresh_counter.counter = old


def corpus():
    def n(text, i=-1):
        return {"text": text, "id": str(i)}

    def unit(name, source, dependencies=(), exports=(), qualified=(), constructors=(), uninterpreted=()):
        return {
            "name": name,
            "source": source,
            "dependencies": list(dependencies),
            "exports": list(exports),
            "qualified": list(qualified),
            "constructor_to_type": list(constructors),
            "uninterpreted": list(uninterpreted),
        }

    shared = unit(
        "Shared",
        "type T a; inductive Shared | mk (x:Int):Shared\nclass Eq (a:B) where eq:(x:a)->(y:a)->Bool;",
        exports=[("twice", n("Shared_twice", 10), "(x:Int)->Int"), ("mk", n("Shared_mk", 11), "(x:Int)->Shared")],
        qualified=[(("Shared", "mk"), n("Shared_mk", 11)), (("Shared", "rec"), n("Shared_rec", 12))],
        constructors=[("Shared_mk", n("Shared", 13))],
        uninterpreted=[(n("Shared_size", 14), "(s:Shared)->Int")],
    )
    consumer = unit(
        "Consumer",
        "type T b; instance : Eq Int where eq x y := true; def f:Int:=1;",
        ["Shared"],
        exports=[
            ("value", n("Consumer_value", 20), "(s:Shared)->Int"),
            ("shared", n("Shared_twice", 10), "(x:Int)->Int"),
        ],
        qualified=[(("Consumer", "value"), n("Consumer_value", 20)), (("Shared", "mk"), n("Shared_mk", 11))],
        uninterpreted=[
            (n("Consumer_measure", 21), "(x:Int)->{v:Int | v>x}"),
            (n("Shared_size", 14), "(s:Shared)->Int"),
        ],
    )
    other = unit(
        "Other",
        "type U; inductive Other | mk : Other\nclass Ord (a:B) extends Eq a where lt:(x:a)->(y:a)->Bool;",
        ["Shared"],
        exports=[("value", n("Other_value", 30), "(x:Int)->Int")],
        qualified=[(("Other", "mk"), n("Other_mk", 31)), (("Other", "rec"), n("Other_rec", 32))],
        constructors=[("mk", n("Other", 33))],
    )
    nested = unit(
        "Math.Basic",
        "type T; def f:Int:=1;",
        ["Shared", "Consumer"],
        exports=[("value", n("Math_Basic_value", 40), "Int")],
        qualified=[(("Basic", "value"), n("Math_Basic_value", 40))],
    )
    units = [shared, consumer, other, nested]
    ctx = [
        {"category": "constructor", "name": n("T", 99), "args": []},
        {"category": "variable", "name": n("x", 90), "ty": "Int"},
        {"category": "type_variable", "name": n("a", 91), "kind": "Base"},
    ]

    def req(source, us=units, context=ctx):
        return {
            "op": "import_interfaces",
            "request": {
                "source": source + "\ndef main:Int:=1;",
                "units": us,
                "context": context,
                "constructor_to_type": [["mk", n("Local", 88)]],
                "constructor_defs": [["local", n("local", 87)]],
                "instances": [[n("given", 86), "Eq Int"]],
            },
        }

    for source in (
        "import Consumer; import Other;",
        "import Other; import Shared; import Consumer;",
        "import Consumer; import Shared; import Other;",
        "open Consumer; open Other;",
        "import Shared (mk); import Other as O;",
        "import Shared as S; import Shared as S2; open Shared;",
        "import Math.Basic as M;",
        "import Missing; open Missing;",
        "open Shared; import Consumer; inductive Shared | mk : Shared",
        "import Consumer; type T;",
        "open Other; import Math.Basic (value); import Shared;",
    ):
        yield req(source)
    for seed in range(60):
        rng = random.Random(seed)
        choices = [
            "import Shared;",
            "open Shared;",
            "import Consumer;",
            "open Consumer;",
            "import Other as O;",
            "open Other;",
            "import Other (value);",
            "import Math.Basic as B;",
            "import Missing;",
            "import Shared as A;",
        ]
        yield req(" ".join(rng.choices(choices, k=rng.randrange(1, 8))))
    # Typed lifting fixtures drawn from the existing independent AST corpus.
    seen = set()
    for req in core.corpus():
        r = req["request"]
        domain = r["kind"]
        values = (
            (r["a"], r["b"]) if domain in ("term", "type", "liquid") else (r["predicate"],) if "predicate" in r else ()
        )
        if domain not in ("term", "type", "liquid"):
            domain = "predicate"
        for v in values:
            key = (domain, json.dumps(v, sort_keys=True))
            if key not in seen:
                seen.add(key)
                yield {"op": "ast", "request": {"kind": "lift_" + domain, "value": v}}
