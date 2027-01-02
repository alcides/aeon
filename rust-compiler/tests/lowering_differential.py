"""Actual lowering and core liquefaction, including independent connected source.

This is the lowering seam before any core checking. The driver's precondition
and refinement evaluation stages are deliberately not run by either side.
"""

from itertools import product
import json

from aeon.compilation.session import CompilationSession
from aeon.verification.constructor_registry import ConstructorRegistry
from aeon.sugar import lowering as L
from aeon.core import substitutions as C
from aeon.core import predicates as P
from aeon.core.bind import bind_ids, populate_mutual_companions
from aeon.core.parser import parse_type as core_type
from aeon.sugar.parser import mk_parser
from aeon.elaboration.context import (
    ElaborationTypingContext,
    ElabVariableBinder,
    ElabUninterpretedBinder,
    ElabTypeVarBinder,
    ElabTypeDecl,
)
from aeon.typechecking.context import VariableBinder, TypeConstructorBinder, TypeBinder
from aeon.errors import AeonError
from aeon.utils.name import fresh_counter
from aeon.sugar.ast_helpers import st_top
from aeon.elaboration import elaborate_collecting_errors
from ast_differential import encode, decode
from surface_ops_differential import decode as surface_decode, kind
from lark.exceptions import UnexpectedToken, UnexpectedCharacters, VisitError
import ast_differential
import elaborate_term_differential


def err(e):
    obj = {"error": type(e).__name__}
    if isinstance(e, (ValueError, L.LiquefactionException)):
        obj["message"] = str(e)
    return obj


def ctx_wire(ctx):
    out = []
    for e in ctx.entries:
        if isinstance(e, TypeBinder):
            obj = {
                "category": "type_variable",
                "name": encode("name", e.type_name),
                "kind": encode("kind", e.type_kind),
            }
        elif isinstance(e, TypeConstructorBinder):
            obj = {
                "category": "constructor",
                "name": encode("name", e.name),
                "args": encode("names", e.args),
                "rforalls": [[encode("name", n), encode("type", t)] for n, t in e.rforalls],
                "linear": e.linear,
                "arg_kinds": [encode("kind", k) for k in e.arg_kinds],
                "is_typeclass": e.is_typeclass,
            }
        else:
            obj = {
                "category": "variable" if isinstance(e, VariableBinder) else "uninterpreted",
                "name": encode("name", e.name),
                "ty": encode("type", e.type),
            }
        out.append(obj)
    return out


def connected(
    ctx,
    term,
    wellformed=False,
    subtyping=False,
    check_bodies=False,
    check_recursive=False,
    check_linearity=False,
    check_entailment=False,
    check_smt=False,
    check_horn=False,
    check_reachability=False,
    check_preconditions=False,
    source_path=None,
    evaluate_core=False,
    execute_refinements=False,
    check_core=False,
    strict_decidable=False,
    theorem_names=None,
    metadata=None,
    export_prefix=None,
):
    try:
        term, errors = elaborate_collecting_errors(ctx, term, st_top)
    except (AeonError, AssertionError, ValueError, RecursionError) as e:
        return {"stage": "elaboration", "error": type(e).__name__}
    if errors:
        return {"stage": "elaboration", "errors": [type(e).__name__ for e in errors]}
    try:
        corectx = L.lower_to_core_context(ctx)
    except Exception as e:
        return {"stage": "context", "result": err(e)}
    if check_preconditions or execute_refinements or check_core:
        from aeon.verification.preconditions import check_refinement_calls, RefinementPreconditionError
        from ast_differential import encode_location

        try:
            check_refinement_calls(term, corectx, source_path=source_path)
        except RefinementPreconditionError as e:
            return {
                "stage": "preconditions",
                "status": "rejected",
                "function": e.function.name,
                "function_id": encode("name", e.function),
                "predicate": str(e.predicate),
                "predicate_ast": encode("liquid", e.predicate),
                "loc": encode_location(e.loc),
            }
        except Exception:
            return {"stage": "preconditions", "status": "unsupported"}
        if not execute_refinements and not check_core:
            return {"stage": "preconditions", "status": "valid"}
        import refinement_exec_differential as R
        from aeon.verification.refinement_exec import sterm_has_user_hole
        from surface_ast_differential import encode as surface_encode

        if sterm_has_user_hole(term):
            if check_core and export_prefix is not None and not theorem_names:
                from aeon.utils.location import FileLocation

                return {
                    "stage": "theorem_completion",
                    "error": "RefinementExecutionHoleError",
                    "loc": encode_location(FileLocation(source_path, (0, 0), (0, 0))),
                }
            folded, status, output = term, "skipped_open_hole", ""
        else:
            report, folded = R.fold(term, [])
            if folded is None:
                return report
            status, output = report["status"], report["output"]
        try:
            c = L.lower_to_core_context(ctx)
        except Exception as e:
            return {"stage": "context", "result": err(e)}
        try:
            core = L.lower_to_core(folded)
        except Exception as e:
            return {"stage": "term", "result": err(e)}
        try:
            bctx, bt = bind_ids(c, core)
            bt = populate_mutual_companions(bt)
        except AssertionError:
            return {"stage": "binding", "result": {"error": "AssertionError"}}
        if check_core:
            import verification_driver_differential as V
            from aeon.synthesis.identification import get_holes

            if theorem_names:
                from aeon.compilation.proofs import complete_theorems, IncompleteTheoremError
                from aeon.errors import LinearityError
                from ownership_differential import diagnostic

                try:
                    bt = complete_theorems(bt, bctx, theorem_names, metadata, export_prefix)
                except IncompleteTheoremError as e:
                    return {
                        "stage": "theorem_completion",
                        "error": type(e).__name__,
                        "message": str(e),
                        "loc": encode_location(e.position()),
                    }
                except AeonError as e:
                    d = (
                        {"ownership": diagnostic(e)}
                        if isinstance(e, LinearityError)
                        else {"error": type(e).__name__, "loc": encode_location(e.position())}
                    )
                    return {"stage": "theorem_completion", "diagnostic": d}
            if export_prefix is not None and get_holes(bt):
                from aeon.utils.location import FileLocation

                return {
                    "stage": "theorem_completion",
                    "error": "RefinementExecutionHoleError",
                    "loc": encode_location(FileLocation(source_path, (0, 0), (0, 0))),
                }
            result = V.checked(bctx, bt, source_path, strict_decidable, output)
            if theorem_names:
                result["remaining_holes"] = [n.name for n in get_holes(bt)]
            return result
        return {
            "stage": "refinement_execution",
            "status": status,
            "term": surface_encode(folded),
            "output": output,
            "deferred": [],
            "bound_context": ctx_wire(bctx),
            "bound_core": encode("term", bt),
        }
    try:
        core = L.lower_to_core(term)
    except Exception as e:
        return {"stage": "term", "result": err(e)}
    try:
        bctx, bt = bind_ids(corectx, core)
        bt = populate_mutual_companions(bt)
    except AssertionError:
        return {"stage": "binding", "result": {"error": "AssertionError"}}
    if evaluate_core:
        import runtime_differential

        return runtime_differential.evaluate(bt)
    if check_smt or check_horn or check_reachability:
        import smt_prepare_differential

        return smt_prepare_differential.connected_smt(bctx, bt, check_horn or check_reachability, check_reachability)
    if check_entailment:
        import subtyping_differential

        return subtyping_differential.connected_entailment(bctx, bt)
    if check_linearity:
        import ownership_differential

        return ownership_differential.connected(bctx, bt)
    if check_recursive:
        import subtyping_differential

        return subtyping_differential.connected_recursive(bctx, bt)
    if check_bodies:
        import subtyping_differential

        return subtyping_differential.connected_bodies(bctx, bt)
    if subtyping:
        import subtyping_differential

        return subtyping_differential.connected(bctx, bt)
    if wellformed:
        import core_typing_differential

        return core_typing_differential.connected(bctx, bt)
    return {
        "stage": "lowered",
        "context": ctx_wire(corectx),
        "core": encode("term", core),
        "bound_context": ctx_wire(bctx),
        "bound_core": encode("term", bt),
    }


def oracle(r):
    req = r["request"]
    old = fresh_counter.counter
    fresh_counter.counter = 0
    session = CompilationSession()
    try:
        with session.activate():
            try:
                match req["kind"]:
                    case "surface":
                        domain = req["domain"]
                        try:
                            av = [(surface_decode(n), core_type(t)) for n, t in req.get("available", [])]
                            t = mk_parser("type" if domain == "type" else "expression", filename="test.ae")(
                                req["source"]
                            )
                        except (UnexpectedToken, UnexpectedCharacters, VisitError, AeonError):
                            return {"error": "ParseError"}
                        if domain == "type":
                            result = encode("type", L.type_to_core(t, av))
                        elif domain == "liquid":
                            l = L.liquefy(t, av)
                            result = None if l is None else encode("liquid", l)
                        else:
                            result = encode("term", L.lower_to_core(t))
                    case "context":
                        ctx = ElaborationTypingContext()
                        ty = mk_parser("type", filename="test.ae")
                        cats = {
                            "variable": ElabVariableBinder,
                            "uninterpreted": ElabUninterpretedBinder,
                            "type_variable": ElabTypeVarBinder,
                            "constructor": ElabTypeDecl,
                        }
                        try:
                            for e in req["entries"]:
                                cat = e["category"]
                                cls = cats[cat]
                                n = surface_decode(e["name"])
                                if cat == "type_variable":
                                    v = cls(n, kind(e["kind"]))
                                elif cat == "constructor":
                                    v = cls(
                                        n,
                                        [surface_decode(a) for a in e.get("args", [])],
                                        [(surface_decode(x), ty(s)) for x, s in e.get("rforalls", [])],
                                        linear=e.get("linear", False),
                                        arg_kinds=tuple(kind(k) for k in e.get("arg_kinds", [])),
                                        is_typeclass=e.get("is_typeclass", False),
                                    )
                                else:
                                    v = cls(n, ty(e["ty"]))
                                ctx.entries.append(v)
                        except (UnexpectedToken, UnexpectedCharacters, VisitError, AeonError):
                            return {"error": "ParseError"}
                        result = ctx_wire(L.lower_to_core_context(ctx))
                    case "core":
                        registry = session.state(ConstructorRegistry)
                        registry.groups.update(req.get("groups", {}))
                        registry.fields.update(req.get("fields", {}))
                        t = decode("term", req["value"])
                        domain = req["domain"]
                        if domain == "inline":
                            result = encode("term", C.inline_lets(t))
                        elif domain == "predicate":
                            result = encode("predicate", P.predicate_from_term(t))
                        else:
                            l = C.liquefy(t)
                            result = None if l is None else encode("liquid", l)
                    case "core_type":
                        t = decode("type", req["value"])
                        result = encode(
                            "type", L.basic_type(t) if req["domain"] == "basic" else L.uninterpreted_binder_type(t)
                        )
                    case "substitute_term":
                        result = encode(
                            "term",
                            C.substitution(
                                decode("term", req["value"]),
                                decode("term", req["replacement"]),
                                decode("name", req["target"]),
                            ),
                        )
                    case "substitute_type":
                        result = encode(
                            "type",
                            C.substitute_vartype(
                                decode("type", req["value"]),
                                decode("type", req["replacement"]),
                                decode("name", req["target"]),
                            ),
                        )
                    case "substitute_type_in_term":
                        result = encode(
                            "term",
                            C.substitute_vartype_in_term(
                                decode("term", req["value"]),
                                decode("type", req["replacement"]),
                                decode("name", req["target"]),
                            ),
                        )
                    case _:
                        raise AssertionError(req)
                result = {"value": result}
            except Exception as e:
                result = err(e)
            return {"result": result, "fresh": str(fresh_counter.counter)}
    finally:
        fresh_counter.counter = old


def corpus():
    def req(kind, **kwargs):
        return {"op": "lowering", "request": {"kind": kind, **kwargs}}

    def n(text, ident=-1):
        return {"text": text, "id": str(ident)}

    # Actual source expressions and types. Every hole carries the ordered
    # context plus the local refinement binder, even inside partial apps.
    terms = [
        "1",
        "true",
        "false",
        "1.5",
        '"É😀"',
        "x",
        "?h",
        "?h 1",
        "?h 1 2",
        "f x",
        "f x y",
        "f{Int} x",
        "f{|fun x => true|} x",
        "(f x){Int} y",
        "(fun x => x) 1",
        "(fun x => x)",
        "if true then 1 else 2",
        "if p then f x else g y",
        "if p then fun x => x else 1",
        "let x:=1 in x+1",
        "let f:=g in f 1",
        "(let f:=g in f) 1",
        "(let f:=fun x=>x in f) 1",
        "let f:Int:=1 in f+1",
        "(1:Int)",
        "(true:Bool)",
        "(if p then f else g) 1",
        "Λ a:B => fun x=>x",
        "(Λ a:B => fun x=>x){Int}",
        "Λ <p:Int -> Bool> => fun x=>x",
        ".mk",
        "1.foo",
        "match x with | mk a => a",
        "f (fun x=>x)",
        "1 2",
        "?",
        "let",
    ]
    for source in terms:
        yield req("surface", domain="term", source=source)
        for av in [[], [(n("scope", 3), "Int")], [(n("z", 5), "Bool"), (n("z", 7), "Int"), (n("a", 9), "a")]]:
            yield req("surface", domain="liquid", source=source, available=av)
    types = [
        "Top",
        "Int",
        "Bool",
        "Float",
        "String",
        "Unit",
        "Set",
        "Set Int",
        "Set Bool",
        "Pair Int Bool",
        "a",
        "List a",
        "(x:Int)->{v:Int | v>x}",
        "(1 x:Int)->{v:Int | ?h v}",
        "(borrow x:Int)->Int",
        "(f:(x:Int)->Int)->{v:Int | v=0}",
        "(x:Top)->{v:Int | ?h}",
        "(x:Int)->(y:Bool)->{v:Int | ?h v}",
        "forall a:B, (x:a)->a",
        "forall <p:Int -> Bool>, (x:Int<p>)->Int<p>",
        "{v:Int | true}",
        "{v:Int | f v}",
        "{v:Int | fun x=>x}",
        "{v:Int | (fun x=>x) v}",
        "{v:{x:Int | x>0} | v<10}",
        "{v:(x:Int)->Int | true}",
        "{v:Int | ?h v}",
        "{v:Int | ?h}",
        "Box Int{|fun v=>v>0|}",
        "Box Int{|p|}",
        "Box Int{|fun x=>fun y=>x>y|}",
        "Box Int{|(if p then f else g) 1|}",
        "Box Int{|let x:=1 in x>0|}",
        "Box Int{|fun v=>let x:=v in x>0|}",
        "{v:Set | v=v}",
        "forall f:(B -> B), (x:f Int)->f Int",
        "(List Int){|fun v=>v>0|}",
        "forall a:B,",
        "{v:Int | }",
    ]
    for source, av in product(types, [[], [(n("outer", 42), "Int"), (n("flag", 43), "Bool")]]):
        yield req("surface", domain="type", source=source, available=av)
    # Lower actual declaration kinds and uninterpreted signature erasure;
    # invalid scalar uninterpreted declarations are explicit errors.
    entry_sets = [
        [],
        [{"category": "variable", "name": n("f"), "ty": "forall a:B, (x:a)->a"}],
        [{"category": "uninterpreted", "name": n("f"), "ty": "forall a:B, forall <p:a -> Bool>, (x:a<p>)->a<p>"}],
        [{"category": "uninterpreted", "name": n("bad"), "ty": "Int"}],
        [
            {"category": "type_variable", "name": n("a"), "kind": "Base"},
            {"category": "variable", "name": n("x"), "ty": "a"},
        ],
        [
            {
                "category": "constructor",
                "name": n("Box"),
                "args": [n("a")],
                "rforalls": [[n("p"), "(x:a)->Bool"]],
                "linear": True,
                "arg_kinds": ["Base"],
                "is_typeclass": False,
            }
        ],
        [
            {
                "category": "constructor",
                "name": n("F"),
                "args": [n("f")],
                "arg_kinds": [{"Arrow": ["Base", "Base"]}],
                "is_typeclass": True,
            }
        ],
    ]
    for es in entry_sets:
        yield req("context", entries=es)
    # Reuse actual typed core fixtures, with independent Python decoding.
    unique_terms = {}
    unique_types = {}
    for r in ast_differential.corpus():
        v = r["request"]
        if v["kind"] in ("type", "term"):
            objs = unique_terms if v["kind"] == "term" else unique_types
            objs.setdefault(json.dumps(v["a"], sort_keys=True), v["a"])
    for t in unique_terms.values():
        for domain in ["liquid", "inline", "predicate"]:
            yield req("core", domain=domain, value=t)
    for t in unique_types.values():
        for domain in ["basic", "uninterpreted"]:
            yield req("core_type", domain=domain, value=t)
        replacement = {
            "loc": {"Synthesized": {"reason": "default"}},
            "node": {"tag": "constructor", "name": n("Int", 0), "args": [], "refinements": []},
        }
        yield req("substitute_type", value=t, replacement=replacement, target=n("a", 9))

    # Registry-backed eliminator cases, including annotation stripping,
    # constructor guard order, selector substitution, function-valued field
    # rejection and malformed/partial recursors. No solver trust asserted.
    loc = {"Synthesized": {"reason": "fixture"}}

    def node(tag, **kw):
        return {"loc": loc, "node": {"tag": tag, **kw}}

    def var(s, ident=0):
        return node("var", name=n(s, ident))

    def call(f, a):
        return node("application", fun=f, arg=a)

    def lam(s, b):
        return node("abstraction", var_name=n(s, 3), body=b)

    def literal(i):
        return node("literal", literal={"tag": "int", "value": str(i)}, ty=replacement)

    groups = {"Box": ["Box_none", "Box_some"]}
    fields = {"Box_none": [], "Box_some": ["Int"]}
    xs = var("box", 12)
    cases = [
        call(call(call(var("Box_rec"), xs), literal(0)), lam("x", var("x", 3))),
        call(call(call(var("Box_rec"), xs), literal(1)), lam("x", call(call(var("+"), var("x", 3)), literal(2)))),
        call(call(call(var("Box_rec"), xs), literal(1)), lam("x", call(var("x", 3), literal(2)))),
        call(call(call(var("Box_rec"), xs), literal(1)), literal(3)),
        call(call(var("Box_rec"), xs), literal(0)),
        call(call(call(var("Box_rec"), lam("x", var("x", 3))), literal(0)), lam("x", var("x", 3))),
    ]
    for t in cases:
        for domain in ["liquid", "predicate"]:
            yield req("core", domain=domain, value=t, groups=groups, fields=fields)
    for t in cases:
        yield req("core", domain="liquid", value=t)
        yield req("substitute_term", value=t, replacement=literal(9), target=n("box", 12))


def connected_corpus():
    # Entire existing source second-pass corpus, restrict to actual desugar
    # requests so both implementations carry the exact same registry/context.
    for r in elaborate_term_differential.second_pass_corpus():
        if r["op"] == "desugar":
            yield {**r, "request": {**r["request"], "lower": True}}
    from pathlib import Path
    from module_differential import fixture

    root = fixture()
    package = Path(__file__).resolve().parents[2] / "aeon"
    for src in [
        "def positive(x:{x:Int | x>0}):{r:Int | r>0}:=x; def wrong:{p:Unit | positive (0-1)>0}:=unit;",
        "def positive(x:{x:Int | x>0}):{r:Int | r>0}:=x; def wrong:{p:Unit | positive 0>0}:=unit;",
        "def positive(x:{x:Int | x>0}):Int:=x; def wrong(n:Int):{p:Unit | positive n>0}:=unit;",
        "def positive(x:{x:Int | x>0}):{r:Int | r>0}:=x; def valid(n:{v:Int | v>0}):{p:Unit | positive 1>0}:=unit;",
        "def positive(x:{x:Int | x>0}):{r:Int | r>0}:=x; def valid(n:{v:Int | v>0}):{p:Unit | positive n>0}:=unit;",
        "import List; def positive(x:{x:Int | x>0}):Int:=x; def wrong:{p:Unit | List.all (fun x=>positive (0-1)>0) [1]}:=unit;",
        "import List; def main(u:Int):Int:=let a:{a:Int | List.all (fun x=>x>0) [1,2,3]}:=0 in a;",
        "def main(u:Int):Int:=let a:{a:Int | 1+2>0}:=0 in a;",
        "def main(u:Int):Int:=let a:{a:Int | a>1+2}:=4 in a;",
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
                "lower": True,
            },
        }
    # Actual top-level mutual groups, grouped declarations and metric binders.
    import ast

    tree = ast.parse((package.parent / "tests/mutual_recursion_test.py").read_text())
    for item in ast.walk(tree):
        if (
            isinstance(item, ast.Constant)
            and isinstance(item.value, str)
            and item.value.lstrip().startswith("mutual\n")
        ):
            src = item.value
            if "def main" not in src:
                src += "\ndef main(args:Int):Int:=0;"
            yield {
                "op": "desugar",
                "request": {
                    "source": src,
                    "cwd": str(root / "project"),
                    "package": str(package),
                    "main_hole": True,
                    "module": None,
                    "bind_result": True,
                    "lower": True,
                },
            }
