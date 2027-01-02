"""Independent Contata tests: real source trace accumulator, solver and refinement.

Actual source group examples/properties execute through the original Aeon
driver. A recording wrapper around the original source solver exposes its
inputs, then delegates to that same solver; no expected model is fabricated.
Only semantic sets are normalized where the source iterates a Python set
(unsat-core IDs, unique property calls).
"""

import contextlib
import io
import json
from pathlib import Path
import tempfile

from aeon.core.types import Top
from aeon.facade.driver import AeonConfig, AeonDriver
from aeon.synthesis.identification import iterate_top_level
from aeon.synthesis.modules.contata import cosynthesis as source
from aeon.synthesis.uis.api import SilentSynthesisUI
from aeon.typechecking.typeinfer import check_type
from aeon.utils.name import Name

from ast_differential import decode_literal, encode_literal

REPO = Path(__file__).resolve().parents[2]


def name(n):
    return {"text": n.name, "id": str(n.id)}


def decode_name(n):
    return Name(n["text"], int(n["id"]))


def call(n, args, exact=True):
    return {"name": name(n) if exact else n.name, "args": [encode_literal(a) for a in args]}


def fact(n, args, result, exact=True):
    return {"call": call(n, args, exact), "result": encode_literal(result)}


def edge(parent, child, exact=True):
    return {"parent": call(*parent, exact), "child": call(*child, exact)}


def decode_call(c):
    return decode_name(c["name"]), tuple(decode_literal(a) for a in c["args"])


def decode_fact(f):
    n, args = decode_call(f["call"])
    return n, args, decode_literal(f["result"])


def decode_edge(e):
    return decode_call(e["parent"]), decode_call(e["child"])


def encode_ir(ir):
    match ir:
        case ("val", value):
            return {"kind": "val", "value": encode_literal(value)}
        case ("app", n, args):
            return {"kind": "app", "name": n, "args": [encode_literal(a) for a in args]}
        case ("not", inner):
            return {"kind": "not", "inner": encode_ir(inner)}
        case ("bin", op, left, right):
            return {"kind": "bin", "op": op, "left": encode_ir(left), "right": encode_ir(right)}
        case _:
            raise ValueError(ir)


def decode_ir(ir):
    match ir["kind"]:
        case "val":
            return "val", decode_literal(ir["value"])
        case "app":
            return "app", ir["name"], tuple(decode_literal(a) for a in ir["args"])
        case "not":
            return "not", decode_ir(ir["inner"])
        case "bin":
            return "bin", ir["op"], decode_ir(ir["left"]), decode_ir(ir["right"])
        case _:
            raise ValueError(ir)


def ordered(values):
    return sorted(values, key=lambda x: json.dumps(x, sort_keys=True, ensure_ascii=False, separators=(",", ":")))


def request(kind, **kwargs):
    return {"op": "contata_refinement", "request": {"kind": kind, **kwargs}}


def trace_row(n, args, result, parent=None):
    return {"call": call(n, args), "result": {"kind": "scalar", "value": encode_literal(result)}, "parent": parent}


def partial(n, args, parent=None):
    return {"call": call(n, args), "result": {"kind": "callable"}, "parent": parent}


def solve(spec, observed, symbolic, members, relational=()):
    return request(
        "solve",
        spec=[fact(*f) for f in spec],
        observed=[fact(*f) for f in observed],
        symbolic=[edge(*e) for e in symbolic],
        members=members,
        relational=[encode_ir(ir) for ir in relational],
        timeout_ms=10000,
    )


def source_case(src, members, *, core_choice=False):
    root = Path(tempfile.mkdtemp(prefix="aeon-native-contata-"))
    path = root / "Main.ae"
    path.write_text(src)
    result = request(
        "source", cwd=str(root), package=str(REPO / "aeon"), path=str(path), members=members, timeout_ms=30000
    )
    if core_choice:
        result["contata_core_choice"] = True
    return result


def joint_case(src, fills=()):
    root = Path(tempfile.mkdtemp(prefix="aeon-native-joint-acceptance-"))
    path = root / "Main.ae"
    path.write_text(src)
    return request(
        "joint_acceptance",
        cwd=str(root),
        package=str(REPO / "aeon"),
        path=str(path),
        fills=[(name, encode_literal(value)) for name, value in fills],
        timeout_ms=30000,
    )


def joint_corpus():
    from runpy import run_path

    even_odd = run_path(str(REPO / "tests" / "mutual_synthesis_test.py"))["_EVEN_ODD"]

    for odd in ("false", "true"):
        yield joint_case(even_odd.format(odd_base=odd))
    # Source accepts only the actual filled values, not the original holes or
    # a sibling stub: vary both candidate bodies, including type rejection.
    for f, g in [(0, 0), (1, 1), (0, 1), (1, 0), (-1, 0), (True, 1)]:
        yield joint_case(
            """mutual
  def f(n:{x:Int|x>=0}):{r:Int|r>=0} decreasing_by [n] := ?hf;
  def g(n:{x:Int|x>=0}):{r:Int|r>=0} decreasing_by [n] := ?hg;
end
@property(6)
def agrees(n:{x:Int|0<=x && x<6}):Bool:=f n = g n;
""",
            [("hf", f), ("hg", g)],
        )
    for example, property_ in [(True, True), (False, True), (True, False), (False, False)]:
        yield joint_case(
            f"""mutual
  @example(f 0 = 0)
  @example(f 2 = {0 if example else 1})
  def f(n:{{x:Int|x>=0}}):Int decreasing_by [n] := 0;
  @example(g 1 = 0)
  def g(n:{{x:Int|x>=0}}):Int decreasing_by [n] := 0;
end
@property(4)
def agreement(n:{{x:Int|0<=x && x<6}}):Bool:=f n = g n;
@property(3)
def unrelated(n:Bool):Bool:={str(property_).lower()};
@property(2)
def after(n:Bool):Bool:=true;
"""
        )
    # All checks are executed even without a group-reference or any open
    # targets. Cases also exercise exact Bool and dependent input generation.
    for result in ("true", "false"):
        yield joint_case(
            f"""@property(3)
def ordinary(n:Bool):Bool:={result};
@property(5)
def dep(x:{{v:Int | 0 <= v && v <= 3}})(y:{{v:Int | v = x}}):Bool:=x = y;
@property(1)
def nullary:Bool:=true;
"""
        )
    # Fixed scalar seed and repeated corpus: one of these predicates fails
    # only after a successful trial, not at an invented first failure.
    yield joint_case("""@property(12)
def bool_first(b:Bool):Bool:=b;
@property(12)
def bool_second(b:Bool):Bool:=!b;
""")
    # Real checked ADT inputs of an executable completed source context.
    yield joint_case("""inductive Choice | a : Choice | b : Choice
def known:Choice:=Choice.a;
@property(4)
def choice(x:Choice):Bool:=true;
""")
    yield joint_case("""def ordinary(n:Int):Int:=n;""")
    # Explicit malformed properties are skipped by the source runner, but
    # their later runnable sibling must still be checked.
    yield joint_case("""@property(3)
def wrong(n:Int):Int:=n;
@property(2)
def good(n:Bool):Bool:=true;
""")


def oracle_joint(r):
    from aeon.core.terms import Literal
    from aeon.core.types import t_int, t_bool, t_float, t_string
    from aeon.synthesis.identification import incomplete_functions_and_holes
    from aeon.synthesis.pbt import runner

    d = AeonDriver(
        AeonConfig(no_main=True, synthesizer="enumerative", synthesis_budget=10, synthesis_ui=SilentSynthesisUI())
    )
    assert not d.parse(aeon_code=Path(r["path"]).read_text(), filename=r["path"])
    names = {h.name: h for _, holes in incomplete_functions_and_holes(d.typing_ctx, d.core) for h in holes}
    types = {int: t_int, bool: t_bool, float: t_float, str: t_string}
    fills = {}
    for hole, raw in r["fills"]:
        value = decode_literal(raw)
        fills[names[hole]] = Literal(value, types[type(value)])
    examples, properties, skipped = [], [], []
    original_examples, original_properties = runner.run_examples, runner.run_properties

    def observe_examples(*args, **kwargs):
        results = original_examples(*args, **kwargs)
        for result in results:
            owner, remainder = result.name.split(" example #", 1)
            index = int(remainder.split(":", 1)[0])
            examples.append([owner, index, result.passed])
        return results

    def observe_properties(*args, **kwargs):
        results = original_properties(*args, **kwargs)
        for result in results:
            if result.passed and result.error is not None:
                skipped.append(result.name.name)
            else:
                properties.append([result.name.name, result.trials, result.passed])
        return results

    runner.run_examples, runner.run_properties = observe_examples, observe_properties
    try:
        with contextlib.redirect_stdout(io.StringIO()):
            accepted = source._joint_accepts(
                d.typing_ctx, d.evaluation_ctx, d.core, fills, d.metadata, d.constructor_names
            )
    finally:
        runner.run_examples, runner.run_properties = original_examples, original_properties
    return {"accepted": accepted, "examples": examples, "properties": properties, "skipped": skipped}


def member_fitness_corpus():
    base = """mutual
  @require(f 0 >= 1)
  @example(f 0 = 2)
  @minimize_int(f 0)
  def f(n:Int):Int := ?hf;
  @require(g 0 >= 1)
  @example(g 0 = 3)
  @minimize_int(g 0)
  def g(n:Int):Int := ?hg;
end
@property(3) def first(x:Bool):Bool := f 0=2;
@property(4) def second(x:Bool):Bool := g 0=3;
@property(3) def relational(x:Bool):Bool := f 0=g 0;
"""
    # Real source metadata and exact owner-selected property corpora over
    # sibling stubs. The native runtime is not allowed to copy the sibling's
    # goals or include the cross-owner property in the owner's fitness.
    for src in (
        base,
        base.replace("@require(f 0 >= 1)", "").replace("@require(g 0 >= 1)", ""),
        base.replace("@example(f 0 = 2)", "").replace("@example(g 0 = 3)", ""),
        base.replace("@require(f 0 >= 1)", "")
        .replace("@require(g 0 >= 1)", "")
        .replace("@example(f 0 = 2)", "")
        .replace("@example(g 0 = 3)", "")
        .replace("@minimize_int(f 0)", "")
        .replace("@minimize_int(g 0)", ""),
        base.replace(
            "def f(n:Int):Int := ?hf;", "def f(n:{v:Int|v>=0}):Int decreasing_by [n] := if n=0 then ?hf else g (n-1);"
        ).replace("def g(n:Int):Int := ?hg;", "def g(n:{v:Int|v>=0}):Int decreasing_by [n] := ?hg;"),
    ):
        for owner, sibling in (("f", "hg"), ("g", "hf")):
            root = Path(tempfile.mkdtemp(prefix="aeon-native-member-fitness-"))
            path = root / "Main.ae"
            path.write_text(src)
            yield request(
                "member_fitness",
                cwd=str(root),
                package=str(REPO / "aeon"),
                path=str(path),
                owner=owner,
                sibling_fills=[(sibling, encode_literal(1))],
                candidates=[encode_literal(v) for v in (0, 1, 2, 2, 3, 1)],
                timeout_ms=30000,
            )


def member_examples_corpus():
    # Genuine compiled source, actual source property corpora and helpers.
    # Keep labels, assertions and cross-owner selection distinct.
    base = """def reference (n:Int):Int := n+1;
mutual
  @example(f (1+1) = 3)
  @example(3 = f 2)
  @example(f 0 > 0)
  def f(n:Int):Int := ?hf;
  @example(g 0 = 5)
  def g(n:Int):Int := ?hg;
end
@property(3) def first(x:Bool):Bool := f 1 = reference 1 && 3 = f 1 && f 1 = 2;
@property(3) def cross(x:Bool):Bool := f 0 = g 0;
@property(3) def relation(x:Bool):Bool := f 0 = f 1;
@property(3) def disjunction(x:Bool):Bool := f 0 = 4 || f 0 = 5;
@property(3) def conditional(x:Bool):Bool := if x then f 0 = 4 else true;
"""
    cases = [
        (base, "f", [("hg", 1)], 5000),
        (base, "g", [("hf", 1)], 5000),
        (base, "f", [("hg", 1)], 0),
        (
            r"""@csv_data("0,1\n2,3")
@example(f (1+1)=3)
@example(f 0=9)
def f(n:Int):Int := ?hf;
@property(4) def p(x:Bool):Bool := f 0=1 && f 2=3 && f 2=4;
""",
            "f",
            [],
            5000,
        ),
        (
            """def f(n:Int):Int := ?hf;
def depends(n:Int):Int := f n;
@property(3) def p(x:Bool):Bool := f 2 = depends 1;
@property(3) def q(x:Bool):Bool := depends 2 = 9;
""",
            "f",
            [],
            5000,
        ),
        (
            """def f(n:Int):Int := ?hf;
@property(4) def p(x:Bool):Bool := let y := 2 in (f y = (y+1)) && (f (y+1) = y);
""",
            "f",
            [],
            5000,
        ),
        (
            """@example(f true = false) def f(n:Bool):Bool := ?hf;
@property(4) def p(x:Bool):Bool := f x = !x;
""",
            "f",
            [],
            5000,
        ),
        (
            """@example(f "abc" = "def") def f(n:String):String := ?hf;
@property(2) def p(x:Bool):Bool := f "abc" = "def" && f ""="";
""",
            "f",
            [],
            5000,
        ),
        (
            """def f: Int := ?hf;
@property(3) def p(x:Bool):Bool := f = 2;
""",
            "f",
            [],
            5000,
        ),
        (
            """def f(n:Int):Int := ?hf;
@property(3) def p(x:Bool):Bool := f (1+1) = 5 && f 3 = 9;
""",
            "f",
            [],
            5000,
        ),
        (
            """inductive Box | box (n:Int) : Box
def f(n:Box):Int := ?hf;
@property(3) def p(x:Bool):Bool := f (Box.box 3) = 2;
""",
            "f",
            [],
            5000,
        ),
        (
            """inductive Box | box (n:Int) : Box
def f(n:Int):Box := ?hf;
@property(3) def p(x:Bool):Bool := f 1 = Box.box 2;
""",
            "f",
            [],
            5000,
        ),
        (
            """def f(n:Float):Float := ?hf;
@property(2) def p(x:Bool):Bool := f 0.0 = 1.0 && f (0.0 - 0.0) = 2.0;
""",
            "f",
            [],
            5000,
        ),
        (
            """import List;
def f(n:Int): (List Int) := ?hf;
@property(2) def p(x:Bool):Bool := f 1 = [1, 2] && f 0 = List.nil{Int};
""",
            "f",
            [],
            5000,
        ),
        (
            """import List;
def f(n:(List (List Int))):Int := ?hf;
@property(2) def p(x:Bool):Bool := f [[1, 2], [3]] = 5;
""",
            "f",
            [],
            5000,
        ),
        (
            """inductive Choice | first : Choice | second : Choice
@example(f Choice.first = true)
def f(n:Choice):Bool := ?hf;
@property(4) def p(x:Choice):Bool := f x = true;
""",
            "f",
            [],
            5000,
        ),
        (
            """def f(n:Unit):Int := ?hf;
@property(2) def p(x:Bool):Bool := f unit = 1;
""",
            "f",
            [],
            5000,
        ),
        (
            """mutual
  @example(f 0 = g 0)
  def f(n:Int):Int := ?hf;
  def g(n:Int):Int := ?hg;
end
""",
            "f",
            [("hg", 3)],
            5000,
        ),
        (
            """mutual
  @example(f 0 = g 0)
  def f(n:Int):Int := ?hf;
  def g(n:Int):Int := ?hg;
end
""",
            "f",
            [],
            5000,
        ),
    ]
    for src, owner, sibling_fills, budget in cases:
        root = Path(tempfile.mkdtemp(prefix="aeon-native-member-adapter-"))
        path = root / "Main.ae"
        path.write_text(src)
        yield request(
            "member_fitness",
            cwd=str(root),
            package=str(REPO / "aeon"),
            path=str(path),
            owner=owner,
            sibling_fills=[(n, encode_literal(v)) for n, v in sibling_fills],
            candidates=[],
            adapter_budget_ms=budget,
            timeout_ms=30000,
        )


def adapter_wire(entry, constructors):
    def ground(value, constructor):
        if isinstance(value, tuple):
            if constructor or (value and type(value[0]) is str and value[0] in constructors):
                return {
                    "kind": "constructor",
                    "value": {"tag": value[0], "arguments": [ground(v, True) for v in value[1:]]},
                }
            if all(type(v) in (int, float, bool, str) for v in value):
                return {"kind": "list", "value": [encode_literal(v) for v in value]}
            return {"kind": "nested_list", "value": [ground(v, False) for v in value]}
        return {"kind": "scalar", "value": encode_literal(value)}

    def rows(key, *, constructor=False, default=None):
        vals = entry.get(key, default)
        return (
            None
            if vals is None
            else [[[ground(v, constructor) for v in ins], ground(out, constructor)] for ins, out in vals]
        )

    return {
        "evaluated_examples": rows("evaluated_examples", constructor=True, default=[]),
        "property_examples": rows("property_examples", constructor=True, default=[]),
        "constructor_io_examples": rows("constructor_io_examples", constructor=True),
        "io_examples": rows("io_examples"),
        "training_data": None
        if "training_data" not in entry
        else [[encode_literal(v) for v in row] for row in entry["training_data"]],
        "io_params": None if "io_params" not in entry else [n.name for n in entry["io_params"]],
        "budget_exhausted": False,
    }


def oracle_member_fitness(r):
    from aeon.core.terms import Literal
    from aeon.core.types import t_int, t_bool, t_float, t_string
    from aeon.core.substitutions import substitution
    from aeon.synthesis.identification import incomplete_functions_and_holes
    from aeon.synthesis.fitness_eval import without_main_placeholder, make_bundled_fitness_evaluator
    from aeon.synthesis.pbt.runner import property_corpora_for_target, make_property_fitness
    from aeon.synthesis.decorators import Goal
    from aeon.synthesis.api import SpecificationViolation
    from runtime_fitness_differential import score_bits

    d = AeonDriver(
        AeonConfig(no_main=True, synthesizer="enumerative", synthesis_budget=10, synthesis_ui=SilentSynthesisUI())
    )
    assert not d.parse(aeon_code=Path(r["path"]).read_text(), filename=r["path"])
    original = without_main_placeholder(d.core)
    original_targets = incomplete_functions_and_holes(d.typing_ctx, original)
    owners = {n for n, _ in original_targets}
    owner, holes = next((n, hs) for n, hs in original_targets if n.name == r["owner"])
    assert len(holes) == 1
    names = {h.name: h for _, hs in original_targets for h in hs}
    types = {int: t_int, bool: t_bool, float: t_float, str: t_string}

    def lit(raw):
        v = decode_literal(raw)
        return Literal(v, types[type(v)])

    for name, value in r["sibling_fills"]:
        original = substitution(original, lit(value), names[name])
    # In the real source entry point the active compilation session owns
    # the constructor registry. In particular sampled ADT labels must be
    # prepared with that registry, not a recently used session's registry.
    if "adapter_budget_ms" in r:
        with d.session.activate():
            corpora = property_corpora_for_target(
                d.typing_ctx,
                original,
                d.metadata,
                owner,
                owners,
                constructor_names=d.constructor_names,
                evaluation_ctx=d.evaluation_ctx,
            )
    else:
        corpora = property_corpora_for_target(
            d.typing_ctx,
            original,
            d.metadata,
            owner,
            owners,
            constructor_names=d.constructor_names,
            evaluation_ctx=d.evaluation_ctx,
        )
    if "adapter_budget_ms" in r:
        from aeon.synthesis.entrypoint import _ectx_for_workers
        from aeon.synthesis.example_adapters import adapt_example_metadata

        with d.session.activate():
            entry = adapt_example_metadata(
                d.typing_ctx,
                _ectx_for_workers(d.evaluation_ctx),
                original,
                owner,
                d.metadata.get(owner, {}),
                corpora,
                hole_name=holes[0],
                budget=r["adapter_budget_ms"] / 1000,
                requires_examples=False,
            )
        return adapter_wire(entry, d.constructor_names)
    goals = list(d.metadata.get(owner, {}).get("goals", []))
    goals.extend(Goal(minimize=True, length=1, function=c.spec.name, kind="property") for c in corpora)
    setup = io.StringIO()
    with contextlib.redirect_stdout(setup):
        fitness = make_bundled_fitness_evaluator(
            goals,
            d.evaluation_ctx,
            owner,
            original,
            [make_property_fitness(c, d.evaluation_ctx, target=owner) for c in corpora],
        )
    results = []
    for value in r["candidates"]:
        completed = substitution(original, lit(value), holes[0])
        if not check_type(d.typing_ctx, completed, Top()):
            results.append({"status": "type_rejected", "score_bits": [], "output": ""})
            continue
        out = io.StringIO()
        status = "passed"
        scores = []
        try:
            with contextlib.redirect_stdout(out):
                scores = score_bits(fitness(completed))
        except SpecificationViolation:
            status = "rejected"
        except Exception:
            status = "invalid"
        results.append({"status": status, "score_bits": scores, "output": out.getvalue()})
    return {
        "goals": [g.kind for g in goals],
        "properties": [c.spec.name.name for c in corpora],
        "setup_output": setup.getvalue(),
        "scores": results,
    }


def owner_round_case(src, members, script, budget_ms=0):
    root = Path(tempfile.mkdtemp(prefix="aeon-native-owner-round-"))
    path = root / "Main.ae"
    path.write_text(src)
    return request(
        "owner_rounds",
        cwd=str(root),
        package=str(REPO / "aeon"),
        path=str(path),
        members=members,
        script=[
            {"kind": "fail"}
            if value == "FAIL"
            else {"kind": "return", "value": None if value is None else encode_literal(value)}
            for value in script
        ],
        budget_ms=budget_ms,
        timeout_ms=30000,
    )


def owner_round_corpus():
    base = """mutual
  def f(n:Int):Int := ?hf;
  def g(n:Int):Int := ?hg;
end
"""
    # Successful first round; failures preserve prior candidates as aids,
    # and None clears a stub. A final genuine partial mapping is not accepted.
    yield owner_round_case(base, ["f", "g"], [1, 2])
    yield owner_round_case(base, ["f", "g"], [1, "FAIL", "FAIL", 3, 4, 5], 12000)
    yield owner_round_case(base, ["f", "g"], [None, 2, "FAIL", 3, 4, "FAIL"])
    yield owner_round_case(base, ["f", "g"], ["FAIL", "FAIL"] * 3)
    constrained = base.replace("def f", "@example(f 0=1)\n  def f")
    yield owner_round_case(constrained, ["f", "g"], [0, 0, 1, 2])
    yield owner_round_case(constrained, ["f", "g"], [0, 0] * 3)
    # The relational property forces one uniquely determined scalar output;
    # after rejection real trace/SMT refinement grows g's shared IO rows.
    property_src = base + "@property(3) def p(n:Bool):Bool := g 0=1;\n"
    yield owner_round_case(property_src, ["f", "g"], [0, 0, 1, 1])
    yield owner_round_case(property_src, ["f", "g"], [0, 0] * 3)
    yield owner_round_case(property_src, ["f", "g"], [0, "FAIL", 0, 1])
    relational = base + "@property(3) def p(b:Bool):Bool := f 0=g 0 && g 0=1;\n"
    yield owner_round_case(relational, ["f", "g"], [0, 0, 1, 1])
    refined = base.replace("def g(n:Int):Int", "def g(n:Int):{r:Int|r>=0}")
    yield owner_round_case(refined, ["f", "g"], [0, -1, 0, 1])


def owner_search_case(src, backend, budget_ms=0):
    root = Path(tempfile.mkdtemp(prefix="aeon-native-owner-search-"))
    path = root / "Main.ae"
    path.write_text(src)
    return request(
        "owner_search",
        cwd=str(root),
        package=str(REPO / "aeon"),
        path=str(path),
        backend=backend,
        budget_ms=budget_ms,
        timeout_ms=30000,
    )


def owner_search_corpus():
    base = """mutual
  @example(f 0=true)
  def f(n:Int):Bool := ?hf;
  @example(g 0=false)
  def g(n:Int):Bool := ?hg;
end
"""
    # Real member search: ordinary optimization over actual assertions.
    # Whole-program acceptance, rather than expression spelling, is compared.
    for backend in ("enumerative", "tdsyn_enumerative"):
        yield owner_search_case(base, backend, 6000)
        yield owner_search_case(
            base.replace("@example(f 0=true)", "@require(f 0=true)")
            + "@property(3) def p(b:Bool):Bool := f 0 != g 0;\n",
            backend,
            6000,
        )
        yield owner_search_case(
            """mutual
  def f(b:Bool):Bool := ?hf;
  def g(b:Bool):Bool := ?hg;
end
@property(2) def p(b:Bool):Bool := f b=true;
@property(2) def q(b:Bool):Bool := g b=false;
@property(2) def r(b:Bool):Bool := f b != g b;
""",
            backend,
            6000,
        )
        yield owner_search_case(base + "@property(3) def p(b:Bool):Bool := false;\n", backend, 6000)


def oracle_owner_search(r):
    from aeon.synthesis.entrypoint import synthesize_holes
    from aeon.synthesis.identification import incomplete_functions_and_holes
    from aeon.synthesis.modules.synthesizerfactory import make_synthesizer

    d = AeonDriver(
        AeonConfig(no_main=True, synthesizer=r["backend"], synthesis_budget=10, synthesis_ui=SilentSynthesisUI())
    )
    assert not d.parse(aeon_code=Path(r["path"]).read_text(), filename=r["path"])
    gates, refinements = [], []
    original_gate, original_refiner = source._joint_accepts, source._refine_obligations

    def gate(*args, **kwargs):
        result = original_gate(*args, **kwargs)
        gates.append(result)
        return result

    def refinement(*args, **kwargs):
        count = original_refiner(*args, **kwargs)
        refinements.append(count)
        return count

    source._joint_accepts, source._refine_obligations = gate, refinement
    try:
        with contextlib.redirect_stdout(io.StringIO()), d.session.activate():
            synth = make_synthesizer(r["backend"])
            synth.seed = 0
            mapping = synthesize_holes(
                d.typing_ctx,
                d.evaluation_ctx,
                d.core,
                incomplete_functions_and_holes(d.typing_ctx, d.core),
                d.metadata,
                synth,
                r["budget_ms"] / 1000,
                SilentSynthesisUI(),
                constructor_names=d.constructor_names,
                budget_eval=5.0,
            )
    finally:
        source._joint_accepts, source._refine_obligations = original_gate, original_refiner
    if r.get("public"):
        accepted = bool(gates and gates[-1])
        # These real source cases all return genuine fills. The constant-false
        # global property is the only expected rejection in this corpus.
        # Compare the public Rust API to the independently observed source
        # gate, not to source CLI's misleading success status.
        assert all(v is not None for v in mapping.values()), mapping
        if not accepted:
            assert gates == [False, False, False] and "def p(b:Bool):Bool := false;" in Path(r["path"]).read_text()
        return {
            "accepted": accepted,
            "filled": [[h.name, True] for h in mapping],
            "rejection": None if accepted else {"status": "property_rejected"},
        }
    return {
        "gates": gates,
        "refinements": refinements,
        "accepted": bool(gates and gates[-1]),
        "filled": [[h.name, v is not None] for h, v in mapping.items()],
    }


def oracle_owner_rounds(r):
    from aeon.core.terms import Abstraction, Annotation, Literal
    from aeon.core.types import t_int, t_bool, t_float, t_string
    from aeon.synthesis.identification import incomplete_functions_and_holes, get_holes_info
    from aeon.synthesis import entrypoint
    from aeon.synthesis.modules.enumerative import EnumerativeSynthesizer

    d = AeonDriver(
        AeonConfig(no_main=True, synthesizer="enumerative", synthesis_budget=10, synthesis_ui=SilentSynthesisUI())
    )
    assert not d.parse(aeon_code=Path(r["path"]).read_text(), filename=r["path"])
    targets = incomplete_functions_and_holes(d.typing_ctx, d.core)
    by_name = {n.name: (n, holes) for n, holes in targets}
    group = [by_name[n] for n in r["members"]]
    names = [name for name, _ in group]
    specs = get_holes_info(d.typing_ctx, d.core, Top(), targets, refined_types=True)
    types = {int: t_int, bool: t_bool, float: t_float, str: t_string}
    script = iter(r["script"])
    calls, gates, refinement_rows = [], [], []

    def rows(metadata):
        return [
            [
                [list(map(encode_literal, args)), encode_literal(value)]
                for args, value in metadata.get(name, {}).get("io_examples", [])
            ]
            for name in names
        ]

    def sibling_values(prog):
        by_binding = {binding.var_name: binding.var_value for binding in iterate_top_level(prog)}
        result = []
        for name in names:
            value = by_binding[name]
            while isinstance(value, (Abstraction, Annotation)):
                value = value.body if isinstance(value, Abstraction) else value.expr
            result.append(encode_literal(value.value) if isinstance(value, Literal) else None)
        return result

    original_member = entrypoint._synthesize_one
    original_gate, original_refiner = source._joint_accepts, source._refine_obligations

    def member(
        ctx, ectx, prog, fun_name, hole_name, ty, tyctx, metadata, synthesizer, budget, ui, budget_eval, **kwargs
    ):
        calls.append([fun_name.name, sibling_values(prog), rows(metadata), int(budget * 1000)])
        action = next(script)
        if action["kind"] == "fail":
            raise RuntimeError("controlled member search failure")
        if action["value"] is None:
            return None
        value = decode_literal(action["value"])
        return Literal(value, types[type(value)])

    def gate(*args, **kwargs):
        result = original_gate(*args, **kwargs)
        gates.append(result)
        return result

    def refinement(filled, members, ectx, metadata):
        count = original_refiner(filled, members, ectx, metadata)
        refinement_rows.append(rows(metadata))
        return count

    entrypoint._synthesize_one = member
    source._joint_accepts, source._refine_obligations = gate, refinement
    try:
        with contextlib.redirect_stdout(io.StringIO()):
            mapping = source._cosynthesize_group(
                d.typing_ctx,
                d.evaluation_ctx,
                d.core,
                group,
                specs,
                d.metadata,
                EnumerativeSynthesizer(),
                r["budget_ms"] / 1000,
                SilentSynthesisUI(),
                5,
                constructor_names=d.constructor_names,
            )
    finally:
        entrypoint._synthesize_one = original_member
        source._joint_accepts, source._refine_obligations = original_gate, original_refiner
    return {
        "calls": calls,
        "gates": gates,
        "refinement_rows": refinement_rows,
        "accepted": bool(gates and gates[-1]),
        "mapping": [[h.name, encode_literal(v.value) if v is not None else None] for h, v in mapping.items()],
    }


def corpus():
    f, g, h = Name("f", 6), Name("g", 7), Name("h", 8)
    f2 = Name("f", 9)
    # Enter order and genuine parent/child relation; unrelated equal outputs
    # cannot forge edges. Duplicate calls/edges keep the first Name identity.
    yield request(
        "accumulate",
        traces=[
            [trace_row(f, (2,), True), trace_row(g, (1,), True, 0), trace_row(f, (0,), True, 1)],
            [trace_row(h, (8,), True), trace_row(g, (1,), True), trace_row(f2, (0,), True)],
        ],
    )
    yield request(
        "accumulate",
        traces=[
            [trace_row(f, (1,), False), trace_row(g, (0,), True, 0), trace_row(h, (0,), False)],
            [trace_row(f, (1,), False), trace_row(f, (1,), False, 0), trace_row(f2, (1,), False, 0)],
        ],
    )
    yield request(
        "accumulate",
        traces=[
            [partial(f, (2,)), trace_row(g, (1,), 4, 0), trace_row(h, (3,), 4)],
            [trace_row(f, (0,), 4), partial(g, (1,), 0), trace_row(h, (3,), 4, 1)],
        ],
    )
    yield request(
        "accumulate",
        traces=[
            [trace_row(f, (+0.0,), -0.0), trace_row(g, (-0.0,), 0.0, 0), trace_row(f, (-0.0,), 0.0, 0)],
            [trace_row(f, (True,), 1), trace_row(g, (1,), True, 0), trace_row(f2, (True,), 1, 0)],
            [trace_row(f, ("a'b",), "x"), trace_row(g, ("a\nb",), "x", 0)],
        ],
    )
    yield request("accumulate", traces=[])
    yield request("accumulate", traces=[[trace_row(f, (2**90,), None), trace_row(g, (2**90,), None, 0)]])
    # Original source tests' grounded tail relation; observations at a pinned
    # call are ignored, including conflicting values. Member IDs can differ
    # for the same textual function name, as in the actual source UF map.
    yield solve(
        [(f, (0,), True), (f, (1,), False), (f, (2,), True)],
        [(g, (0,), False), (g, (1,), False), (f2, (2,), False)],
        [((f, (1,)), (g, (0,))), ((f, (2,)), (g, (1,)))],
        ["f", "g"],
    )
    yield solve([(f, (2,), True)], [(g, (1,), True)], [((f, (2,)), (g, (1,)))], ["f", "g"])
    yield solve([(f, (2,), True)], [(g, (1,), False)], [], ["f", "g"])
    yield solve([(f, (2,), True)], [(g, (1,), False)], [((f, (2,)), (g, (1,)))], ["f"])
    yield solve([(f, (0,), 1), (f, (0,), 2)], [(g, (0,), 3)], [], ["f", "g"])
    yield solve([], [], [((f, (0,)), (g, (0,)))], ["f", "g"])
    yield solve([(f, (0,), "a")], [(g, (1,), "b")], [((f, (0,)), (g, (1,)))], ["f", "g"])
    # Distinct Val constants are intentionally not constrained distinct.
    yield solve([(f, ("a",), "a")], [(g, ("b",), "b")], [], ["f", "g"])
    # Ground relational IR: these outputs are forced, not arbitrary models.
    for n in (0, 1, 2, -3, 10, 2**80):
        for required, observed in (
            (True, False),
            (False, True),
            (3, -3),
            (2**80, -(2**80)),
            (1.25, -2.5),
            (-0.125, 3.75),
        ):
            yield solve(
                [(f, (n,), required)],
                [(g, (n,), observed), (f2, (n,), observed)],
                [((f, (n,)), (g, (n,)))],
                ["f", "g"],
            )
            # Equality can force an obligation through a relational app
            # without a symbolic edge; nested Boolean IR handled separately.
            yield solve(
                [(f, (n,), required)],
                [(g, (n,), observed)],
                [],
                ["f", "g"],
                [("bin", "==", ("app", "f", (n,)), ("app", "g", (n,)))],
            )
    for n in range(5):
        yield solve(
            [(f, (n,), True)],
            [(g, (n,), True)],
            [],
            ["f", "g"],
            [("bin", "==", ("app", "f", (n,)), ("not", ("app", "g", (n,))))],
        )
        yield solve(
            [(f, (n,), n + 1)],
            [(g, (n,), n)],
            [],
            ["f", "g"],
            [
                (
                    "bin",
                    "&&",
                    ("bin", ">=", ("app", "g", (n,)), ("app", "f", (n,))),
                    ("bin", "<=", ("app", "g", (n,)), ("app", "f", (n,))),
                )
            ],
        )
        yield solve(
            [(f, (n,), False)],
            [(g, (n,), False)],
            [],
            ["f", "g"],
            [("bin", "||", ("app", "f", (n,)), ("app", "g", (n,)))],
        )
    yield solve([(f, (0,), False)], [(g, (1,), True)], [], ["f", "g"], [("app", "undeclared", (0,))])
    # Actual compiled filled-core trace/evaluation/refinement integration,
    # including a failing anchored sibling and a consistent reference.
    for odd in ("false", "if n = 0 then false else even (n - 1)"):
        yield source_case(
            f"""mutual
  @example(even 0 = true)
  @example(even 2 = true)
  def even(n:{{x:Int|x>=0}}):Bool decreasing_by [n] := if n = 0 then true else odd (n - 1);
  @example(odd 0 = false)
  def odd(n:{{x:Int|x>=0}}):Bool decreasing_by [n] := {odd};
end""",
            ["even", "odd"],
        )
    # Separate calls with equal values never create cross-call tail edges.
    yield source_case(
        """mutual
  @example(f 0 = 0)
  @example(f 2 = 2)
  def f(n:{x:Int|x>=0}):Int decreasing_by [n] := if n = 0 then 0 else g (n - 1);
  @example(g 0 = 0)
  def g(n:{x:Int|x>=0}):Int decreasing_by [n] := 0;
end""",
        ["f", "g"],
    )
    # Property probing sees the same anchored traces and failing unary Int
    # IR, even if ordinary PBT sampling happens to use different inputs.
    yield source_case(
        """mutual
  @example(even 0 = true)
  def even(n:{x:Int|x>=0}):Bool decreasing_by [n] := if n = 0 then true else odd (n - 1);
  @example(odd 0 = false)
  def odd(n:{x:Int|x>=0}):Bool decreasing_by [n] := false;
end
@property(10)
def comp(n:{x:Int|0<=x && x<6}):Bool:=even n = !(odd n);
""",
        ["even", "odd"],
        core_choice=True,
    )
    yield source_case(
        """mutual
  @example(even 0 = true)
  def even(n:{x:Int|x>=0}):Bool decreasing_by [n] := if n = 0 then true else odd (n - 1);
  @example(odd 0 = false)
  def odd(n:{x:Int|x>=0}):Bool decreasing_by [n] := if n = 0 then false else even (n - 1);
end
@property(10)
def comp(n:{x:Int|0<=x && x<6}):Bool:=even n = !(odd n);
""",
        ["even", "odd"],
    )

    yield from joint_corpus()
    yield from member_fitness_corpus()
    yield from member_examples_corpus()
    yield from owner_round_corpus()
    yield from owner_search_corpus()
    for case in owner_search_corpus():
        case["request"]["public"] = True
        yield case
    yield from version_space_corpus()
    yield from cata_scalar_corpus()
    yield from cata_binding_corpus()


def space_case(
    members,
    goal,
    inputs,
    *,
    depth=2,
    bank=5,
    conditions=3,
    recursive=4,
    keep=4,
    merge=True,
    closure=False,
    limit=4096,
    timeout=30000,
):
    return request(
        "version_space",
        members=[dict(name=n, arg_type=a, ret_type=r) for n, a, r in members],
        goal=goal,
        inputs=[encode_literal(v) for v in inputs],
        closure=closure,
        limit=limit,
        timeout_ms=timeout,
        options=dict(
            max_size=depth,
            max_bank=bank,
            cond_head=conditions,
            rec_head=recursive,
            rec_keep=keep,
            merge_observations=merge,
        ),
    )


def version_space_corpus():
    # Complete bounded spaces and real source prefixes with both compression
    # modes. Mixed signatures use exactly the first member's argument atoms.
    groups = [
        [("f", "Int", "Int")],
        [("p", "Int", "Bool")],
        [("f", "Bool", "Bool")],
        [("f", "Bool", "Int")],
        [("even", "Int", "Bool"), ("odd", "Int", "Bool")],
        [("f", "Int", "Int"), ("g", "Bool", "Bool")],
        [("g", "Bool", "Bool"), ("f", "Int", "Int")],
        [("x", "Int", "Int"), ("nil", "Int", "Bool")],
    ]
    for members in groups:
        for goal in ("Int", "Bool"):
            for merge in (True, False):
                for values in ([], [-1, 0, 1, 3, 2**90, True]):
                    yield space_case(members, goal, values, merge=merge)
    # Actual source observation-input closure excludes Bool and includes
    # nonnegative predecessor only; arbitrary-sized integers preserved.
    for values in ([True, False], [-3, -1, 0, 1, 9], [2**100, 2**100, 0, False]):
        for goal in ("Int", "Bool"):
            yield space_case(groups[4], goal, values, closure=True, depth=3)
    # Zero/small caps, stable insertion order, retained recursive shapes and
    # two-level terminal conditionals. Real default prefix remains lazy.
    for depth in (0, 1, 3):
        yield space_case(groups[4], "Bool", [0, 1, 2], depth=depth, bank=0, keep=5)
        yield space_case(groups[0], "Int", [0, 1, 2], depth=depth, bank=4, conditions=0)
        yield space_case(groups[0], "Int", [0, 1, 2], depth=depth, bank=4, recursive=0)
    for goal in ("Int", "Bool"):
        for merge in (True, False):
            yield space_case(
                groups[4],
                goal,
                [0, 1, 2, 3],
                depth=4,
                bank=48,
                conditions=16,
                recursive=64,
                keep=64,
                merge=merge,
                limit=256,
            )


def oracle_version_space(r):
    from aeon.synthesis.modules.contata import cata
    from itertools import islice

    members = [cata.MemberSig(**m) for m in r["members"]]
    inputs = [decode_literal(v) for v in r["inputs"]]
    if r["closure"]:
        # Observe the actual closure produced by synthesize_group. Stop only
        # its generator (before search); no independently reconstructed rows.
        captured = []
        original = cata._enumerate_bodies

        def capture(members, goal, max_size, values, **kwargs):
            captured.append(values)
            return iter(())

        cata._enumerate_bodies = capture
        try:
            sigs = [cata.MemberSig("int_inputs", "Int", "Int"), cata.MemberSig("bool_inputs", "Bool", "Bool")]
            examples = [
                cata.Example("bool_inputs", v, False) if isinstance(v, bool) else cata.Example("int_inputs", v, 0)
                for v in inputs
            ]
            assert cata.synthesize_group(sigs, examples) is None
        finally:
            cata._enumerate_bodies = original
        assert len(captured) == 1
        inputs = captured[0]
    names = {m.name for m in members}
    bodies = []
    for body in islice(cata._enumerate_bodies(members, r["goal"], inputs=inputs, **r["options"]), r["limit"]):
        vector = cata._value_vector(body, r["goal"], inputs)
        bodies.append(
            [
                str(body),
                cata._size(body),
                cata._contains_member_app(body, names),
                None if vector is None else [str(int(v)) for v in vector],
            ]
        )
    return {"bodies": bodies, "end": "prefix" if len(bodies) == r["limit"] else "exhausted"}


def cata_search_case(members, examples, *, depth=2, merge=True, reject=0, timeout=30000):
    return request(
        "cata_search",
        members=[dict(name=n, arg_type=a, ret_type=r) for n, a, r in members],
        examples=[[m, encode_literal(a), encode_literal(v)] for m, a, v in examples],
        max_size=depth,
        merge_observations=merge,
        reject_first=reject,
        timeout_ms=timeout,
    )


def cata_scalar_corpus():
    scalar = [
        [("f", "Int", "Int")],
        [("p", "Int", "Bool")],
        [("even", "Int", "Bool"), ("odd", "Int", "Bool")],
        [("f", "Bool", "Bool")],
        [("f", "Int", "Int"), ("g", "Bool", "Bool")],
        [("g", "Bool", "Int"), ("f", "Int", "Bool")],
    ]
    for members in scalar:
        for goal in ("Int", "Bool"):
            for merge in (True, False):
                r = space_case(
                    members,
                    goal,
                    [-1, 0, 1, 3, 2**90, True, False],
                    depth=2,
                    bank=5,
                    conditions=3,
                    recursive=4,
                    keep=4,
                    merge=merge,
                    limit=256,
                )
                r["request"]["kind"] = "cata_denote"
                del r["request"]["closure"]
                yield r

    for merge in (True, False):
        yield cata_search_case(scalar[0], [("f", 0, 1), ("f", 1, 2), ("f", 5, 6)], merge=merge)
        yield cata_search_case(scalar[0], [("f", 2**100, 2**100)], merge=merge)
        yield cata_search_case(scalar[1], [("p", i, i == 0) for i in range(4)], merge=merge)
        yield cata_search_case(scalar[3], [("f", False, False), ("f", True, True)], merge=merge)
        yield cata_search_case(scalar[0], [("f", True, 1), ("f", False, 0)], merge=merge)
        yield cata_search_case(scalar[0], [("f", -1, -1), ("f", 0, 0)], merge=merge)
    even_odd = [(name, i, (i % 2 == 0) == (name == "even")) for i in range(5) for name in ("even", "odd")]
    yield cata_search_case(scalar[2], even_odd, depth=3)
    yield cata_search_case(list(reversed(scalar[2])), even_odd, depth=3)
    # A member's candidate can be constrained by facts of its sibling, and
    # a conflicting sibling spec rules out candidates even for the first.
    mixed = [("a", "Int", "Int"), ("b", "Int", "Int")]
    yield cata_search_case(mixed, [("a", 1, 3), ("b", 0, 3)], depth=1, reject=1)
    yield cata_search_case(mixed, [("a", 1, 3), ("b", 0, 0)], depth=1, reject=1)
    yield cata_search_case(mixed, [("a", 0, 0), ("b", 0, 0), ("b", 0, 1)], depth=1)
    yield cata_search_case(mixed, [("a", 0, 0)], depth=1)
    yield cata_search_case(scalar[0], [], depth=1)
    yield cata_search_case(scalar[0], [("f", 0, 0), ("f", 0, 1)], depth=1)
    yield cata_search_case(scalar[0], [("f", 0, 4)], depth=0)
    yield cata_search_case(scalar[0], [("f", 0, 0)], depth=0, reject=1)
    yield cata_search_case(scalar[0], [("f", 0, 0)], depth=0, reject=2)
    yield cata_search_case(scalar[1], [("p", 0, True)], depth=1, reject=2)
    yield cata_search_case(mixed, [("a", 0, 0), ("b", 0, 0)], depth=0, reject=1)
    yield cata_search_case(scalar[4], [("f", 2, 4), ("g", False, False)], depth=1)
    yield cata_search_case([("f", "Bool", "Int")], [("f", True, 3), ("f", False, 4)], depth=1)
    yield cata_search_case(scalar[3], [("f", 0, True)], depth=0)


def cata_binding_corpus():
    from ast_differential import encode
    from aeon.core.types import (
        AbstractionType,
        Kind,
        TypeConstructor,
        TypePolymorphism,
        TypeVar,
        RefinementPolymorphism,
        t_int,
        t_bool,
    )

    a, b = Name("a", 900), Name("b", 901)
    alpha, beta = TypeVar(a), TypeVar(b)

    def arrow(x, y):
        return AbstractionType(Name("v", 902), x, y)

    int_bin = arrow(t_int, arrow(t_int, t_int))
    poly = TypePolymorphism(a, Kind.BASE, arrow(alpha, arrow(alpha, alpha)))
    eq = TypePolymorphism(a, Kind.BASE, arrow(alpha, arrow(alpha, t_bool)))
    two_forall = TypePolymorphism(a, Kind.BASE, TypePolymorphism(b, Kind.BASE, arrow(alpha, arrow(beta, t_bool))))
    ref_poly = RefinementPolymorphism(Name("p", 903), arrow(t_int, t_bool), int_bin)
    list_int = TypeConstructor(Name("List", 0), [t_int])
    bindings = [
        (Name("n", 11), t_int),
        (Name("n", 12), t_bool),
        (Name("+", 21), int_bin),
        (Name("+", 22), poly),
        (Name("-", 23), poly),
        (Name("==", 24), eq),
        (Name("<", 25), two_forall),
        (Name(">", 26), eq),
        (Name("List_nil", 30), list_int),
        (Name("List_empty", 31), arrow(list_int, t_bool)),
        (Name("List_cons", 32), arrow(t_int, arrow(list_int, list_int))),
        (Name("List_append", 33), arrow(list_int, arrow(list_int, list_int))),
        (Name("head", 34), arrow(list_int, t_int)),
        (Name("tail", 35), arrow(list_int, list_int)),
    ]
    groups = [("even", "Int", "Bool"), ("odd", "Int", "Bool")]
    for case in range(8):
        actual = bindings[:]
        if case == 1:  # alias precedence (the older exact alias still beats prefixed alias)
            actual += [
                (Name("nil", 36), list_int),
                (Name("empty", 37), arrow(list_int, t_bool)),
                (Name("isEmpty", 38), arrow(list_int, t_bool)),
            ]
        if case == 2:
            actual = actual[:2]  # missing operators must yield None, not invented names
        if case == 3:
            actual += [(Name("+", 39), int_bin)]  # final monomorphic shadow
        if case == 4:
            actual += [(Name("-", 40), ref_poly)]
        if case == 5:
            actual += [(Name("n", 13), list_int)]
        if case == 6:
            actual += [(Name("n", 13), TypeConstructor(Name("List", 0), [t_bool]))]
        if case == 7:
            actual += [(Name("n", 13), TypeConstructor(Name("List", 0), [TypeConstructor(Name("Intish", 0), [])]))]
        for goal in ("Int", "Bool"):
            r = space_case(
                groups if case < 6 else [("f", "Int", "Int")],
                goal,
                [0, 1, 2],
                depth=3,
                bank=5,
                conditions=3,
                recursive=4,
                keep=4,
                merge=False,
                limit=256,
            )
            p = r["request"]
            p["kind"] = "cata_bind"
            del p["closure"]
            p["bindings"] = [(name(n), encode("type", t)) for n, t in actual]
            p["parameter"] = name(Name("n", 13 if case >= 5 else 11))
            p["actual_members"] = {
                "even": name(Name("even", 42)),
                "odd": name(Name("odd", 43)),
                "f": name(Name("f", 46)),
            }
            # Member name lookup must beat operator lookup; x still binds the
            # parameter even when supplied as a member mapping in this seam.
            if case == 3:
                p["actual_members"]["+"] = name(Name("custom_plus", 44))
                p["actual_members"]["x"] = name(Name("wrong_param", 45))
            yield r

    def group(src, members, size=3):
        r = source_case(src, members)
        r["request"].update(kind="cata_bound_group", max_size=size)
        return r

    eo = """mutual
  @example(even 0 = true)
  @example(even 1 = false)
  @example(even 2 = true)
  @example(even 3 = false)
  @example(even 4 = true)
  def even (v: {x:Int | x >= 0}) : Bool decreasing_by [v] := ?he;
  @example(odd 0 = false)
  @example(odd 1 = true)
  @example(odd 2 = false)
  @example(odd 3 = true)
  @example(odd 4 = false)
  def odd (w: {x:Int | x >= 0}) : Bool decreasing_by [w] := ?ho;
end
"""
    yield group(eo, ["even", "odd"])
    yield group(eo, ["odd", "even"])
    yield group(eo + "@property(3)\ndef agree(n:{v:Int|0<=v && v<5}):Bool:=even n = !(odd n);\n", ["even", "odd"])
    yield group(eo + "@property(3)\ndef disagree(n:{v:Int|0<=v && v<5}):Bool:=even n = odd n;\n", ["even", "odd"])
    yield group(
        """@example(isZero 0 = true)
@example(isZero 1 = false)
@example(isZero 2 = false)
def isZero (x: {v:Int | v >= 0}) : Bool := ?hole;
""",
        ["isZero"],
    )
    yield group(
        """@example(inc 0 = 1)
@example(inc 1 = 2)
@example(inc 3 = 4)
def inc (u:Int):Int := ?h;
""",
        ["inc"],
    )
    yield group("def missing(n:Int):Int := ?h;\n", ["missing"])
    yield group(
        """@example(f 0 1 = 1)
def f(x:Int)(y:Int):Int := ?h;
""",
        ["f"],
    )
    yield group(
        """@example(f 0 = 0)
@example(f 0 = 1)
def f(x:Int):Int := ?h;
""",
        ["f"],
        size=1,
    )
    yield group(
        """@example(f 0 = 1)
@example(f 1 = 1)
def f(x:Int):{r:Int | r=0} := ?h;
""",
        ["f"],
    )


def oracle_cata_bind(r):
    from aeon.synthesis.modules.contata import cata, synthesizer as adapter
    from aeon.typechecking.context import TypingContext
    from aeon.utils.name import fresh_counter
    from ast_differential import encode, decode
    from itertools import islice

    ctx = TypingContext()
    for n, t in r["bindings"]:
        ctx = ctx.with_var(decode_name(n), decode("type", t))
    saved = fresh_counter.counter
    try:
        # Exact identity of fixture declarations and fresh predicate lambda.
        # Only one refinement-polymorphic operator is present in any case.
        fresh_counter.counter = 0
        ops = adapter._operator_names(ctx)
    finally:
        fresh_counter.counter = saved
    param = decode_name(r["parameter"])
    member_map = {k: decode_name(v) for k, v in r["actual_members"].items()}
    members = [cata.MemberSig(**m) for m in r["members"]]
    inputs = [decode_literal(v) for v in r["inputs"]]
    bodies = []
    for body in islice(cata._enumerate_bodies(members, r["goal"], inputs=inputs, **r["options"]), r["limit"]):
        term = adapter._to_core(body, param, member_map, ops)
        bodies.append([str(body), None if term is None else encode("term", term)])
    ty = adapter._param_type(ctx, param)
    return {
        "operators": {k: encode("term", v) for k, v in ops.items()},
        "param_type": None if ty is None else encode("type", ty),
        "param_dsl": adapter._dsl_type(ty),
        "bodies": bodies,
    }


def oracle_cata_bound_group(r):
    from aeon.synthesis.modules.contata.synthesizer import ContataSynthesizer
    from aeon.synthesis.identification import incomplete_functions_and_holes, get_holes_info
    from aeon.synthesis.fitness_eval import without_main_placeholder
    from ast_differential import encode

    d = AeonDriver(
        AeonConfig(no_main=True, synthesizer="contata", synthesis_budget=10, synthesis_ui=SilentSynthesisUI())
    )
    assert not d.parse(aeon_code=Path(r["path"]).read_text(), filename=r["path"])
    prog = without_main_placeholder(d.core)
    targets = incomplete_functions_and_holes(d.typing_ctx, prog)
    ordered = [next((n, hs[0]) for n, hs in targets if n.name == m) for m in r["members"]]
    holes = get_holes_info(d.typing_ctx, prog, Top(), targets, refined_types=True)
    fills = source._contata_version_space_group(ordered, holes, d.metadata, ContataSynthesizer(max_size=r["max_size"]))
    if fills is None:
        return {"bodies": None}

    def strip_ids(value):
        if isinstance(value, dict):
            if "text" in value and "id" in value:
                del value["id"]
            for v in value.values():
                strip_ids(v)
        elif isinstance(value, list):
            for v in value:
                strip_ids(v)
        return value

    with d.session.activate(), contextlib.redirect_stdout(io.StringIO()):
        accepted = source._joint_accepts(d.typing_ctx, d.evaluation_ctx, prog, fills, d.metadata, d.constructor_names)
    return {"bodies": strip_ids([[h.name, encode("term", fills[h])] for _, h in ordered]), "accepted": accepted}


def oracle_cata_denote(r):
    from aeon.synthesis.modules.contata import cata
    from itertools import islice
    import z3

    members = [cata.MemberSig(**m) for m in r["members"]]
    inputs = [decode_literal(v) for v in r["inputs"]]
    ufs = cata._build_ufs(members)
    rows = []
    for body in islice(cata._enumerate_bodies(members, r["goal"], inputs=inputs, **r["options"]), r["limit"]):
        values = []
        for v in inputs:
            try:
                d = cata._denote(body, v, ufs)
                values.append([str(d.sort()), " ".join(d.sexpr().split())])
            except ValueError:
                values.append({"error": "unsupported_shape"})
            except (TypeError, z3.Z3Exception):
                values.append({"error": "sort_error"})
        rows.append([str(body), values])
    return {"bodies": rows, "end": "prefix" if len(rows) == r["limit"] else "exhausted"}


def oracle_cata_search(r):
    from aeon.synthesis.modules.contata import cata
    import z3

    members = [cata.MemberSig(**m) for m in r["members"]]
    examples = [cata.Example(n, decode_literal(a), decode_literal(v)) for n, a, v in r["examples"]]
    candidates, accepted, counts = [], [], {}

    def accept(n, b):
        candidates.append([n, str(b)])
        counts[n] = counts.get(n, 0) + 1
        return counts[n] > r["reject_first"]

    def on_candidate(n, b):
        accepted.append([n, str(b)])

    try:
        res = cata.synthesize_group(
            members,
            examples,
            max_size=r["max_size"],
            accept_candidate=accept,
            on_candidate=on_candidate,
            merge_observations=r["merge_observations"],
        )
    except (TypeError, z3.Z3Exception):
        return {"error": "sort_error", "candidates": candidates, "accepted": accepted}
    return {
        "bodies": None if res is None else [[n, str(b)] for n, b in res.bodies.items()],
        "candidates": candidates,
        "accepted": accepted,
    }


def oracle(req):
    r = req["request"]
    if r["kind"] == "cata_bind":
        return oracle_cata_bind(r)
    if r["kind"] == "cata_bound_group":
        return oracle_cata_bound_group(r)
    if r["kind"] == "cata_denote":
        return oracle_cata_denote(r)
    if r["kind"] == "cata_search":
        return oracle_cata_search(r)
    if r["kind"] == "version_space":
        return oracle_version_space(r)
    if r["kind"] == "owner_search":
        return oracle_owner_search(r)
    if r["kind"] == "owner_rounds":
        return oracle_owner_rounds(r)
    if r["kind"] == "member_fitness":
        return oracle_member_fitness(r)
    if r["kind"] == "joint_acceptance":
        return oracle_joint(r)
    if r["kind"] == "accumulate":
        observed, symbolic, seen_obs, seen_sym = [], [], set(), set()
        for t in r["traces"]:
            trace = []
            for entry in t:
                n, args = decode_call(entry["call"])
                v = entry["result"]
                result = (lambda _x: None) if v["kind"] == "callable" else decode_literal(v["value"])
                trace.append([n, args, result, -1 if entry["parent"] is None else entry["parent"]])
            source._accumulate_trace(trace, observed, symbolic, seen_obs, seen_sym)
        return {"observed": [fact(*f) for f in observed], "symbolic": [edge(*e) for e in symbolic]}
    if r["kind"] == "solve":
        result = source._smt_unsat_core_obligations(
            [decode_fact(f) for f in r["spec"]],
            [decode_fact(f) for f in r["observed"]],
            [decode_edge(e) for e in r["symbolic"]],
            set(r["members"]),
            [decode_ir(ir) for ir in r["relational"]],
        )
        return {"obligations": ordered([fact(*f) for f in result])}
    assert r["kind"] == "source"
    d = AeonDriver(
        AeonConfig(no_main=True, synthesizer="enumerative", synthesis_budget=10, synthesis_ui=SilentSynthesisUI())
    )
    assert not d.parse(aeon_code=Path(r["path"]).read_text(), filename=r["path"])
    assert check_type(d.typing_ctx, d.core, Top())
    names = {binding.var_name.name: binding.var_name for binding in iterate_top_level(d.core)}
    members = [(names[k], names[k]) for k in r["members"]]
    before = {n: list(d.metadata.get(n, {}).get("io_examples", [])) for n, _ in members}
    captured = []
    actual_solver = source._smt_unsat_core_obligations

    def capture(spec, observed, symbolic, member_names, relational=None):
        captured.append((spec[:], observed[:], symbolic[:], list(relational or [])))
        return actual_solver(spec, observed, symbolic, member_names, relational=relational)

    source._smt_unsat_core_obligations = capture
    try:
        with contextlib.redirect_stdout(io.StringIO()):
            count = source._refine_obligations(d.core, members, d.evaluation_ctx, d.metadata)
    finally:
        source._smt_unsat_core_obligations = actual_solver
    assert len(captured) == 1
    spec, obs, sym, rel = captured[0]
    added = [
        fact(n, a, v, False)
        for n, _ in members
        for a, v in d.metadata.get(n, {}).get("io_examples", [])
        if (a, v) not in before[n]
    ]
    assert len(added) == count
    return {
        "spec": [fact(*f, False) for f in spec],
        "observed": ordered([fact(*f, False) for f in obs]),
        "symbolic": ordered([edge(*e, False) for e in sym]),
        "relational": [encode_ir(ir) for ir in rel],
        "added": ordered(added),
    }


# Only the explicitly identified source case with unordered property calls
# permits an alternative blame/core, and only after the actual source
# solver reproduces the native proposed obligations from actual observations.
CORE_CHOICES = {"cases": 0, "different": 0}


def compare(req, native):
    expected = oracle(req)
    if not req.get("contata_core_choice"):
        return native, expected
    CORE_CHOICES["cases"] += 1
    if native == expected:
        return native, expected
    if (
        set(native) != set(expected)
        or any(native[k] != expected[k] for k in expected if k != "added")
        or len(native.get("added", [])) != len(expected["added"])
        or not native.get("added")
    ):
        return native, expected

    def c(call):
        return Name(call["name"], 0), tuple(decode_literal(a) for a in call["args"])

    def f(fact):
        n, args = c(fact["call"])
        return n, args, decode_literal(fact["result"])

    # Do not replace source results with the native result. Re-invoke the
    # actual source UNSAT-core/refinement solver with just the independently
    # observed claims for the proposed blame calls, keeping spec, actual tail
    # edges and relational IR unchanged. Thus an alternative requires the
    # actual source solver to find a conflict and derive the exact value.
    wanted = {json.dumps(item["call"], sort_keys=True) for item in native["added"]}
    actual_blame_claims = [f(obs) for obs in expected["observed"] if json.dumps(obs["call"], sort_keys=True) in wanted]
    if not actual_blame_claims:
        return native, expected
    checked = source._smt_unsat_core_obligations(
        [f(v) for v in expected["spec"]],
        actual_blame_claims,
        [(c(e["parent"]), c(e["child"])) for e in expected["symbolic"]],
        set(req["request"]["members"]),
        [decode_ir(ir) for ir in expected["relational"]],
    )
    checked = ordered([fact(*v, False) for v in checked])
    if checked == native["added"]:
        CORE_CHOICES["different"] += 1
        return native, {**expected, "added": checked}
    return native, expected
