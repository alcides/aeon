"""Real source adapter/refinement sampler versus native compiled constructive goals.

Finite complete domains compare exact input sets and unique outputs. Arbitrary
Z3 witness order is not a contract: independently recheck each actual native
row against the source core and prove uniqueness/coverage in the source SMT
relation. Neither a timeout nor a source error is a valid witness.
"""

import argparse
from dataclasses import replace
from pathlib import Path
import json
import linecache
import os
import subprocess
import sys
import tempfile
from time import monotonic
from unittest.mock import patch

import z3

from aeon.core.liquid import LiquidLiteralBool, LiquidLiteralUnit
from aeon.core.substitutions import substitution_in_type
from aeon.core.terms import Abstraction, Let, Rec, Var
from aeon.core.types import AbstractionType
from aeon.facade.driver import AeonConfig, AeonDriver
from aeon.synthesis.api import SynthesisNotSuccessful, UnsupportedSynthesisGoal
from aeon.synthesis.entrypoint import _ectx_for_workers
from aeon.synthesis.example_adapters import adapt_example_metadata
from aeon.synthesis.fitness_eval import without_main_placeholder
from aeon.synthesis.identification import get_holes
from aeon.synthesis.refinement_examples import _base, _domain, _encode, _value_term, derive_refinement_examples
from aeon.synthesis.uis.api import SilentSynthesisUI
from aeon.typechecking.entailment import entailment_context
from aeon.typechecking.typeinfer import check_type
from aeon.utils.name import Name, fresh_counter
from aeon.verification.smt import base_functions, flatten, make_variable, mk_funs, mk_sorts, translate, translate_liq
from aeon.verification.smt_datatypes import constructors_for_env, measures_for_env
from aeon.verification.vcs import LiquidConstraint
from ast_differential import decode_literal, encode_literal

REPO = Path(__file__).resolve().parents[2]


def cases():
    for upper in (0, 1, 2, 4):
        for delta in (-5, 0, 3):
            yield f"def f (x:{{x:Int | (-2) <= x && x <= {upper}}}) : {{r:Int | r = x + ({delta})}} := ?h;", {}
    yield "def f (x:{x:Int | 0 <= x && x <= 2}) (y:{y:Int | x <= y && y <= 2}) : {r:Int | r = x+y} := ?h;", {}
    yield "def f (x:Bool) : {r:Bool | r = !x} := ?h;", {}
    yield "def f (x:Bool) (y:Bool) : {r:Bool | r = (x && y)} := ?h;", {}
    yield "def f (x:{x:Int | x = 0}) : {r:Int | r >= x} := ?h;", {}
    yield "def f (x:{x:Int | 0 <= x && x <= 2}) : {r:Int | r >= x} := ?h;", {}
    yield "def f (x:Int) : {r:Int | r = x + 1} := ?h;", {"max_examples": 5}
    # Reaching max_examples is not an exhaustion proof, even if the
    # last sampled input happens to be the last inhabitant.
    yield "def f (x:{x:Int | 0 <= x && x < 5}) : {r:Int | r = x} := ?h;", {"max_examples": 5}
    yield "def f (x:{x:Int | 0 <= x && x < 4}) : {r:Int | r = x} := ?h;", {"max_examples": 5}
    yield "def f (x:Int) : {r:Int | r = x} := ?h;", {"max_examples": 0}
    yield "def f (x:{x:Int | x = 1}) : {r:Int | r = x} := ?h;", {"hole": "h"}
    yield "def f (x:{x:Int | x = 1}) : {r:Int | r = x} := ?h;", {"hole": "absent"}
    yield "def f : {r:Int | r = 7} := ?h;", {}
    yield "def f (x:{x:Int | x = 9223372036854775809}) : {r:Int | r = x + 1} := ?h;", {}
    yield "def f (x:Int) : {r:Int | r > x && r < x} := ?h;", {}
    yield "def f (x:Int) : Int := ?h;", {}
    yield "def f (x:Int) : {r:Int | r = x + 2} := 1 + (?h : {y:Int | y = x + 1});", {}
    yield "def f (x:Int) : {r:Int | r = x + 2} := let y : {y:Int | y = x + 1} := ?inner in ?result;", {"hole": "inner"}
    yield "def f (x:{x:Int | x = 0}) : {r:Int | r >= x} := ?h;", {"alternate_delta": -10}
    yield "def f (x:Int) : Int := ?h;", {"requires_examples": False}
    yield "def f (x:Int) : Int := ?h;", {"entry": {"csv_examples": [[[encode_literal(1)], encode_literal(2)]]}}
    yield "def f (x:Int) : Int := ?h;", {"entry": {"training_data": [[encode_literal(4), encode_literal(5)]]}}
    yield "@example(f 1 = 2)\ndef f (x:Int) : Int := ?h;", {}
    yield "def f (x:Int) : {r:Int | r = x} := ?h;", {"owner": "absent"}
    yield "def f (x:Int) : {r:Int | r = x} := ?h;", {"budget_ms": 0}
    yield "def g (x:Int) : Int := x+1; def f (x:{x:Int | x = 0}) : {r:Int | r = x+2} := ?h;", {}


def extended_scalar_cases():
    # The first three were explicit staged guards in checkpoint 102.
    yield "def f (u:Unit) : {r:Int | r = 7} := ?h;", {}
    yield 'def f (s:{s:String | s = "λ"}) : {r:String | r = s} := ?h;', {}
    yield "def f (x:{x:Float | x = 1.5}) : {r:Float | r = x} := ?h;", {}
    yield "def f (u:{u:Unit | u = unit}) : {r:Int | r = 7} := ?h;", {}
    yield "def f (u:Unit) : {r:Unit | r = u} := ?h;", {}
    yield "def f : {r:Unit | r = unit} := ?h;", {}
    yield "def f (u:Unit) : {r:Int | r >= 0} := ?h;", {}
    yield "def f (u:Unit) : {r:Int | r >= 0} := ?h;", {"alternate_delta": -10}
    yield "def f (u:Unit) (x:{x:Int | 0 <= x && x <= 2}) : {r:Int | u = unit && r = x + 1} := ?h;", {}
    yield "def f (u:{u:Unit | u != unit}) : {r:Int | r = 0} := ?h;", {}
    yield "def f (u:Unit) : {r:Unit | r != u} := ?h;", {}
    yield "def f (unit:{x:Int | 0 <= x && x <= 2}) : {r:Int | r = unit + 1} := ?h;", {}
    yield 'def f (s:{s:String | s = "λ😀"}) : {r:String | r = s} := ?h;', {}
    yield 'def f (s:{s:String | s = ""}) : {r:String | r = s} := ?h;', {}
    yield r'def f (s:{s:String | s = "a\nβ"}) : {r:String | r=s} := ?h;', {}
    yield r'def f (s:{s:String | s = "a\x00β"}) : {r:String | r=s} := ?h;', {}
    yield r'def f (s:{s:String | s = "a\\β"}) : {r:String | r=s} := ?h;', {}
    # Z3Py StringVal interprets the literal backslash-u escape when
    # crossing the SMT boundary; the decoded executable value is "ab".
    yield r'def f (s:{s:String | s = "a\\u{62}"}) : {r:String | r=s} := ?h;', {}
    yield 'def f (s:{s:String | s = "a" || s = "β"}) : {r:String | r = s} := ?h;', {}
    yield (
        'def f (s:Unit) : {r:String | r = "a" || r = "β"} := ?h;',
        {
            "alternate_scalar_values": [encode_literal("a"), encode_literal("β")],
            "expect_distinct_alternative": True,
        },
    )
    yield 'def f (s:Unit) : {r:String | r = "' + "λ" * 256 + '"} := ?h;', {}
    yield (
        'def f (s:Unit) : {r:String | r = "' + "λ" * 257 + '"} := ?h;',
        {"reason_contains": "256-character example limit"},
    )
    yield "def f (x:{x:Float | x = 0.1}) : {r:Float | r = x} := ?h;", {}
    yield "def f (x:{x:Float | x = 0.1}) : {r:Float | r = x + 0.2} := ?h;", {}
    yield "def f (x:{x:Float | x = 0.125 || x = (-0.5)}) : {r:Float | r=x * 2.0} := ?h;", {}
    yield "def f (x:{x:Float | x = 0.0}) : {r:Float | r >= x} := ?h;", {}
    yield "def f (x:{x:Float | x * 3.0 = 1.0}) : {r:Float | r=x} := ?h;", {}
    yield (
        "def f (x:{x:Float | x*x = 2.0 && x > 0.0}) : {r:Float | r=x} := ?h;",
        {"reason_contains": "non-rational Float example"},
    )
    yield (
        "def f (x:{x:Float | 0.1 < x && x < 0.10000000000000003}) : {r:Float | r=x} := ?h;",
        {"max_examples": 5, "allow_rejected": True, "expect_reencoded": True},
    )
    yield (
        "def f (x:{x:Float | x <= 0.0 && x * 2.0 >= (-5.0e-324)}) : {r:Float | r=x} := ?h;",
        {"max_examples": 5, "allow_rejected": True},
    )
    yield "def f (x:{x:Float | x = 0.1}) (u:Unit) : {r:Float | r=x} := ?h;", {}
    yield "def f (x:{x:Float | x = (-0.0)}) : {r:Float | r=x} := ?h;", {}
    for literal in ("5.0e-324", "1.0e-323", "(-5.0e-324)", "1.0e308", "1.7976931348623157e308"):
        yield (
            f"def f (x:{{x:Float | x = {literal}}}) : {{r:Float | r=x}} := ?h;",
            {"alternate_scalar_values": [encode_literal(0.0)]},
        )
    yield "def f (x:{x:Float | x = 0.25}) (y:{y:Float | y = x * 2.0}) : {r:Float | r=x+y} := ?h;", {}
    yield "type Opaque\ndef f (x:Opaque) : {r:Opaque | r=x} := ?h;", {}


def source_relation(ctx, core, owner):
    # Independently build the source relation from actual compiled Rec types.
    constructors = {}
    prefix = ctx
    rec = core
    while isinstance(rec, (Let, Rec)):
        if isinstance(rec, Rec):
            constructors[rec.var_name.name] = (rec.var_name, rec.var_type)
        if rec.var_name == owner:
            break
        if isinstance(rec, Rec):
            prefix = prefix.with_var(rec.var_name, rec.var_type)
        rec = rec.body
    params = []
    declared, body = rec.var_type, rec.var_value
    while isinstance(declared, AbstractionType) and isinstance(body, Abstraction):
        params.append((body.var_name, declared.var_type))
        declared = substitution_in_type(declared.type, Var(body.var_name), declared.var_name)
        body = body.body
    ctx = prefix
    for name, ty in params:
        ctx = ctx.with_var(name, ty)
    result = Name("independent_result", fresh_counter.fresh())
    ctx = ctx.with_var(result, declared)
    clauses = list(flatten(entailment_context(ctx, LiquidConstraint(LiquidLiteralBool(False)))))
    solver = z3.Solver()
    solver.set(timeout=2000)
    solver.add(*(translate(c) for c in clauses))
    env = dict(base_functions)
    env["unit"] = translate_liq(LiquidLiteralUnit(), {})
    for c in clauses:
        env.update(mk_funs(c.functions, mk_sorts(c.sorts)))
    env.update(constructors_for_env())
    env.update(measures_for_env())
    variables = [make_variable(str(n), _base(t)) for n, t in params]
    output = make_variable(str(result), _base(declared))
    env.update({str(n): v for (n, _), v in zip(params, variables)})
    solver.add(*(_domain(v, t, constructors, env, bounded=False) for (_, t), v in zip(params, variables)))
    solver.add(_domain(output, declared, constructors, env, bounded=False))
    return prefix, constructors, params, declared, solver, variables, output


def decode_ground(v):
    if v["kind"] == "constructor":
        data = v["value"]
        return (data["tag"], *(decode_ground(a) for a in data["arguments"]))
    assert v["kind"] == "scalar"
    return decode_literal(v["value"])


def encode_ground(v):
    if isinstance(v, tuple):
        return {"kind": "constructor", "value": {"tag": v[0], "arguments": [encode_ground(a) for a in v[1:]]}}
    return {"kind": "scalar", "value": encode_literal(v)}


def adt_cases():
    # The former explicit staged guard now goes through both real oracles.
    yield "inductive Wrapped | wrap (u:Unit) : Wrapped def f (x:Wrapped) : {r:Wrapped | r=x} := ?h;", {}
    yield "inductive Choice | off : Choice | on : Choice def f (x:Choice) : {r:Choice | r=x} := ?h;", {}
    yield "inductive Boxed | box (x:Bool) : Boxed def f (x:Boxed) : {r:Boxed | r=x} := ?h;", {}
    yield "inductive Pair | pair (x:Bool) (y:{y:Bool | y=x}) : Pair def f (x:Pair) : {r:Pair | r=x} := ?h;", {}
    yield "inductive Boxed a | box (x:a) : (Boxed a) def f (x:(Boxed Bool)) : {r:(Boxed Bool) | r=x} := ?h;", {}
    yield "inductive Boxed | box (x:{x:Int | 0 <= x && x <= 2}) : Boxed def f (x:Boxed) : {r:Boxed | r=x} := ?h;", {}
    yield "inductive Wrapped | wrap (u:Unit) : Wrapped def f (x:Wrapped) (b:Bool) : {r:Bool | r=b} := ?h;", {}
    yield "inductive Boxed | box (x:Bool) : Boxed def f (b:Bool) : {r:Boxed | r=r && b=b} := ?h;", {}
    # Even though the sample is depth-limited, the unbounded proof domain
    # must keep longer lists possible.
    list_decl = "inductive Chain a | nil : (Chain a) | cons (x:a) (xs:(Chain a)) : (Chain a) "
    yield list_decl + "def f (x:(Chain Unit)) : {r:(Chain Unit) | r=x} := ?h;", {}
    yield list_decl + "def f (x:Unit) : {r:(Chain Unit) | r=r && x=x} := ?h;", {}
    yield 'inductive Text | text (s:{s:String | s="λ😀" || s=""}) : Text def f (x:Text) : {r:Text | r=x} := ?h;', {}
    yield (
        "inductive RealBox | box (x:{x:Float | x=0.1 || x=0.125}) : RealBox def f (x:RealBox) : {r:RealBox | r=x} := ?h;",
        {},
    )
    measure_decl = (
        "inductive Chain a | nil : {xs:(Chain a) | len xs=0} "
        "| cons (x:a) (xs:(Chain a)) : {ys:(Chain a) | len ys=1+len xs} "
        "+ len (xs:(Chain a)) : {v:Int | v>=0} "
    )
    # Only nil fits the bounded output domain. A length-four chain is
    # outside that domain but genuinely satisfies the unbounded relation.
    yield (
        measure_decl + "def f (u:Unit) : {r:(Chain Unit) | Chain.len r=0 || Chain.len r=4} := ?h;",
        {"expect_bounded_nonunique": True},
    )
    yield (
        measure_decl + "def f (x:{x:(Chain Unit) | Chain.len x<=2}) : {r:(Chain Unit) | r=x} := ?h;",
        {"coverage_audit": True},
    )
    yield measure_decl + "def f (x:{x:(Chain Unit) | Chain.len x=4}) : {r:(Chain Unit) | r=x} := ?h;", {}
    yield "inductive Choice | off : Choice | on : Choice def f : {r:Choice | r=Choice.on} := ?h;", {}
    yield (
        (REPO / "examples/synthesis/puzzle/nand_full_adder.ae").read_text(),
        {"owner": "full_adder", "alternate_bit_depth": 6, "expect_distinct_alternative": True},
    )


def verify_native(ctx, core, owner, result, matches, allow_rejected=False, coverage_audit=False):
    prefix, constructors, params, declared, solver, variables, output = source_relation(ctx, core, owner)
    assert result["io_params"] == [{"text": n.name, "id": str(n.id)} for n, _ in params]
    native_unique = True
    targets = []
    blocks = []
    seen = set()
    rows = result["refinement_examples"]
    assert rows
    assert result["sample_end"] != "unknown"
    assert result["uniqueness_unknown"] == 0
    if result["coverage_unknown"]:
        assert coverage_audit and not result["refinement_examples_complete"]
    assert allow_rejected or result["rejected_rows"] == 0
    if allow_rejected:
        print(
            "rounded witnesses:",
            result["reencoded_rows"],
            "duplicate inputs:",
            result["duplicate_inputs"],
            "rejected models:",
            result["rejected_rows"],
            flush=True,
        )
    for raw_inputs, raw_out in rows:
        inputs, out = list(map(decode_ground, raw_inputs)), decode_ground(raw_out)
        assert len(inputs) == len(params)
        selected = []
        specialised = declared
        for (name, ty), value in zip(params, inputs):
            for previous, term in selected:
                ty = substitution_in_type(ty, term, previous)
            arg = _value_term(value, ty, constructors)
            assert check_type(prefix, arg, ty)
            selected.append((name, arg))
            specialised = substitution_in_type(specialised, arg, name)
        assert check_type(prefix, _value_term(out, declared, constructors), specialised)
        targets.append(specialised)
        encoded = [_encode(v, t, constructors) for (_, t), v in zip(params, inputs)]
        encoded_out = _encode(out, declared, constructors)
        ident = tuple(v.sexpr() for v in encoded)
        assert ident not in seen
        seen.add(ident)
        solver.push()
        solver.add(*(v == x for v, x in zip(variables, encoded)), output == encoded_out)
        assert solver.check() == z3.sat
        solver.pop()
        solver.push()
        solver.add(*(v == x for v, x in zip(variables, encoded)), output != encoded_out)
        status = solver.check()
        assert status != z3.unknown
        native_unique &= status == z3.unsat
        solver.pop()
        blocks.append(z3.Or(*(v != x for v, x in zip(variables, encoded))))
    assert result["refinement_examples_unique"] == native_unique
    solver.add(*blocks)
    coverage = solver.check()
    if coverage == z3.unknown:
        assert coverage_audit and not result["refinement_examples_complete"]
    if coverage_audit:
        print(
            "recursive-measure unbounded coverage audit: independent source",
            coverage,
            "native proof unknown",
            result["coverage_unknown"],
            flush=True,
        )
    if result["refinement_examples_complete"]:
        assert coverage == z3.unsat
    assert matches["witness"] and not matches["empty"] and not matches["wrong_types"]
    if any(v["kind"] == "constructor" for _, v in rows):
        assert not matches["malformed_arity"]
    if any(v["kind"] == "constructor" and v["value"]["arguments"] for _, v in rows):
        assert not matches["malformed_fields"]
    try:
        alternative = all(
            check_type(prefix, _value_term(decode_ground(v), declared, constructors), t)
            for v, t in zip(matches["alternative_outputs"], targets)
        )
    except (AssertionError, KeyError, TypeError, ValueError, z3.Z3Exception):
        alternative = False
    assert matches["alternative"] == alternative
    for key in ("invalid_depth", "invalid_logic"):
        probe = matches.get(key)
        if probe is not None:
            assert not probe["accepted"]
            assert not all(
                check_type(prefix, _value_term(decode_ground(v), declared, constructors), t)
                for v, t in zip(probe["outputs"], targets)
            )
    return len(rows)


def run_case(probe, source, options, path, budget_ms=5000):
    path.write_text(source)
    r = dict(
        cwd=str(path.parent),
        package=str(REPO / "aeon"),
        path=str(path),
        owner="f",
        hole=None,
        max_examples=32,
        budget_ms=budget_ms,
        seed=0,
        requires_examples=True,
        semantic_validation=budget_ms == 5000,
    )
    r.update(
        {
            k: v
            for k, v in options.items()
            if k
            not in (
                "staged_guard",
                "allow_rejected",
                "reason_contains",
                "expect_distinct_alternative",
                "expect_reencoded",
                "coverage_audit",
                "expect_bounded_nonunique",
            )
        }
    )
    native = json.loads(
        subprocess.run(
            [probe],
            input=json.dumps({"op": "refinement_examples", "request": r}) + "\n",
            text=True,
            capture_output=True,
            check=True,
            env=dict(os.environ, PATH="/nonexistent"),
            timeout=30,
        ).stdout
    )
    fresh_counter.counter = 0
    d = AeonDriver(AeonConfig("enumerative", SilentSynthesisUI(), 5, no_main=True))
    if r["semantic_validation"]:
        d.session.options = replace(d.session.options, smt_rlimit=1_000_000)
    errors = d.parse(aeon_code=source, filename=str(path))
    assert not errors, (source, errors)
    core = without_main_placeholder(d.core)
    ctx = d.typing_ctx
    owner = next((rec.var_name for rec in _spine(core) if rec.var_name.name == r["owner"]), Name(r["owner"], -1))
    hole = next((h for h in get_holes(core) if h.name == r["hole"]), None)
    if r["hole"] and hole is None:
        hole = Name(r["hole"], -1)
    entry = dict(d.metadata.get(owner, {}))
    for key, value in r.get("entry", {}).items():
        if key == "training_data":
            entry[key] = [list(map(decode_literal, row)) for row in value]
        else:
            entry[key] = [(list(map(decode_literal, ins)), decode_literal(out)) for ins, out in value]
    unknown = []
    original_check = z3.Solver.check

    def record_check(solver, *args):
        verdict = original_check(solver, *args)
        if verdict == z3.unknown:
            caller = sys._getframe(1)
            unknown.append(
                (
                    solver.reason_unknown(),
                    caller.f_code.co_name,
                    linecache.getline(caller.f_code.co_filename, caller.f_lineno).strip(),
                )
            )
        return verdict

    with d.session.activate(), patch.object(z3.Solver, "check", record_check):
        started = monotonic()
        try:
            if r["max_examples"] != 32:
                source_result = derive_refinement_examples(
                    ctx, core, owner, hole_name=hole, max_examples=r["max_examples"], budget=r["budget_ms"] / 1000
                )
            else:
                source_result = adapt_example_metadata(
                    ctx,
                    _ectx_for_workers(d.evaluation_ctx),
                    core,
                    owner,
                    entry,
                    [],
                    hole_name=hole,
                    budget=r["budget_ms"] / 1000,
                    requires_examples=r["requires_examples"],
                )
        except (SynthesisNotSuccessful, UnsupportedSynthesisGoal) as exc:
            status = "unsupported" if isinstance(exc, UnsupportedSynthesisGoal) else "no_checked_examples"
            print(
                f"adapter {r['budget_ms']}ms: source {status} {(monotonic() - started) * 1000:.1f}ms; native {native.get('status')} {native.get('adapter_ms')}ms",
                flush=True,
            )
            assert not unknown, (source, unknown, exc)
            assert native.get("status") == status, (source, exc, native)
            if status == "no_checked_examples":
                assert "sample_end=unknown" not in native.get("reason", ""), (source, native)
            if options.get("reason_contains"):
                assert options["reason_contains"] in str(exc) and options["reason_contains"] in native.get(
                    "reason", ""
                ), (source, exc, native)
            return 0
        print(
            f"adapter {r['budget_ms']}ms: source ok {(monotonic() - started) * 1000:.1f}ms; native {native.get('status')} {native.get('adapter_ms')}ms",
            flush=True,
        )
        if unknown:
            assert options.get("coverage_audit") and not source_result["refinement_examples_complete"], (
                source,
                unknown,
            )
            assert all(
                function == "derive_refinement_examples" and line == "complete = uniqueness_solver.check() == z3.unsat"
                for _, function, line in unknown
            ), (source, unknown)
            print("source recursive-measure audit inconclusive:", unknown, flush=True)
        assert native.get("status") == "ok", (source, native)
        report = native["result"]
        derived = report["derived"]
        metadata = report["adapted"]["metadata"]
        if "refinement_examples" not in source_result:
            assert derived is None
            for key in ("training_data", "io_examples", "constructor_io_examples"):
                if key == "training_data":
                    rows = [[decode_literal(v) for v in row] for row in metadata.get(key, [])]
                else:
                    rows = [(list(map(decode_ground, ins)), decode_ground(out)) for ins, out in metadata.get(key, [])]
                assert rows == source_result.get(key, []), (key, rows, source_result)
            return 0
        assert derived is not None
        count = verify_native(
            ctx,
            core,
            owner,
            derived,
            native["matches"],
            options.get("allow_rejected", False),
            options.get("coverage_audit", False),
        )
        if options.get("expect_distinct_alternative"):
            assert native["matches"]["alternative"]
            assert native["matches"]["alternative_outputs"] != [out for _, out in derived["refinement_examples"]]
            assert not derived["refinement_examples_unique"]
        if options.get("expect_bounded_nonunique"):
            assert count == 1 and derived["sample_end"] == "unsat"
            assert decode_ground(derived["refinement_examples"][0][1]) == ("Chain_nil",)
            assert derived["refinement_examples_complete"] and not derived["refinement_examples_unique"]
            assert "constructor_io_examples" not in metadata and "io_examples" not in metadata
            print("only nil sampled; longer output independently disproves uniqueness", flush=True)
        if options.get("expect_reencoded"):
            assert derived["reencoded_rows"] > 0 and derived["duplicate_inputs"] > 0, derived
            assert not derived["refinement_examples_complete"]
        assert count == len(source_result["refinement_examples"])
        assert derived["refinement_examples_unique"] == source_result["refinement_examples_unique"]
        assert derived["refinement_examples_complete"] == source_result["refinement_examples_complete"]
        if derived["refinement_examples_complete"]:
            source_inputs = {
                json.dumps([encode_ground(v) for v in ins], sort_keys=True)
                for ins, _ in source_result["refinement_examples"]
            }
            assert source_inputs == {
                json.dumps([encode_ground(decode_ground(v)) for v in ins], sort_keys=True)
                for ins, _ in derived["refinement_examples"]
            }
            if derived["refinement_examples_unique"]:
                assert {
                    json.dumps(([encode_ground(v) for v in ins], encode_ground(out)), sort_keys=True)
                    for ins, out in source_result["refinement_examples"]
                } == {
                    json.dumps(
                        ([encode_ground(decode_ground(v)) for v in ins], encode_ground(decode_ground(out))),
                        sort_keys=True,
                    )
                    for ins, out in derived["refinement_examples"]
                }
        for key in ("training_data", "io_examples", "constructor_io_examples"):
            assert (key in metadata) == (key in source_result), (key, source, metadata)
        if derived["refinement_examples_unique"]:
            assert metadata["io_examples"] == metadata["constructor_io_examples"] == derived["refinement_examples"]
            if "training_data" in metadata:
                assert metadata["training_data"] == [
                    [v["value"] for v in ins] + [out["value"]] for ins, out in derived["refinement_examples"]
                ]
        return count


def _spine(term):
    while isinstance(term, (Let, Rec)):
        yield term
        term = term.body


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--adt-only", action="store_true")
    parser.add_argument("--probe", required=True, type=Path)
    parser.add_argument("--budget-ms", type=int, default=5000, choices=(2000, 5000))
    args = parser.parse_args()
    os.environ["AEON_SEED"] = "0"
    n = rows = guards = 0
    with tempfile.TemporaryDirectory() as root:
        path = Path(root) / "Main.ae"
        for source, options in (
            tuple(adt_cases()) if args.adt_only else (*cases(), *extended_scalar_cases(), *adt_cases())
        ):
            try:
                count = run_case(str(args.probe.resolve()), source, options, path, args.budget_ms)
                if options.get("coverage_audit"):
                    guards += 1
                    print(
                        f"separate recursive-measure proof audit: {count} independently checked witnesses; not counted as parity",
                        flush=True,
                    )
                    continue
                rows += count
                n += 1
            except Exception:
                print("FAILED:", source, options, flush=True)
                raise
            print(f"case {n} passed", flush=True)
    print(
        f"{n} real source fixtures, {rows} independently checked native witnesses, zero mismatches; {guards} separate proof audits (not counted as parity)"
    )


if __name__ == "__main__":
    main()
