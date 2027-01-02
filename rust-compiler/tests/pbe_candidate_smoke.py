"""Actual source entrypoint PBE probe/validator versus native owner-local execution.

Capture the real closure passed to BUSTLE by _synthesize_one, not a mock
evaluator. Independently evaluate the native corpus on source and invoke the
real source validator on corresponding source terms. This is a gate test,
not a claim that the BUSTLE enumerator, schemas or archive has been ported.
"""

import argparse
import contextlib
import io
from collections import Counter
import json
import os
from pathlib import Path
import subprocess
import tempfile
from unittest.mock import patch

from loguru import logger
from aeon.core.terms import Abstraction, Application, If, Let, Literal, Rec, TypeApplication, Var
from aeon.core.types import Top, t_bool, t_float, t_int, t_string, t_unit
from aeon.facade.driver import AeonConfig, AeonDriver
from aeon.synthesis.entrypoint import _synthesize_one
from aeon.synthesis.fitness_eval import without_main_placeholder
from aeon.synthesis.identification import get_holes_info, incomplete_functions_and_holes
from aeon.synthesis.modules.bustle import BustleSynthesizer
from aeon.synthesis.uis.api import SilentSynthesisUI
from aeon.utils.name import Name, fresh_counter
from ast_differential import encode
from refinement_examples_smoke import decode_ground, encode_ground

REPO = Path(__file__).resolve().parents[2]


def app(fun, *args):
    for arg in args:
        fun = Application(fun, arg)
    return fun


def lit(v):
    ty = {bool: t_bool, int: t_int, str: t_string, float: t_float, type(None): t_unit}[type(v)]
    return Literal(v, ty)


def op(name, *args):
    return app(TypeApplication(Var(Name(name, 0)), t_int), *args)


def raw(term, inputs, arguments=()):
    return {
        "term": encode("term", term),
        "inputs": [encode_ground(x) for x in inputs],
        "arguments": [encode_ground(x) for x in arguments],
    }


def cases():
    yield (
        "def inc (x:Int): {r:Int | r=x+1} := x+1; "
        "def f (x:{x:Int | 0<=x && x<=2}): {r:Int | r=x+1} := ?h; "
        "def later : Int := f 0;",
        lambda x, names: (
            [app(Var(names["inc"]), x[0]), x[0], lit(0), op("/", lit(1), lit(0))],
            [
                (Var(names["inc"]), [1], []),
                (Var(names["inc"]), [1], [3]),
                (x[0], [2], []),
                (Var(names["f"]), [1], []),
                (Var(names["later"]), [1], []),
                (Var(Name(x[0].name.name, -999)), [1], []),
            ],
        ),
        ["accepted", "example_rejected", "example_rejected", "probe"],
    )
    yield (
        "def f (x:{x:Int | 0<=x && x<=2}): {r:Int | r>=x} := ?h;",
        lambda x, n: (
            [op("+", x[0], lit(5)), x[0], op("-", x[0], lit(1)), app(Var(Name("+", 0)), x[0], lit(5)), lit(True)],
            [],
        ),
        ["accepted", "accepted", "example_rejected", "type_rejected", "unsupported"],
    )
    yield (
        "@example(f 0 = 0) def f (x:Int) : {r:Int | r=x} := ?h;",
        lambda x, n: ([lit(0), x[0], lit(False)], []),
        ["type_rejected", "accepted", "example_rejected"],
    )
    yield (
        "@example(f 0 = 0) @require(f 1 = 1) def f (x:Int):Int := ?h;",
        lambda x, n: ([lit(0), x[0]], []),
        ["runtime_rejected", "accepted"],
    )
    yield (
        "inductive Boxed | box (b:Bool) : Boxed def f (x:Boxed) : {r:Boxed | r=x} := ?h;",
        lambda x, n: (
            [x[0], app(Var(n["Boxed_box"]), lit(True))],
            [(Var(n["Boxed_box"]), [("Boxed_box", False)], [True])],
        ),
        ["accepted", "example_rejected"],
    )
    yield (
        "inductive Wrapped | wrap (u:Unit) : Wrapped def f (x:Wrapped): {r:Wrapped | r=x} := ?h;",
        lambda x, n: (
            [x[0], app(Var(n["Wrapped_wrap"]), lit(None))],
            [(Var(n["Wrapped_wrap"]), [("Wrapped_wrap", None)], [None])],
        ),
        ["accepted", "accepted"],
    )
    yield (
        "inductive Boxed a | box (b:a) : (Boxed a) def f (x:(Boxed Bool)): {r:(Boxed Bool) | r=x} := ?h;",
        lambda x, n: (
            [x[0], app(TypeApplication(Var(n["Boxed_box"]), t_bool), lit(True))],
            [(TypeApplication(Var(n["Boxed_box"]), t_bool), [("Boxed_box", False)], [False])],
        ),
        ["accepted", "example_rejected"],
    )
    yield (
        "inductive Bit | low (level:{d:Int | d>=0}): {b:Bit | value b=0 && depth b=level} "
        "| high (level:{d:Int | d>=0}): {b:Bit | value b=1 && depth b=level} "
        "+ value (b:Bit): {v:Int | 0<=v && v<=1} + depth (b:Bit): {d:Int | d>=0} "
        "def f (x:Bool): {r:Bit | (x && Bit.value r=1) || (!x && Bit.value r=0)} := ?h;",
        lambda x, n: (
            [
                If(x[0], app(Var(n["Bit_high"]), lit(6)), app(Var(n["Bit_low"]), lit(6))),
                If(x[0], app(Var(n["Bit_low"]), lit(6)), app(Var(n["Bit_high"]), lit(6))),
                If(x[0], app(Var(n["Bit_high"]), lit(-1)), app(Var(n["Bit_low"]), lit(-1))),
            ],
            [],
        ),
        ["accepted", "example_rejected", "example_rejected"],
    )
    yield (
        'def f (s:{s:String | s="λ😀" || s=""}): {r:String | r=s} := ?h;',
        lambda x, n: ([x[0], lit("λ😀")], []),
        ["accepted", "example_rejected"],
    )
    yield (
        "def f (x:{x:Float | x=0.125}): {r:Float | r=x} := ?h;",
        lambda x, n: ([x[0], lit(0.0)], []),
        ["accepted", "example_rejected"],
    )

    yield (
        "@example(f 0 = 0) def f (x:Int): {r:Int | r>=x} := ?h;",
        lambda x, n: ([op("+", x[0], lit(1)), x[0]], []),
        ["example_rejected", "accepted"],
    )
    yield (
        "@example(f 0 = 0) def f (x:Int):Int := ?h; @property(3) def p (b:Bool):Bool := if b then f 1 > 0 else f 2 > 0;",
        lambda x, n: ([lit(0), x[0]], []),
        ["runtime_rejected", "accepted"],
    )
    yield (
        r'@csv_data("0,1\n2,1") def f (x:Int):Int := ?h;',
        lambda x, n: ([lit(1), lit(0)], []),
        ["accepted", "example_rejected"],
    )
    yield (
        'def prefix:Unit := print "pbe-prefix"; '
        "def f (x:{x:Int | 0<=x && x<=1}): {r:Int | r=x+1} := ?h; "
        'def suffix:Unit := print "pbe-suffix";',
        shadow_terms,
        ["accepted", "example_rejected"],
    )
    yield (
        "inductive Chain a | nil : {xs:(Chain a) | len xs=0} "
        "| cons (x:a) (xs:(Chain a)) : {ys:(Chain a) | len ys=1+len xs} "
        "+ len (xs:(Chain a)) : {v:Int | v>=0} "
        "def f (u:Unit) : {r:(Chain Unit) | Chain.len r=0 || Chain.len r=4} := ?h;",
        chain_terms,
        ["accepted", "example_rejected"],
    )
    # The existing source's real nine-NAND expression, constructed as
    # a candidate from the exact prefix/lambda Names. No result is supplied.
    yield (
        (REPO / "examples/synthesis/puzzle/nand_full_adder.ae").read_text(),
        adder_terms,
        ["accepted", "example_rejected"],
    )


def shadow_terms(x, n):
    inner = Name(x[0].name.name, 1000999)
    correct = Let(inner, lit(1), op("+", x[0], Var(inner)))
    wrong = Let(inner, lit(1), Var(inner))
    return [correct, wrong], [
        (correct, [2], []),
        (Var(n["prefix"]), [0], []),
        (Var(n["suffix"]), [0], []),
        (x[0], [], []),
    ]


def chain_terms(x, n):
    nil = TypeApplication(Var(n["Chain_nil"]), t_unit)
    cons = TypeApplication(Var(n["Chain_cons"]), t_unit)
    one = app(cons, lit(None), nil)
    four = one
    for _ in range(3):
        four = app(cons, lit(None), four)
    return [four, one], []


def adder_terms(x, n):
    names = [Name("pbe_g" + str(i), 1000000 + i) for i in range(9)]
    (a, b, c) = x
    g = list(map(Var, names))
    nand = Var(n["nand"])
    bindings = [
        app(nand, a, b),
        app(nand, a, g[0]),
        app(nand, b, g[0]),
        app(nand, g[1], g[2]),
        app(nand, g[3], c),
        app(nand, g[3], g[4]),
        app(nand, c, g[4]),
        app(nand, g[5], g[6]),
        app(nand, g[0], g[4]),
    ]
    body = app(Var(n["AdderOutput_mk"]), g[7], g[8])
    for name, value in reversed(list(zip(names, bindings))):
        body = Let(name, value, body)
    return [body, app(Var(n["AdderOutput_mk"]), a, b)], []


class Captured(Exception):
    pass


def source_output(probe, term, inputs, args=()):
    try:
        v = probe(term, inputs)
        for arg in args:
            v = v(arg)
        return {"status": "callable"} if callable(v) else {"status": "ground", "value": encode_ground(v)}
    except Exception as exc:
        # Source runtime is real; retain exception class without requiring
        # identical Python/Rust error text.
        return {"status": "error", "category": type(exc).__name__}


def compare_observation(native, source):
    if source["status"] == "error":
        assert native["status"] == "error" and native["category"] == source["category"], (native, source)
    else:
        assert native == source, (native, source)


def run_case(probe, source, factory, expected, path):
    path.write_text(source)
    fresh_counter.counter = 0
    d = AeonDriver(AeonConfig("bustle_baseline", SilentSynthesisUI(), 10, no_main=True))
    assert not d.parse(aeon_code=source, filename=str(path))
    with d.session.activate():
        program = without_main_placeholder(d.core)
        targets = incomplete_functions_and_holes(d.typing_ctx, program)
        [(owner, [hole])] = targets
        goal, local = get_holes_info(d.typing_ctx, program, Top(), targets, refined_types=True)[hole]
        names = {}
        prefix = []
        params = []
        t = program
        while isinstance(t, (Let, Rec)):
            names[t.var_name.name] = t.var_name
            if t.var_name == owner:
                v = t.var_value
                while isinstance(v, Abstraction):
                    params.append(Var(v.var_name))
                    v = v.body
                break
            prefix.append(t.var_name)
            t = t.body
        # Suffix identities are deliberately unavailable to the raw probe.
        t = t.body
        while isinstance(t, (Let, Rec)):
            names[t.var_name.name] = t.var_name
            t = t.body
        candidates, raws = factory(params, names)
        bounds = []
        if "def inc" in source:
            y = Name("y", 1000998)
            bounds = [
                (Abstraction(y, op("+", params[0], Var(y))), [1], [[2], [7], [-2]]),
                (Var(names["inc"]), [1], [[2], [7]]),
            ]
        if "inductive Boxed | box" in source:
            bounds = [(Var(names["Boxed_box"]), [("Boxed_box", False)], [[False], [True]])]
        if "@minimize" in source:
            bounds = [
                (
                    Var(names["nand"]),
                    [("Bit_low", 0), ("Bit_high", 0), ("Bit_low", 0)],
                    [[("Bit_low", 0), ("Bit_high", 0)], [("Bit_high", 0), ("Bit_high", 0)]],
                )
            ]
        request = dict(
            cwd=str(path.parent),
            package=str(REPO / "aeon"),
            path=str(path),
            owner=owner.name,
            budget_ms=10000,
            example_budget_ms=2000,
            candidates=[encode("term", t) for t in candidates],
            raw=[raw(t, ins, args) for t, ins, args in raws],
            bound=[
                {
                    "term": encode("term", t),
                    "inputs": [encode_ground(v) for v in ins],
                    "calls": [[encode_ground(v) for v in call] for call in calls],
                }
                for t, ins, calls in bounds
            ],
        )
        result = json.loads(
            subprocess.run(
                [probe],
                input=json.dumps({"op": "pbe_candidate", "request": request}) + "\n",
                text=True,
                capture_output=True,
                check=True,
                timeout=40,
                env=dict(os.environ, PATH="/nonexistent"),
            ).stdout
        )
        assert result.get("status") == "ok", result
        observed = [r["end"]["status"] for r in result["candidates"]]
        assert observed == expected, (source, observed, expected, result)
        assert result["bindings"] == [encode("name", n) for n in prefix], (result["bindings"], prefix)
        if "pbe-prefix" in source:
            assert result["output"] == "pbe-prefix\n", result["output"]
        entry = result["examples"]["adapted"]["metadata"]
        derived = result["examples"]["derived"]
        rows = entry.get("constructor_io_examples") or entry.get("io_examples") or derived["refinement_examples"]
        inputs = [[decode_ground(v) for v in ins] for ins, _ in rows]
        if derived and not derived["refinement_examples_unique"] and observed[0] == "accepted":
            assert result["candidates"][0]["outputs"] != [out for _, out in rows], (source, result)
        state = {}
        actual_synthesize = BustleSynthesizer.synthesize

        def capture(self, **kw):
            source_entry = kw["metadata"][owner]
            src_rows = (
                source_entry.get("constructor_io_examples")
                or source_entry.get("io_examples")
                or source_entry["refinement_examples"]
            )
            actual_probe = source_entry["pbe_probe"]

            def src_probe(term, inputs):
                stdout = io.StringIO()
                with contextlib.redirect_stdout(stdout):
                    value = actual_probe(term, inputs)
                # Repeated row probes never re-execute the printing prefix.
                if "pbe-prefix" in source:
                    assert stdout.getvalue() == "", stdout.getvalue()
                return value

            match = source_entry.get("refinement_example_matches")
            assert set(tuple(v) for v in inputs) == set(tuple(v) for v, _ in src_rows), (inputs, src_rows)
            for i, (term, ins, args) in enumerate(raws):
                compare_observation(result["raw"][i], source_output(src_probe, term, ins, args))
            for (term, ins, calls), native_bound in zip(bounds, result["bound"], strict=True):
                value = src_probe(term, ins)
                assert callable(value) and native_bound["status"] == "bound", native_bound
                for args, observed in zip(calls, native_bound["calls"], strict=True):
                    v = value
                    for arg in args:
                        v = v(arg)
                    compare_observation(observed, {"status": "ground", "value": encode_ground(v)})
            for term, native in zip(candidates, result["candidates"]):
                source_obs = [source_output(src_probe, term, ins) for ins in inputs]
                for n, o in zip(native["outputs"], source_obs):
                    compare_observation({"status": "ground", "value": n}, o)
                if native["end"]["status"] == "probe":
                    assert any(o["status"] == "error" for o in source_obs), source_obs
                    continue
                assert len(native["outputs"]) == len(source_obs)
                ordered = tuple(src_probe(term, list(ins)) for ins, _ in src_rows)
                from aeon.synthesis.modules.bustle.values import identity

                # BUSTLE checks the concrete typed schema *before* exact
                # Python equality; True/1 (and nested fields) are distinct.
                consistent = (
                    match(ordered)
                    if callable(match)
                    else tuple(map(identity, ordered)) == tuple(identity(out) for _, out in src_rows)
                )
                assert native["examples_matched"] == consistent, (native, ordered, src_rows)
                if consistent:
                    valid = kw["validate"](term)
                    assert (native["end"]["status"] == "accepted") == valid, (native, term, valid)
                    if valid:
                        assert native["whole_program_checked"] and native["runtime_checked"]
            state["checked"] = True
            # For source BUSTLE-supported non-optimizing fixtures, also
            # invoke its actual accept closure with the real observed vectors.
            # Supply a finite candidate stream to that closure; this does not
            # claim the native enumerator or archive is implemented.
            if (
                "Wrapped" not in source
                and "Float" not in source
                and "@minimize" not in source
                and "Chain Unit" not in source
            ):
                from aeon.synthesis.modules.bustle import synthesizer as bustle
                from aeon.synthesis.modules.bustle.search import Value
                from aeon.synthesis.modules.symetric.synthesizer import base_key

                key = base_key(kw["type"])

                def exercise(*args, accept, valid, **options):
                    for term, native in zip(candidates, result["candidates"]):
                        try:
                            outputs = tuple(src_probe(term, list(ins)) for ins, _ in src_rows)
                        except Exception:
                            assert native["end"]["status"] == "probe"
                            continue
                        accepted = all(valid(v, key) for v in outputs) and accept(Value(term, key, outputs))
                        assert accepted == (native["end"]["status"] == "accepted"), (native, outputs)
                    state["actual_accept"] = True
                    raise Captured()

                with patch.object(bustle, "enumerate_values", exercise):
                    actual_synthesize(self, **kw)
            raise Captured()

        try:
            with patch.object(BustleSynthesizer, "synthesize", capture):
                _synthesize_one(
                    d.typing_ctx,
                    d.evaluation_ctx,
                    program,
                    owner,
                    hole,
                    goal,
                    local,
                    d.metadata,
                    BustleSynthesizer(guided=False),
                    10,
                    SilentSynthesisUI(),
                    2,
                    d.constructor_names,
                    {owner},
                )
        except Captured:
            pass
        assert state.get("checked"), "source capture not reached"
        guards = 0
        if "def inc" in source:
            zero = {**request, "budget_ms": 0, "raw": []}
            actual = json.loads(
                subprocess.run(
                    [probe],
                    input=json.dumps({"op": "pbe_candidate", "request": zero}) + "\n",
                    text=True,
                    capture_output=True,
                    check=True,
                    timeout=40,
                    env=dict(os.environ, PATH="/nonexistent"),
                ).stdout
            )
            assert actual["setup_error"]["status"] == "timeout" and "candidates" not in actual, actual
            guards += 1
            other = path.parent / "Multi.ae"
            other.write_text("def f (x:{x:Int | x=0}):{r:Int | r=x}:=?h; def g (x:Int):Int:=?k;")
            multi = {**request, "path": str(other), "candidates": [], "raw": [], "bound": []}
            actual = json.loads(
                subprocess.run(
                    [probe],
                    input=json.dumps({"op": "pbe_candidate", "request": multi}) + "\n",
                    text=True,
                    capture_output=True,
                    check=True,
                    timeout=40,
                    env=dict(os.environ, PATH="/nonexistent"),
                ).stdout
            )
            assert actual["setup_error"]["status"] == "unsupported" and "candidates" not in actual, actual
            guards += 1
        if "inductive Boxed | box" in source:
            malformed = {
                **request,
                "raw": [raw(params[0], [("Boxed_box",)], []), raw(params[0], [("not_registered", True)], [])],
            }
            actual = json.loads(
                subprocess.run(
                    [probe],
                    input=json.dumps({"op": "pbe_candidate", "request": malformed}) + "\n",
                    text=True,
                    capture_output=True,
                    check=True,
                    timeout=40,
                    env=dict(os.environ, PATH="/nonexistent"),
                ).stdout
            )
            assert [x["status"] for x in actual["raw"]] == ["unsupported", "unsupported"] and actual["candidates"][0][
                "end"
            ]["status"] == "accepted", actual
            guards += 2
        return (
            len(candidates),
            len(raws),
            len(rows),
            observed,
            state.get("actual_accept", False),
            guards,
            sum(len(r["outputs"]) for r in result["candidates"]),
            sum(len(calls) for _, _, calls in bounds),
        )


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--probe", required=True, type=Path)
    args = parser.parse_args()
    logger.disable("aeon")
    os.environ["AEON_SEED"] = "0"
    counts = Counter()
    with tempfile.TemporaryDirectory() as td:
        path = Path(td) / "Main.ae"
        for source, factory, expected in cases():
            try:
                nc, nr, rows, status, actual_accept, guards, output_count, bound_calls = run_case(
                    str(args.probe.resolve()), source, factory, expected, path
                )
            except Exception:
                print("FAILED", source, flush=True)
                raise
            counts.update(status)
            counts["fixtures"] += 1
            counts["actual_bustle_accept_fixtures"] += int(actual_accept)
            counts["native_guards"] += guards
            counts["candidate_outputs"] += output_count
            counts["bound_calls"] += bound_calls
            counts["candidates"] += nc
            counts["raw"] += nr
            counts["rows"] += rows
            print("passed", counts["fixtures"], status, flush=True)
    print("Native actual owner PBE:", dict(counts), "zero mismatches")


if __name__ == "__main__":
    main()
