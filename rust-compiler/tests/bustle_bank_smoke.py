"""Actual unguided source enumeration vs native typed, executable bank.

Capture the real source compiler's BUSTLE atoms, schemas and operations, then
limit component sets/maximum weights in both implementations. The Rust bank
recomputes constants and actual runtime observations; no outputs or accepting
labels are supplied to its search. Collector/learned guidance/optimization
archive and public backend dispatch are not claimed here.
"""

import argparse
import inspect
import json
import os
from pathlib import Path
import subprocess
import tempfile
import time
from unittest.mock import patch

from aeon.core.terms import TypeApplication, Var
from aeon.core.types import Top
from aeon.facade.driver import AeonConfig, AeonDriver
from aeon.synthesis.entrypoint import _synthesize_one
from aeon.synthesis.fitness_eval import without_main_placeholder
from aeon.synthesis.identification import get_holes_info, incomplete_functions_and_holes
from aeon.synthesis.modules.bustle import BustleSynthesizer, synthesizer as bustle
from aeon.synthesis.modules.bustle.search import SearchStats, enumerate_values
from aeon.synthesis.modules.symetric.synthesizer import base_key
from aeon.synthesis.uis.api import SilentSynthesisUI
from aeon.utils.name import fresh_counter
from ast_differential import encode
from pbe_candidate_smoke import Captured
from refinement_examples_smoke import encode_ground

REPO = Path(__file__).resolve().parents[2]


def evidence(record):
    path = os.environ.get("AEON_BUSTLE_EVIDENCE")
    if path:
        with open(path, "a", encoding="utf-8") as output:
            output.write(json.dumps(record, ensure_ascii=False) + "\n")


def head_name(t):
    while isinstance(t, TypeApplication):
        t = t.body
    return t.name.name if isinstance(t, Var) else ""


def shape(value):
    if isinstance(value, dict):
        return {k: shape(v) for k, v in value.items() if k != "loc"}
    if isinstance(value, (tuple, list)):
        return [shape(v) for v in value]
    return value


def fixture_cases():
    # Literal 1 is an example-consistent yet invalid refinement witness.
    # A later (x + 1) has the same observation vector and must be tried.
    yield (
        "merge_before_accept_guard",
        "@example(f 0 = 1) def f (x:Int): {r:Int | r=x+1} := ?h;",
        {"+"},
        3,
        100,
        2,
        True,
        "solution",
    )
    yield (
        "binary_partitions",
        "@example(f 2 5 = 7) @example(f 7 1 = 8) @example(f 3 9 = 12) def f (x:Int) (y:Int):Int := ?h;",
        {"+"},
        3,
        100,
        128,
        True,
        "solution",
    )
    yield (
        "errors_and_exhaustion",
        "@example(f 0=12345) @example(f 2=78901) def f (x:Int):Int := ?h;",
        {"/", "+", "*"},
        3,
        1000,
        3,
        True,
        "exhausted",
    )
    yield (
        "value_cap",
        "@example(f 0=12345) @example(f 2=78901) def f (x:Int):Int := ?h;",
        {"+"},
        4,
        12,
        128,
        True,
        "value limit",
    )
    yield "printed_term_identity", "@example(f 1=2) def f (x:Int):Int := ?h;", {"+"}, 3, 1000, 2, False, "exhausted"
    yield (
        "conditional",
        "@example(f true=11) @example(f false=22) def f (b:Bool):Int := ?h; def later:Int := 1;",
        {"if"},
        4,
        1000,
        2,
        True,
        "exhausted",
    )
    yield (
        "unicode_constants",
        '@example(f "λ😀-foo" = "😀-foo") @example(f "λ😀-bar" = "😀-foo") def f (s:String):String := ?h;',
        set(),
        1,
        200,
        3,
        True,
        "solution",
    )
    yield (
        "chain",
        (REPO / "examples/synthesis/bustle/list.ae").read_text(),
        {"Chain_cons"},
        3,
        1000,
        128,
        True,
        "solution",
    )
    yield (
        "tree",
        (REPO / "examples/synthesis/bustle/tree.ae").read_text(),
        {"Tree_branch", "Tree_leaf"},
        3,
        1000,
        2,
        True,
        "solution",
    )
    yield (
        "ternary_native_helper",
        "def put (b:Bool) (x:Int) (y:Int):Int := if b then x else y; @example(f true 2 3 = 2) @example(f false 7 4 = 4) def f (b:Bool) (x:Int) (y:Int):Int := ?h;",
        {"put"},
        4,
        1000,
        5,
        True,
        "solution",
    )
    yield (
        "actual_if_solution",
        "@example(f true 2 3 = 2) @example(f false 7 4 = 4) def f (b:Bool) (x:Int) (y:Int):Int := ?h;",
        {"if"},
        4,
        1000,
        3,
        True,
        "solution",
    )
    yield (
        "nested_unary",
        "def inc (x:Int):Int := x+1; @example(f 2=4) @example(f 5=7) def f (x:Int):Int := ?h;",
        {"inc"},
        3,
        1000,
        2,
        True,
        "solution",
    )
    yield (
        "ordered_mixed_partitions",
        "@example(f 1 3=5) @example(f 2 4=8) @example(f 5 2=12) def f (x:Int) (y:Int):Int := ?h;",
        {"+"},
        5,
        1000,
        4,
        True,
        "solution",
    )
    yield (
        "scalar_bound",
        "def huge (x:Int):Int := 1000000000+x; @example(f 0=54321) @example(f 1=54322) def f (x:Int):Int := ?h;",
        {"huge"},
        2,
        1000,
        2,
        True,
        "exhausted",
    )
    yield (
        "parametric_constructor",
        "inductive Box a | mk (value:a) : (Box a) @example(wrap 4 = Box.mk 4) @example(wrap 7 = Box.mk 7) def wrap (x:Int) : (Box Int) := ?wrap;",
        {"Box_mk"},
        2,
        1000,
        3,
        True,
        "solution",
    )
    yield (
        "parametric_nullary",
        "inductive Chain a | nil : (Chain a) | cons (head:a) (tail:(Chain a)) : (Chain a) @example(single 4 = Chain.cons 4 Chain.nil) @example(single 7 = Chain.cons 7 Chain.nil) def single (x:Int) : (Chain Int) := ?single;",
        {"Chain_cons"},
        3,
        1000,
        3,
        True,
        "solution",
    )
    yield (
        "adt_observer",
        "inductive Box | mk (value:Int) : Box def read (b:Box):Int := match b with | .mk value => value; @example(unbox (Box.mk 4)=4) @example(unbox (Box.mk 7)=7) def unbox (b:Box):Int := ?unbox;",
        {"read"},
        2,
        1000,
        3,
        True,
        "solution",
    )
    yield "derived_nonunique", "def f (x:{x:Int | x=0}):{r:Int | r>5} := ?h;", set(), 1, 100, 2, True, "solution"
    yield (
        "real_required_runtime",
        "@example(f 0=1) @require(f 1=2) def f (x:Int):Int := ?h;",
        {"+"},
        3,
        100,
        2,
        True,
        "solution",
    )


def run_fixture(probe, label, source, op_names, max_weight, max_values, batch_size, merge, expected_stop, path):
    path.write_text(source)
    fresh_counter.counter = 0
    d = AeonDriver(AeonConfig("bustle_baseline", SilentSynthesisUI(), 10, no_main=True))
    assert not list(d.parse(aeon_code=source, filename=str(path)))
    with d.session.activate():
        program = without_main_placeholder(d.core)
        targets = incomplete_functions_and_holes(d.typing_ctx, program)
        [(owner, [hole])] = targets
        goal, local = get_holes_info(d.typing_ctx, program, Top(), targets, refined_types=True)[hole]
        actual_synthesize = BustleSynthesizer.synthesize
        state = {}

        def capture(self, **kw):
            entry = kw["metadata"][owner]
            params = entry["io_params"]
            rows = entry.get("constructor_io_examples") or entry.get("io_examples") or entry["refinement_examples"]

            def exercise(atoms, operations, columns, expected, *, accept, valid, **options):
                schemas = inspect.getclosurevars(valid).nonlocals["schemas"]
                constants = bustle.extract_constants(columns, expected)
                n_prefix = len(params) + sum(map(len, constants.values()))
                assert n_prefix <= len(atoms)
                # Retain exactly the actual params/constant order. Add actual
                # supported nullary constructors for ADT fixtures.
                leaves = [v for v in atoms[n_prefix:] if head_name(v.term) in {"Chain_nil"}]
                atoms = [*atoms[:n_prefix], *leaves]
                ops = [
                    o for o in operations if head_name(o.head) in op_names and (not o.conditional or o.ret_key == "Int")
                ]
                assert not op_names or set(map(lambda o: head_name(o.head), ops)) == op_names, (
                    op_names,
                    [head_name(o.head) for o in ops],
                )
                accepted = []

                def record(value):
                    if accept(value):
                        accepted.append(value)
                        # This mode characterizes the bank's printed identity
                        # only, not objective archive selection.
                        return merge
                    return False

                stats = SearchStats()
                source_started = time.monotonic()
                sol = enumerate_values(
                    atoms,
                    ops,
                    columns,
                    expected,
                    accept=record,
                    predict=None,
                    deadline=time.monotonic() + 15,
                    max_weight=max_weight,
                    max_values=max_values,
                    batch_size=batch_size,
                    stats=stats,
                    valid=valid,
                    merge_observations=merge,
                )
                source_ms = round(1000 * (time.monotonic() - source_started), 3)
                req = dict(
                    cwd=str(path.parent),
                    package=str(REPO / "aeon"),
                    path=str(path),
                    owner=owner.name,
                    budget_ms=15000,
                    example_budget_ms=2000,
                    bustle=dict(
                        goal=base_key(kw["type"]),
                        param_keys=[v.key for v in atoms[: len(params)]],
                        schemas=schemas,
                        leaves=[dict(term=encode("term", v.term), key=v.key) for v in leaves],
                        operations=[
                            dict(
                                head=encode("term", o.head),
                                arg_keys=o.arg_keys,
                                ret_key=o.ret_key,
                                conditional=o.conditional,
                            )
                            for o in ops
                        ],
                        max_weight=max_weight,
                        max_values=max_values,
                        batch_size=batch_size,
                        merge_observations=merge,
                        include_constants=True,
                    ),
                )
                native_started = time.monotonic()
                response = json.loads(
                    subprocess.run(
                        [probe],
                        input=json.dumps({"op": "pbe_candidate", "request": req}) + "\n",
                        text=True,
                        capture_output=True,
                        check=True,
                        timeout=40,
                        env=dict(os.environ, PATH="/nonexistent"),
                    ).stdout
                )
                native_ms = round(1000 * (time.monotonic() - native_started), 3)
                assert response["status"] == "ok", response
                native = response["bustle"]
                assert not native.get("setup_error") and native["end"] is None, (label, native)
                assert stats.stopped == expected_stop, (label, stats.stopped, stats.generated)
                actual = native["stats"]
                for key in [
                    "generated",
                    "unique",
                    "duplicates",
                    "invalid",
                    "model_calls",
                    "reweighted",
                    "final_weight",
                    "stopped",
                ]:
                    assert actual[key] == getattr(stats, key), (label, key, actual[key], getattr(stats, key))
                indices = {id(v): i for i, v in enumerate(stats.values)}

                def same(n, v):
                    assert shape(n["term"]) == shape(encode("term", v.term)), (label, n["term"], encode("term", v.term))
                    assert n["outputs"] == [encode_ground(x) for x in v.outputs], (label, n, v)
                    assert n["key"] == v.key and n["weight"] == v.weight
                    assert n["children"] == [indices[id(c)] for c in v.children], (label, n, v)

                assert len(actual["values"]) == len(stats.values)
                for n, v in zip(actual["values"], stats.values, strict=True):
                    same(n, v)
                assert (native["result"] is None) == (sol is None)
                if sol is not None:
                    same(native["result"], sol)
                assert len(native["accepted"]) == len(accepted)
                for n, v in zip(native["accepted"], accepted, strict=True):
                    same(n, v)
                if label in {"merge_before_accept_guard", "real_required_runtime"}:
                    assert sol is not None and any(v.outputs == sol.outputs for v in stats.values), stats
                if label in {"errors_and_exhaustion", "scalar_bound"}:
                    assert stats.invalid > 0
                if label == "derived_nonunique":
                    assert sol is not None and sol.outputs != expected and sol.outputs == (99,)
                    assert response["examples"]["derived"]["refinement_examples_unique"] is False
                state.update(
                    generated=stats.generated,
                    bank=len(stats.values),
                    accepted=len(accepted),
                    invalid=stats.invalid,
                    duplicates=stats.duplicates,
                    rows=len(rows),
                    stop=stats.stopped,
                    source_search_ms=source_ms,
                    native_request_ms=native_ms,
                )

                def source_value(v):
                    if v is None:
                        return None
                    return {
                        "term": encode("term", v.term),
                        "key": v.key,
                        "outputs": [encode_ground(x) for x in v.outputs],
                        "weight": v.weight,
                        "children": [indices[id(c)] for c in v.children],
                    }

                evidence(
                    {
                        "label": label,
                        "source_program": source,
                        "request": req,
                        "native": native,
                        "source": {
                            "stats": {**state, "values": [source_value(v) for v in stats.values]},
                            "result": source_value(sol),
                            "accepted": [source_value(v) for v in accepted],
                        },
                    }
                )
                raise Captured()

            with patch.object(bustle, "enumerate_values", exercise):
                actual_synthesize(self, **kw)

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
        assert state, label
        return state


def schema_oracle(probe):
    from aeon.synthesis.modules.bustle.values import valid_value

    schemas = {
        "Chain<Int>": {"nil": (), "cons": ("Int", "Chain<Int>")},
        "Chain<Bool>": {"nil": (), "cons": ("Bool", "Chain<Bool>")},
        "Tree": {"leaf": (), "node": ("Tree", "Tree"), "one": ("Tree",)},
        "Box": {"box": ("String", "Bool")},
    }
    nil = ("nil",)
    checks = [
        (0, "Int"),
        (-(10**9), "Int"),
        (10**9, "Int"),
        (10**9 + 1, "Int"),
        (-(10**9) - 1, "Int"),
        (True, "Int"),
        (1, "Bool"),
        (True, "Bool"),
        (False, "Bool"),
        ("😀" * 256, "String"),
        ("😀" * 257, "String"),
        (0.25, "Int"),
        (None, "Unit"),
        (nil, "Chain<Int>"),
        (("cons", True, nil), "Chain<Int>"),
        (("cons", True, nil), "Chain<Bool>"),
        (("cons", 1, nil), "Chain<Bool>"),
        (("cons", 1, nil), "Chain<Int>"),
        (("cons", 1), "Chain<Int>"),
        (("bad",), "Chain<Int>"),
        (("box", "λ😀", True), "Box"),
        (("box", "λ😀", 1), "Box"),
        (("box", "λ😀", True), "Opaque"),
    ]
    chain = nil
    for _ in range(17):
        checks.append((chain, "Chain<Int>"))
        chain = ("cons", 1, chain)
    tree = ("leaf",)
    for _ in range(9):
        checks.append((tree, "Tree"))
        tree = ("node", tree, tree)
    tree = ("leaf",)
    for _ in range(6):
        tree = ("node", tree, tree)
    checks.extend([(("one", tree), "Tree"), (("one", ("one", tree)), "Tree")])
    columns = [
        ["λ😀 alpha-alpha", "λ😀 alpha?", "alpha alpha!", "λ😀??αβγ", 17],
        ["a" * 20, "a" * 20, " - foo/.", "a" * 20, "λ😀"],
    ]
    expected = ["λ😀 alpha", "λ😀 alpha", "", "foo/.", "a" * 16]
    req = {
        "op": "bustle_values",
        "schemas": schemas,
        "checks": [(encode_ground(v), k) for v, k in checks],
        "columns": [[encode_ground(v) for v in column] for column in columns],
        "expected": [encode_ground(v) for v in expected],
    }
    response = json.loads(
        subprocess.run(
            [probe], input=json.dumps(req) + "\n", text=True, capture_output=True, check=True, timeout=10
        ).stdout
    )
    assert response["valid"] == [valid_value(v, k, schemas) for v, k in checks], response
    assert response["constants"] == [
        [k, [encode_ground(v) for v in values]] for k, values in bustle.extract_constants(columns, expected).items()
    ], response
    evidence(
        {
            "label": "schema_and_constants",
            "request": req,
            "native": response,
            "source": {
                "valid": [valid_value(v, k, schemas) for v, k in checks],
                "constants": [
                    [k, [encode_ground(v) for v in values]]
                    for k, values in bustle.extract_constants(columns, expected).items()
                ],
            },
        }
    )
    print("BUSTLE schema/constant oracle:", len(checks), "value checks; exact ordered extracted constants", flush=True)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--probe", required=True)
    parser.add_argument("--fixture")
    args = parser.parse_args()
    from loguru import logger

    logger.remove()
    totals = []
    if not args.fixture:
        schema_oracle(args.probe)
    with tempfile.TemporaryDirectory() as td:
        for i, case in enumerate(fixture_cases()):
            if args.fixture and case[0] != args.fixture:
                continue
            result = run_fixture(args.probe, *case, Path(td) / f"case_{i}.ae")
            print(case[0], json.dumps(result), flush=True)
            totals.append(result)
    print(
        "BUSTLE bank source comparison:",
        len(totals),
        "fixtures;",
        sum(x["generated"] for x in totals),
        "generated;",
        sum(x["bank"] for x in totals),
        "stored;",
        sum(x["accepted"] for x in totals),
        "accepted; zero mismatches",
    )


if __name__ == "__main__":
    main()
