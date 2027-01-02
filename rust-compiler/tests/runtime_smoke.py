"""Native execution and refinement folding, with no Python on compiler PATH.

Frozen outcomes were collected from the actual source evaluator and fold
pass by the differential suite. No full compiler acceptance is implied.
"""

import argparse
import json
import os
from pathlib import Path
import subprocess

from runtime_differential import connected_corpus as runtime_corpus
from refinement_exec_differential import connected_corpus as fold_corpus
from ast_differential import encode_literal


def nodes(v):
    if isinstance(v, dict):
        yield v
        for child in v.values():
            yield from nodes(child)
    elif isinstance(v, list):
        for child in v:
            yield from nodes(child)


def main_predicate(report):
    main = next(
        v["var_value"] for v in nodes(report["term"]) if v.get("tag") == "SRec" and v["var_name"]["text"] == "main"
    )
    return next(v["refinement"] for v in nodes(main) if v.get("tag") == "SRefinedType")


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--probe", required=True, type=Path)
    args = parser.parse_args()
    runtime = list(runtime_corpus())
    fold = list(fold_corpus())
    cases = runtime + fold
    p = subprocess.run(
        [str(args.probe.resolve())],
        input="".join(json.dumps(r) + "\n" for r in cases),
        capture_output=True,
        encoding="utf-8",
        env={**os.environ, "PATH": "/nonexistent"},
        check=True,
        timeout=120,
    )
    reports = [json.loads(line)["result"] for line in p.stdout.splitlines()]
    assert len(reports) == len(cases)
    values = [5, 5, "é😀", 5, 7, 3, 9, True, False, None, 5, True, False, True, 1, 1, 0, 100, 200, 0, True]
    assert len(values) == len(runtime)
    expected = [encode_literal(v) for v in values]
    nil = {"tag": "tuple", "value": [encode_literal("List_nil")]}
    for n in [1, 2, 3]:
        nil = {"tag": "tuple", "value": [encode_literal("List_cons"), encode_literal(n), nil]}
    expected[9] = nil
    for i, r in enumerate(reports[: len(runtime)]):
        assert r["stage"] == "runtime" and r["result"] == {"value": expected[i]}, r
        assert r["output"] == ("7\n" if i == 3 else ""), r
    checks = reports[len(runtime) :]
    expected_states = [
        "folded",
        "folded",
        "folded",
        "folded",
        "folded",
        "folded",
        "folded",
        "folded",
        "rejected",
        "rejected",
        "skipped_open_hole",
        "folded",
        "folded",
        "rejected",
        "skipped_open_hole",
        "folded",
        "folded",
    ]
    assert [r["status"] for r in checks] == expected_states
    for r in checks:
        if r["status"] == "rejected":
            assert r["stage"] == "preconditions" and "term" not in r and "output" not in r
        else:
            assert r["stage"] == "refinement_execution" and not r["deferred"] and "bound_core" in r
    for i, value in [(0, True), (1, False), (4, True), (5, False), (6, True), (7, True), (15, True)]:
        assert main_predicate(checks[i])["value"] == encode_literal(value)
    for i in [2, 3]:
        assert main_predicate(checks[i])["arg"]["value"] == encode_literal(3)
    assert main_predicate(checks[10])["tag"] == "SApplication"  # not folded with open hole
    assert main_predicate(checks[12])["arg"]["tag"] == "SApplication"  # division refused, retained
    # Effect tripwire: rejected precondition before hole guard; valid
    # precondition with unrelated hole skips all folding; no hole runs print.
    assert "output" not in checks[13] and checks[14]["output"] == "" and checks[16]["output"] == "7\n"
    print(f"Native execution smoke: {len(runtime)} runtime and {len(fold)} refinement/precheck programs")


if __name__ == "__main__":
    main()
