"""Whole checked-core smoke with no Python runtime on native PATH.

Expected classes below were observed independently from the frozen source.
The full differential suite checks complete diagnostic positions, ownership
payloads, and warning messages; this smoke checks acceptance/rejection and
ordered classes without executing the Python compiler.
"""

import argparse
import json
import os
from pathlib import Path
import subprocess

from verification_driver_differential import corpus


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--probe", required=True, type=Path)
    args = parser.parse_args()
    cases = list(corpus())
    result = subprocess.run(
        [str(args.probe.resolve())],
        input="".join(json.dumps(r) + "\n" for r in cases),
        capture_output=True,
        encoding="utf-8",
        env={**os.environ, "PATH": "/nonexistent"},
        check=True,
        timeout=180,
    )
    outcomes = [json.loads(line)["result"] for line in result.stdout.splitlines()]
    plain = []
    for r in outcomes:
        if r["stage"] == "preconditions":
            assert r["status"] == "rejected", r
            plain.append("precondition")
            continue
        assert r["stage"] == "checked_core", r
        errors = [d.get("error", d.get("ownership", {}).get("detail", {}).get("kind")) for d in r["diagnostics"]]
        assert r["accepted"] == (not errors) and not r["deferred"], r
        plain.append(",".join(errors) or "ok")
    ref = "LiquidTypeCheckingFailedRelation"
    strict = "UndecidableRefinementError"
    assert plain == [
        # All 15 original Lock, Reader, Email, Downloader programs.
        "ok",
        "unused",
        ref,
        "ok",
        "ok",
        "unused",
        "ok",
        "ok",
        ref,
        "ok",
        "ok",
        ref,
        ref,
        "unused",
        "ok",
        # Conjunction vs disjunction, multiple definitions and combined QTT.
        "ok",
        ref,
        f"{ref},{ref}",
        ref,
        ref,
        "ok",
        ref,
        f"{ref},{ref}",
        f"{ref},unused",
        "unused",
        "ok",
        # Impossible parameter diagnostics, real zero division, List folding.
        "ok",
        "ok",
        "ok",
        ref,
        ref,
        "ok",
        "ok",
        ref,
        # Warning/default vs strict vs otherwise-invalid programs and holes.
        "ok",
        strict,
        "ok",
        "ok",
        strict,
        strict,
        ref,
        "unused",
        "ok",
        "ok",
        "precondition",
        "precondition",
        # Actual revised reachability, original Horn tournament and List,
        # then thrown core error short-circuiting linearity, Bool is not false.
        "UnreachablePatternError",
        "ok",
        "UnreachablePatternError",
        "UnreachablePatternError",
        "ok",
        ref,
        ref,
        "ok",
        ref,
        "ok",
        "ok",
        ref,
        "ok",
        ref,
        "UnreachablePatternError",
        "ok",
    ], plain
    for i in (26, 27, 28):
        assert len(outcomes[i]["false_parameter_warnings"]) == 1, outcomes[i]
    for i, construct in (
        (34, "nonlinear multiplication"),
        (35, "nonlinear multiplication"),
        (38, "non-constant division"),
        (39, "non-constant modulo"),
    ):
        assert [w["construct"] for w in outcomes[i]["decidability_warnings"]] == [construct], outcomes[i]
    for i in (36, 37, 40, 41):
        assert not outcomes[i]["decidability_warnings"], outcomes[i]
    print(f"Native checked-core smoke: {len(outcomes)} actual source programs, ordered diagnostics matched")


if __name__ == "__main__":
    main()
