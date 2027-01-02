"""Run connected source programs with no Python executable on the native PATH.

The fixture builder is development-only; the executed compiler seam is the
statically linked native process. The differential suite separately invokes
the independent Python compiler on these same sources.
"""

import argparse
import json
import os
from pathlib import Path
import subprocess

from smt_prepare_differential import (
    connected_horn_corpus,
    connected_preconditions_corpus,
    connected_reachability_corpus,
)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--probe", required=True, type=Path)
    args = parser.parse_args()
    horn = list(connected_horn_corpus())
    reach = list(connected_reachability_corpus())
    preconditions = list(connected_preconditions_corpus())
    cases = horn + reach + preconditions
    result = subprocess.run(
        [str(args.probe.resolve())],
        input="".join(json.dumps(r) + "\n" for r in cases),
        capture_output=True,
        encoding="utf-8",
        env={**os.environ, "PATH": "/nonexistent"},
        check=True,
        timeout=120,
    )
    statuses = [json.loads(line)["result"] for line in result.stdout.splitlines()]
    expected = [
        {"stage": "native_horn", "status": status}
        for status in ("valid", "invalid", "valid", "valid", "invalid", "valid", "invalid")
    ]
    assert statuses[: len(horn)] == expected, statuses[: len(horn)]
    reach_results = statuses[len(horn) : len(horn) + len(reach)]
    expected_reach = [
        ("core_check", "UnreachablePatternError", []),
        ("native_horn", "valid", []),
        ("core_check", "UnreachablePatternError", [True]),
        ("core_check", "UnreachablePatternError", [True]),
        ("native_horn", "valid", [False, False]),
        ("native_horn", "invalid", [False, False]),
        ("native_horn", "invalid", [False, False]),
    ]
    assert [
        (r["stage"], r.get("status", r.get("result", {}).get("error")), r["auxiliary"]) for r in reach_results
    ] == expected_reach
    checks = statuses[len(horn) + len(reach) :]
    # Frozen outcomes from the actual source precondition pass, not final
    # program compilation. The differential suite checks full diagnostics.
    expected_pre = [
        "rejected",
        "rejected",
        "rejected",
        "rejected",
        "rejected",
        "rejected",
        "valid",
        "valid",
        "valid",
        "valid",
        "valid",
        "valid",
        "rejected",
        "valid",
        "rejected",
        "rejected",
        "valid",
        "rejected",
        "valid",
        "valid",
        "rejected",
        "valid",
        "rejected",
        "valid",
        "rejected",
        "rejected",
        "valid",
        "rejected",
        "valid",
        "valid",
        "valid",
        "rejected",
        "rejected",
        "valid",
        "rejected",
        "valid",
        "rejected",
        "valid",
        "rejected",
        "valid",
        "rejected",
        "valid",
        "valid",
        "valid",
        "valid",
        "valid",
        "valid",
        "valid",
        "valid",
        "valid",
        "valid",
        "rejected",
        "rejected",
        "valid",
        "rejected",
        "valid",
        "valid",
        "rejected",
        "rejected",
        "valid",
        "rejected",
    ]
    assert all(r["stage"] == "preconditions" for r in checks), checks
    assert [r["status"] for r in checks] == expected_pre, checks
    print("Native verification smoke: 7 Horn, 7 reachability, 61 precondition programs")


if __name__ == "__main__":
    main()
