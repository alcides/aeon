"""Actual source refinement helpers and native CPU IR/engine observations."""

import argparse
import json
import os
from pathlib import Path
import subprocess

from llvm_cpu_differential import oracle
from llvm_refinements_differential import checked_corpus, range_corpus, range_oracle


def main():
    from loguru import logger

    logger.disable("aeon")
    parser = argparse.ArgumentParser()
    parser.add_argument("--probe", required=True, type=Path)
    args = parser.parse_args()
    ranges = list(range_corpus())
    checked = list(checked_corpus())
    checked[0]["request"]["optimized_details"] = True
    requests = ranges + checked
    proc = subprocess.run(
        [str(args.probe.resolve())],
        input="".join(json.dumps(q) + "\n" for q in requests),
        capture_output=True,
        encoding="utf-8",
        env={**os.environ, "PATH": "/nonexistent"},
        check=True,
        timeout=240,
    )
    lines = proc.stdout.splitlines()
    assert len(lines) == len(requests), (len(lines), len(requests), proc.stderr[-2000:])
    mismatches = []
    observed = {"hints": 0, "shifts": 0, "call_ranges": 0}
    optimized_control = None
    for q, line in zip(requests, lines, strict=True):
        actual = json.loads(line)
        if q["op"] == "llvm_range":
            expected = range_oracle(q)
            label = str(q)
        else:
            expected = oracle(q)
            label = Path(q["request"]["path"]).read_text()
            if q["request"].get("optimized_details"):
                assert actual.pop("optimized_pipeline") == "default<O3>"
                optimized_control = actual.pop("optimized_logical_shift")
            observed["hints"] += bool(actual.get("refinement_hints"))
            observed["shifts"] += bool(actual.get("logical_shift"))
            observed["call_ranges"] += bool(actual.get("call_range"))
        if actual != expected:
            mismatches.append((label, actual, expected))
            if len(mismatches) <= 10:
                print("MISMATCH", mismatches[-1], flush=True)
    assert not mismatches, f"{len(mismatches)} mismatches total"
    # Positive controls cannot silently degrade into always-disabled hints.
    assert all(observed.values()), observed
    print(
        f"Native LLVM refinements: {len(ranges)} range comparisons, {len(checked)} actual checked source/LLVM comparisons, "
        f"zero mismatches; positive IR controls {observed}; actual O3 verified, post-O3 shift in first control: {optimized_control}"
    )


if __name__ == "__main__":
    main()
