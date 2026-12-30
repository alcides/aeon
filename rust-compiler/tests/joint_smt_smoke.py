"""Shared SMT function synthesis with Python absent from the native PATH."""

import argparse
import json
import os
from pathlib import Path
import subprocess
from loguru import logger

from joint_smt_differential import compare, corpus
import joint_witness_differential


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--probe", required=True, type=Path)
    args = parser.parse_args()
    logger.disable("aeon")
    requests = list(corpus())
    direct = list(joint_witness_differential.corpus())
    all_requests = requests + direct
    proc = subprocess.run(
        [str(args.probe.resolve())],
        input="".join(json.dumps(q) + "\n" for q in all_requests),
        capture_output=True,
        encoding="utf-8",
        env={**os.environ, "PATH": "/nonexistent"},
        timeout=180,
        check=True,
    )
    lines = proc.stdout.splitlines()
    assert len(lines) == len(all_requests)
    candidates, unsat, rejected = 0, 0, 0
    for q, line in zip(requests, lines[: len(requests)], strict=True):
        native = json.loads(line)
        actual, expected = compare(q, native)
        assert actual == expected, (q, actual, expected, native)
        if "count" in actual:
            candidates += actual["count"]
            unsat += actual["status"] == "unsat"
            assert (
                actual["all_logical"]
                and actual["distinct"]
                and actual["validation_agrees"]
                and actual["logical_validation_agrees"]
            )
        else:
            rejected += 1
    direct_counts = {}
    for q, line in zip(direct, lines[len(requests) :], strict=True):
        actual = joint_witness_differential.normalize(json.loads(line))
        expected = joint_witness_differential.oracle(q)
        assert actual == expected, (q, actual, expected)
        direct_counts[actual["status"]] = direct_counts.get(actual["status"], 0) + 1
    print(f"Native independent logical witness checks: {len(direct)} requests, {direct_counts}, zero mismatches")
    print(
        f"Native joint SMT: {len(requests)} requests, {candidates} decoded product candidates, {unsat} unsat, {rejected} construction rejections, zero mismatches"
    )


if __name__ == "__main__":
    main()
