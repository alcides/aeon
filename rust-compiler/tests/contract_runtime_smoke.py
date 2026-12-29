"""Standalone native scalar ABI and runtime contracts versus independent Python evaluation."""

import argparse
import json
import os
from pathlib import Path
import subprocess

from runtime_differential import scalar_native_corpus, contract_runtime_corpus, oracle


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--probe", required=True, type=Path)
    args = parser.parse_args()
    requests = [*scalar_native_corpus(), *contract_runtime_corpus()]
    proc = subprocess.run(
        [str(args.probe.resolve())],
        input="".join(json.dumps(q) + "\n" for q in requests),
        capture_output=True,
        encoding="utf-8",
        env={**os.environ, "PATH": "/nonexistent"},
        check=True,
        timeout=120,
    )
    lines = proc.stdout.splitlines()
    assert len(lines) == len(requests)
    for q, line in zip(requests, lines, strict=True):
        expected = oracle(q)
        actual = json.loads(line)
        assert actual == expected, (q, actual, expected)
    print(f"Native scalar and contract runtime: {len(requests)} independent comparisons, zero mismatches")


if __name__ == "__main__":
    main()
