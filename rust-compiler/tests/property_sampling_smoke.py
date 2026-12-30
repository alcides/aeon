"""Exact source TypeSampler streams against a native process with PATH absent."""

import argparse
from collections import Counter
import json
import os
from pathlib import Path
import subprocess
from loguru import logger

import property_sampling_differential as fixture


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--probe", required=True, type=Path)
    args = parser.parse_args()
    logger.disable("aeon")
    requests = list(fixture.scalar_corpus())
    proc = subprocess.run(
        [str(args.probe.resolve())],
        input="".join(json.dumps(q) + "\n" for q in requests),
        capture_output=True,
        encoding="utf-8",
        env={**os.environ, "PATH": "/nonexistent"},
        timeout=180,
        check=True,
    )
    lines = proc.stdout.splitlines()
    assert len(lines) == len(requests)
    statuses = Counter()
    values = 0
    for q, line in zip(requests, lines, strict=True):
        native = json.loads(line)
        actual, expected = fixture.compare_scalar(q, native)
        assert actual == expected, (q, actual, expected)
        statuses[actual["status"]] += 1
        values += len(native.get("samples", []))
    print(f"Nonunique solver-choice evidence: {dict(fixture.MODEL_CHOICES)}")
    print(
        f"Native property scalar sampling: {len(requests)} comparisons, {values} checked samples, {dict(statuses)}; zero mismatches"
    )


if __name__ == "__main__":
    main()
