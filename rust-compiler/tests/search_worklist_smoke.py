"""Actual source search worklist comparison through a PATH-absent process."""

import argparse
from collections import Counter
import json
import os
from pathlib import Path
import subprocess
from loguru import logger

import search_worklist_differential as fixture


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--probe", required=True, type=Path)
    args = parser.parse_args()
    logger.disable("aeon")
    requests = list(fixture.corpus())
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
    for q, line in zip(requests, lines, strict=True):
        actual = fixture.normalize(json.loads(line))
        expected = fixture.oracle(q)
        assert actual == expected, (q, actual, expected)
        kind = q["request"]["kind"]
        statuses[kind] += 1
        if kind == "search_equalities":
            statuses["conflict"] += actual["conflict"]
        elif kind == "search_expand":
            statuses["feasible"] += actual["feasible"]
        else:
            statuses["closed_terminals"] += len(actual["partials"])
    print(f"Native source worklist: {len(requests)} comparisons, {dict(statuses)}; zero mismatches")


if __name__ == "__main__":
    main()
