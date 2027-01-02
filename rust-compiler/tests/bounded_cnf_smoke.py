"""Native structural CNF checker versus the actual source, PATH absent."""

import argparse
from collections import Counter
import json
import os
from pathlib import Path
import subprocess
from loguru import logger

import bounded_cnf_differential as fixture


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
        native = json.loads(line)
        actual, expected = fixture.normalize(native), fixture.oracle(q)
        assert actual == expected, (q, actual, expected, native)
        statuses[actual["status"]] += 1
    print(f"Native bounded CNF: {len(requests)} independent source comparisons, {dict(statuses)}; zero mismatches")


if __name__ == "__main__":
    main()
