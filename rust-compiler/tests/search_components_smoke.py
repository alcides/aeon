"""Actual source component library and productions, no Python in native PATH."""

import argparse
from collections import Counter
import json
import os
from pathlib import Path
import subprocess
from loguru import logger

import search_components_differential as fixture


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
        if q["request"]["kind"] == "search_library":
            statuses["libraries"] += 1
            statuses["functions"] += len(actual["library"]["functions"])
            statuses["values"] += len(actual["library"]["values"])
            statuses["bucket_queries"] += len(actual["queries"])
        elif q["request"]["kind"] == "search_source_constructors":
            statuses["source_sites"] += len(actual["sites"])
            for site in actual["sites"]:
                for key, values in site["expansions"].items():
                    statuses["source_" + key] += len(values)
        else:
            statuses["production_queries"] += 1
            for key, values in actual.items():
                statuses[key] += len(values)
    print(f"Native source grammar components: {len(requests)} comparisons, {dict(statuses)}; zero mismatches")


if __name__ == "__main__":
    main()
