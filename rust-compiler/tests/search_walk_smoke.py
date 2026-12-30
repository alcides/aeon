"""Actual source lazy walk differentials without Python in the native PATH."""

import argparse
from collections import Counter
import json
import os
from pathlib import Path
import subprocess
from loguru import logger

import search_walk_differential as fixture


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--probe", required=True, type=Path)
    args = parser.parse_args()
    logger.disable("aeon")
    requests = list(fixture.corpus()) + list(fixture.eager_corpus())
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
    counts, families = Counter(), Counter()
    for q, line in zip(requests, lines, strict=True):
        actual = json.loads(line)
        expected = fixture.oracle(q)
        assert fixture.normalize(actual) == expected, (q, actual, expected)
        if "terms" in actual:
            counts["leaf_queries"] += 1
            counts["leaf_completions"] += len(actual["terms"])
            continue
        if "sites" in actual:
            counts["source_sites"] += len(actual["sites"])
            reports = [site["report"] for site in actual["sites"]]
        elif "report" in actual["walk"]:
            reports = [actual["walk"]["report"]]
        elif "reports" in actual["walk"]:
            reports = actual["walk"]["reports"]
        elif "options" in actual["walk"]:
            counts["eager_expansion_lists"] += 1
            families.update(option["family"] for option in actual["walk"]["options"])
            continue
        else:
            counts["first_expansions"] += 1
            selection = actual["walk"]["selected"]
            families[selection["family"] if selection else "no_selection"] += 1
            continue
        for report in reports:
            counts[report["outcome"]["status"]] += 1
            counts["walk_steps"] += len(report["steps"])
            families.update(step["selection"]["family"] for step in report["steps"])
    print(
        f"Native source lazy/eager walks: {len(requests)} comparisons, {dict(counts)}, {dict(families)}; zero mismatches"
    )


if __name__ == "__main__":
    main()
