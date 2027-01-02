"""Actual source recursive hypotheses, guard vocabulary and IFAB without native Python PATH."""

import argparse
from collections import Counter
import json
import os
from pathlib import Path
import subprocess
from loguru import logger

import search_recursive_differential as recursive
import search_guards_differential as guards
import search_weakest_differential as weakest
import search_abduction_differential as abduction


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--probe", required=True, type=Path)
    args = parser.parse_args()
    logger.disable("aeon")
    counts = Counter()
    for fixture in (recursive, guards, weakest, abduction):
        requests = list(fixture.corpus())
        p = subprocess.run(
            [str(args.probe.resolve())],
            input="".join(json.dumps(q) + "\n" for q in requests),
            text=True,
            capture_output=True,
            env={**os.environ, "PATH": "/nonexistent"},
            timeout=180,
            check=True,
        )
        lines = p.stdout.splitlines()
        assert len(lines) == len(requests)
        details = Counter()
        for q, line in zip(requests, lines, strict=True):
            actual = json.loads(line)
            expected = fixture.oracle(q)
            assert fixture.normalize(actual) == expected, (q, actual, expected)
            kind = q["request"]["kind"]
            details[kind] += 1
            if "folds" in actual:
                details["actual_folds"] += len(actual["folds"])
            if "error" in actual:
                details["explicit_error"] += 1
            if "sites" in actual:
                details["sites"] += len(actual["sites"])
                for site in actual["sites"]:
                    if "report" in site:
                        details["source_" + site["report"]["outcome"]["status"]] += 1
                        details.update(step["selection"]["family"] for step in site["report"]["steps"])
            if "walk" in actual and actual["walk"].get("selected"):
                details[actual["walk"]["selected"]["family"]] += 1
            if "terms" in actual:
                for key in ("terms", "pairs", "triples", "quads", "realized", "compiled"):
                    details[key] += sum(x is not None for x in actual[key])
            if "vocabulary" in actual:
                details["vocabulary"] += len(actual["vocabulary"])
                details["condition"] += len(actual["condition"])
            if "solutions" in actual:
                details["assignments"] += len(actual["solutions"]["assignments"])
                details["weakest_" + actual["solutions"]["status"]] += 1
                details["unsat_cores"] += actual["stats"]["unsat_cores"]
                details["solver_queries"] += actual["stats"]["solver_queries"]
            if "abduction" in actual:
                result = actual["abduction"]
                details["abduction_" + result["status"]] += 1
                details["guards"] += len(result["guards"])
                details["conditions"] += len(result["conditions"])
            if "branches" in actual:
                details["actual_branches"] += len(actual["branches"])
        counts[fixture.__name__] += len(requests)
        print(f"{fixture.__name__}: {len(requests)} comparisons, {dict(details)}; zero mismatches", flush=True)
    print(f"Native source recursion and abduction: {sum(counts.values())} comparisons; zero mismatches")


if __name__ == "__main__":
    main()
