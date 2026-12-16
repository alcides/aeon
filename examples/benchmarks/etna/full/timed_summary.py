"""Summarize timed input runs, pooling the three seeds within each domain."""

import argparse
from collections import Counter
import csv
import json
from pathlib import Path

from .timed import METHODS, DOMAINS


def freeze(v):
    return tuple(map(freeze, v)) if isinstance(v, list) else v


def tree_stats(tree, redblack, lo=None, hi=None, parent_red=False):
    """Independently verify ordering and colours and compute the shape."""
    if tree == ("Tree_empty",):
        return ".", 0, 0, 0
    key = tree[1]
    if tree[0] != "Tree_node" or (lo is not None and key <= lo) or (hi is not None and key >= hi):
        raise ValueError(tree)
    black = not redblack or tree[3]
    if not black and (parent_red or (lo is None and hi is None)):
        raise ValueError(tree)
    a, n, h, x = tree_stats(tree[-2], redblack, lo, key, not black)
    b, m, k, y = tree_stats(tree[-1], redblack, key, hi, not black)
    if redblack and x != y:
        raise ValueError(tree)
    return f"({a}{b})", 1 + n + m, 1 + max(h, k), x + black


def structure(v):
    return (v[0], *(structure(c) for c in v[1:] if isinstance(c, tuple)))


def summarize(workload, runs):
    values = Counter()
    restarts = 0
    for run in runs:
        for event in run["events"]:
            if not 0 <= event["at"] <= run["budget"]:
                raise ValueError("event outside the time budget")
            if "value" in event:
                values[freeze(event["value"])] += 1
            else:
                restarts += 1
    count = values.total()
    row = dict(
        seconds=sum(r["budget"] for r in runs),
        generated=count,
        distinct=len(values),
        repeats=count - len(values),
        restarts=restarts,
        patterns=0,
        empty="",
        max_nodes="",
        max_height="",
    )
    if workload in ("bst", "rbt"):
        trees = [tree_stats(v, workload == "rbt") for v in values]
        row.update(
            patterns=len({t[0] for t in trees}),
            empty=values[("Tree_empty",)],
            max_nodes=max((t[1] for t in trees), default=0),
            max_height=max((t[2] for t in trees), default=0),
        )
    elif workload == "ifc":
        if any(
            v[0] != "Variation_pair" or len(v) != 9 or v[-1] == v[-2] or not all(0 <= x < 4 for x in v[1:7])
            for v in values
        ):
            raise ValueError("invalid variation")
        row.update(patterns=len({v[1:7] for v in values}))
    else:
        row.update(patterns=len({structure(v) for v in values}))
    return row


def results(runs):
    expected = {(m, d, s) for m in METHODS for d in DOMAINS for s in range(3)}
    if len(runs) != len(expected) or {(r["method"], r["domain"], r["seed"]) for r in runs} != expected:
        raise ValueError("incomplete or duplicated jobs")
    for method in METHODS:
        for workload in dict.fromkeys(d.partition(".")[0] for d in DOMAINS):
            group = [r for r in runs if r["method"] == method and r["domain"].partition(".")[0] == workload]
            yield dict(method=method, workload=workload, **summarize(workload, group))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", type=Path)
    opts = parser.parse_args()
    rows = list(results([json.loads(line) for line in opts.input.read_text().splitlines()]))
    with opts.input.with_suffix(".csv").open("w", newline="") as stream:
        writer = csv.DictWriter(stream, fieldnames=list(rows[0]))
        writer.writeheader()
        writer.writerows(rows)


if __name__ == "__main__":
    main()
