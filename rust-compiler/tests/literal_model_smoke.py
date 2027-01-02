"""Native model/tactic execution with no Python executable on the child's PATH.

The differential suite separately invokes the actual Python oracle. Here the
connected programs and key scalar/datatype outcomes have fixed expectations
characterised against that oracle; no leaf success is treated as a proof.
"""

import argparse
import json
import os
from pathlib import Path
import subprocess

from literal_models_differential import corpus, connected_corpus


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--probe", required=True, type=Path)
    args = parser.parse_args()
    direct, connected = list(corpus()), list(connected_corpus())
    p = subprocess.run(
        [str(args.probe.resolve())],
        input="".join(json.dumps(r) + "\n" for r in direct + connected),
        capture_output=True,
        encoding="utf-8",
        env={**os.environ, "PATH": "/nonexistent"},
        check=True,
        timeout=180,
    )
    results = [json.loads(line) for line in p.stdout.splitlines()]
    assert len(results) == len(direct) + len(connected)
    for i in range(7):
        assert results[i]["models"] == [], results[i]

    def value(index, row=0, column=0):
        return results[index]["models"][row][column][1]["node"]["literal"]["value"]

    assert value(7) == "37" and value(8) == str(-(10**80))
    assert results[9]["models"] == []
    assert value(10) is True and value(11) is False
    assert value(13) == "olá😀" and value(15) == "A"
    assert value(24) == 1 and value(25) == (1 << 63) | 1
    assert value(27) == 13832419907699948493 and value(28) == 4609047870845172685
    assert value(31) == 2 and value(32) == (1 << 63)
    # Check all registry-backed scalar tuples independently of exact source
    # fresh names. A contradictory List constructor cannot yield a witness.
    adt = [
        r
        for req, r in zip(direct, results[: len(direct)], strict=True)
        if req["request"]["kind"] == "literal_models" and req["request"].get("registry")
    ]
    assert [len(r["models"]) for r in adt] == [1, 1, 1, 0, 0, 1, 1, 1, 0, 1, 0, 1, 0], adt
    assert [[item[1]["node"]["literal"]["value"] for item in r["models"][0]] for r in adt if r["models"]] == [
        ["0", "1"],
        ["7", "1"],
        ["-9", "1"],
        ["7", True],
        ["1"],
        ["0", "1"],
        ["1", "2"],
        ["2", "3"],
    ]
    codes = [
        r["feasible"]
        for q, r in zip(direct, results[: len(direct)], strict=True)
        if q["request"]["kind"] == "literal_feasible"
    ]
    assert codes == [True, False, False, True, True, False, True], codes
    final = [r["result"].get("accepted", False) for r in results[len(direct) :]]
    assert final == [True, False, False, True, True, False, True, True], final
    for r in results[len(direct) :]:
        out = r["result"]
        if out.get("accepted"):
            assert not out["deferred"] and not out["remaining_holes"] and not out["diagnostics"]
        else:
            assert out["error"] == "IncompleteTheoremError", out
    print(f"Native typed literal smoke: {len(direct)} direct queries and {len(connected)} connected source programs")


if __name__ == "__main__":
    main()
