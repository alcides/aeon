"""Native partial-state and multi-step tactic smoke, Python absent on PATH.

Expected outcomes independently observed from the actual source tactics.
Full differential tests compare exact terms, names, locations, and judgments.
"""

import argparse
import json
import os
from pathlib import Path
import subprocess

from tactic_state_differential import corpus, connected_corpus


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--probe", required=True, type=Path)
    args = parser.parse_args()
    direct = list(corpus())
    connected = list(connected_corpus())
    result = subprocess.run(
        [str(args.probe.resolve())],
        input="".join(json.dumps(r) + "\n" for r in direct + connected),
        capture_output=True,
        encoding="utf-8",
        env={**os.environ, "PATH": "/nonexistent"},
        check=True,
        timeout=180,
    )
    outcomes = [json.loads(line) for line in result.stdout.splitlines()]
    assert len(outcomes) == len(direct) + len(connected)
    plain = []
    for r in outcomes[: len(direct)]:
        if "error" in r:
            assert r["error"] == "AssertionError", r
            c = "E"
        elif "judgments" in r:
            c = str(len(r["judgments"]))
        elif "term" in r:
            c = "T"
        elif "state" in r:
            c = "S" if r["state"] else "-"
        elif "candidate" in r:
            c = "C" if r["candidate"] else "-"
        elif "feasible" in r:
            c = "Y" if r["feasible"] else "N"
        else:
            raise AssertionError(r)
        plain.append(c)
    assert "".join(plain) == (
        "111111111122222211001111EEEEEEEE"  # refined/unrefined judgments
        "TTTTTTTTTTTTEEYNYYNNYY"  # focal rewriting and QTT (including holes)
        "S-S-SSSSS-SSSS--SSS-SSS-S-S-SSSSSSSSS-S-S"  # real transitions incl surrounding guard
        "CCC-CCC-C-----CCC-C"  # complete tactics
    ), "".join(plain)
    # Different tactics in the two branches: _else is chosen first by name,
    # regardless of its later allocated identifier.
    candidate = outcomes[103]["candidate"]["node"]
    assert candidate["tag"] == "if"
    assert candidate["otherwise"]["node"]["expr"]["node"]["name"]["text"] == "y"
    assert candidate["then"]["node"]["expr"]["node"]["tag"] == "application"

    # Repeated use of the same source component library in the same context
    # retains the actual implicit predicate identity in both branches.
    def implicit_ids(obj):
        if isinstance(obj, dict):
            if obj.get("tag") == "implicit_refinement_hole":
                return [obj["name"]["id"]]
            return [n for value in obj.values() for n in implicit_ids(value)]
        if isinstance(obj, list):
            return [n for value in obj for n in implicit_ids(value)]
        return []

    ids = implicit_ids(outcomes[110]["candidate"])
    assert len(ids) == 2 and ids[0] == ids[1], ids
    codes = []
    for entry in outcomes[len(direct) :]:
        r = entry["result"]
        if r["stage"] == "checked_core":
            assert not r["deferred"] and not r["remaining_holes"]
            assert r["accepted"] == (not r["diagnostics"])
            codes.append(
                ",".join(d.get("error", d.get("ownership", {}).get("detail", {}).get("kind")) for d in r["diagnostics"])
                or "ok"
            )
        else:
            codes.append(r["error"])
    incomplete = "IncompleteTheoremError"
    assert codes == [
        "ok",
        incomplete,
        incomplete,
        "ok",
        incomplete,
        incomplete,
        incomplete,
        "ok",
        incomplete,
        incomplete,
        "ok",
        "erased",
        "ok",
    ], codes
    print(
        f"Native tactic-state smoke: {len(direct)} direct state/script requests and {len(connected)} connected source programs"
    )


if __name__ == "__main__":
    main()
