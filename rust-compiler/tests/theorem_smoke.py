"""Proof-completion smoke. Native process runs with no Python on PATH.

Expected outcomes were independently observed from frozen Python modules.
The differential suite separately checks exact diagnostic spans, ownership
payloads, and typed lexical judgments/candidate identities.
"""

import argparse
import json
import os
from pathlib import Path
import subprocess

from theorem_completion_differential import corpus, direct_corpus


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--probe", required=True, type=Path)
    args = parser.parse_args()
    sources = list(corpus())
    direct = list(direct_corpus())
    result = subprocess.run(
        [str(args.probe.resolve())],
        input="".join(json.dumps(r) + "\n" for r in sources + direct),
        capture_output=True,
        encoding="utf-8",
        env={**os.environ, "PATH": "/nonexistent"},
        check=True,
        timeout=180,
    )
    outcomes = [json.loads(line) for line in result.stdout.splitlines()]
    assert len(outcomes) == len(sources) + len(direct)
    checked = [r["result"] for r in outcomes[: len(sources)]]

    def code(d):
        return d.get("error", d.get("ownership", {}).get("detail", {}).get("kind"))

    plain = []
    for r in checked:
        if r.get("stage") == "checked_core":
            assert not r["deferred"] and r["accepted"] == (not r["diagnostics"]), r
            plain.append(",".join(code(d) for d in r["diagnostics"]) or "ok")
        else:
            plain.append(
                r.get("error")
                or code(r.get("diagnostic", {}))
                or r.get("semantic", {}).get("category")
                or r["syntax"]["error"]["category"]
            )
    ref = "LiquidTypeCheckingFailedRelation"
    incomplete = "IncompleteTheoremError"
    proof = "ProofElaborationError"
    assert plain == [
        "ok",
        ref,
        ref,
        ref,
        ref,
        "ok",
        "ok",
        proof,
        proof,
        f"{ref},{ref}",
        "ok",
        incomplete,
        incomplete,
        "ok",
        incomplete,
        proof,
        "ok",
        incomplete,
        incomplete,
        incomplete,
        "CoreVariableNotInContext",
        "ok",
        incomplete,
        incomplete,
        incomplete,
        "ok",
        incomplete,
        "ok",
        "ok",
        incomplete,
        "UnexpectedToken",
        "ok",
        "ok",
        "erased",
        "ok",
        "unused",
        "ok",
        ref,
        incomplete,
        "ok",
        "ok",
        ref,
        incomplete,
        "RefinementExecutionHoleError",
        "RefinementExecutionHoleError",
        "RefinementExecutionHoleError",
    ], plain
    assert checked[25]["remaining_holes"] == ["pending"]
    assert all(not r.get("remaining_holes") for i, r in enumerate(checked) if i != 25)
    # Actual source prelude contexts, bidirectional vs forward-only subtype:
    # stronger x is rejected by assumption but chosen by apply?, and when
    # a matching y is present assumption chooses y instead.
    last = outcomes[-14:]

    def selected(r):
        return None if r["candidate"] is None else r["candidate"]["node"]["name"]["text"]

    assert list(map(selected, last)) == ["x", "x", "x", "x", None, "x", "y", "x", None, None, None, "x", "y", "y"], last
    print(f"Native theorem smoke: {len(sources)} connected source programs, {len(direct)} direct hole/tactic requests")


if __name__ == "__main__":
    main()
