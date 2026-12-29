"""Native source-unit compilation and real linking from actual files.

The frozen expectations are characterised using the separate actual source
oracle. This checks native execution with Python absent from child PATH.
"""

import argparse
import json
import os
from pathlib import Path
import subprocess

from compilation_differential import corpus, link_corpus, request, oracle


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--probe", required=True, type=Path)
    args = parser.parse_args()
    comp = list(corpus())
    link = list(link_corpus())
    # Intentional conservative boundary: the source theorem-library
    # compiler skips a dependency's unchecked exported Rec body. Do not
    # turn a known invalid provider into a native proof.
    gate = request(
        {"A.ae": "def bad:{v:Int | v=1}:=0;", "B.ae": "import A; theorem bogus:A.bad=1:=by smt;"},
        path="B.ae",
        library=True,
    )
    r = subprocess.run(
        [str(args.probe.resolve())],
        input="".join(json.dumps(q) + "\n" for q in comp + link + [gate]),
        capture_output=True,
        encoding="utf-8",
        env={**os.environ, "PATH": "/nonexistent"},
        check=True,
        timeout=240,
    )
    out = [json.loads(line) for line in r.stdout.splitlines()]
    assert len(out) == len(comp) + len(link) + 1
    codes = "".join("Q" if "results" in a else "Y" if a["accepted"] else "N" for a in out[: len(comp)])
    assert codes == "YYYYYYYYNNYYYYYYYYYYYYYYYNYYYNYNNNNNNYYYYYYQQYYNNYNNNYYYYYYYYYYYNYN", codes
    # Explicitly test real linked payloads and topological order, not
    # just compile acceptance. Source interface preserves lexical names.
    assert out[15]["runtime"]["result"]["value"] == {"tag": "float", "value": 4614256656552045848}
    for i in range(16, 22):
        assert out[i]["runtime"]["result"]["value"] == {"tag": "int", "value": "42"}
        assert out[i]["spine"] == out[i]["linked_spine"]  # main not grafted twice
    for i in (38, 39, 40):
        assert out[i]["runtime"]["result"]["value"] == {"tag": "int", "value": "43"}
        assert out[i]["linked_spine"].count("Shared_twice") == 1
        assert out[i]["dependency_order"][0] == "Shared"
    for i in (43, 44):
        assert [x["accepted"] for x in out[i]["results"]] == [True, True, False, True]
    assert out[45]["runtime"]["result"]["value"] == {"tag": "int", "value": "3"}
    assert out[46]["holes"] == ["main"] and out[47]["errors"][0]["error"] == "IncompleteTheoremError"
    assert out[65]["accepted"] and out[66]["errors"][0]["error"] == "LiquidTypeCheckingFailedRelation"
    assert all(("term" in a or "entries" in a) for a in out[len(comp) : -1])
    assert not out[-1]["accepted"] and out[-1]["errors"][0]["error"] == "LiquidTypeCheckingFailedRelation"
    assert out[-1]["errors"][0]["loc"]["File"]["file"].endswith("/A.ae")
    # Characterize the known source difference explicitly; not counted
    # as a successful differential request or a source/native proof.
    assert oracle(gate)["accepted"]
    print(
        f"Native source-unit smoke: {len(comp)} compiler requests, {len(link)} raw link requests; separate unchecked-provider rejection gate"
    )


if __name__ == "__main__":
    main()
