"""Generate native program-grammar tables and tree-building metadata.

Uses the frozen reference grammar and contextual postlexer configuration.
Runtime parsing uses only the checked-in tables.
"""

import argparse
import hashlib
import json
from pathlib import Path
import sys
import unicodedata

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
sys.path.insert(0, str(Path(__file__).parent))

from aeon.sugar.parser import _get_cached_parser  # noqa: E402
from aeon.errors.syntax import grammar_expectations  # noqa: E402
from generate_core_tables import export_parser  # noqa: E402

TARGET = ROOT / "rust-compiler/src/generated/surface_tables.json"


def ranges(predicate):
    # CPython 3.12's Unicode 15 classification, including format, private-use
    # and unassigned characters. Store disjoint intervals instead of running
    # the Python runtime during lexing or diagnostics.
    result = []
    for n in range(0x110000):
        if predicate(chr(n)):
            if result and result[-1][1] == n - 1:
                result[-1][1] = n
            else:
                result.append([n, n])
    return result


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--check", action="store_true")
    args = cli.parse_args()
    if unicodedata.unidata_version != "15.0.0":
        raise ValueError("Use the frozen Python 3.12 Unicode reference")
    for start in ("program", "expression", "type"):
        export(start, args.check)


def export(start, check):
    target = TARGET if start == "program" else TARGET.with_name(f"surface_{start}_tables.json")
    parser = _get_cached_parser(start)
    regex = sorted((x.name, x.pattern.value) for x in parser.terminals if x.pattern.type == "re")
    digest = hashlib.sha256(json.dumps(regex, ensure_ascii=False, separators=(",", ":")).encode()).hexdigest()
    if digest != "995f7f39eedd1a93804d06547619edbb099b76f85dd9a7a2c413cc07517e4198":
        raise ValueError(f"Surface scanner terminals changed: {digest}; update native scanner")
    tree_rules = [
        {
            "inline": bool(r.options.expand1 and not r.alias),
            "flatten": [i for i, el in enumerate(r.expansion) if not el.is_term and el.name.startswith("_")],
            "placeholders": list(r.options.empty_indices or []),
        }
        for r in parser.rules
    ]
    tables = export_parser(parser, start)
    result = (
        json.dumps(
            {
                "table": tables,
                "tree_rules": tree_rules,
                "diagnostic_groups": [[sorted(starters), label] for starters, label in grammar_expectations(parser)],
                **(
                    {
                        "nonprintable": ranges(lambda c: not c.isprintable()),
                        "word": ranges(lambda c: c.isalnum() or c == "_"),
                    }
                    if start == "program"
                    else {}
                ),
            },
            ensure_ascii=False,
            separators=(",", ":"),
        )
        + "\n"
    )
    if check:
        if target.read_text(encoding="utf-8") != result:
            raise SystemExit(f"surface {start} tables are stale")
    else:
        target.write_text(result, encoding="utf-8")


if __name__ == "__main__":
    main()
