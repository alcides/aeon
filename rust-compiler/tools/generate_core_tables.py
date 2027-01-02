"""Export deterministic LALR tables from the frozen source grammar.

Development/CI generation only: the Rust parser contains and interprets these
static tables, and lexes, parses and builds the AST without Python. Lark's
parse run remains the independent differential oracle. Exporting the grammar
conflict resolution rather than guessing it avoids changing precedence or
contextual lexing in the migration. The format is internal, not an artifact API.
"""

import argparse
import json
import hashlib
from pathlib import Path
from collections import deque

from lark.parsers.lalr_analysis import Shift
from lark.lexer import UnlessCallback
from lark import Lark

ROOT = Path(__file__).resolve().parents[2]
GRAMMAR = ROOT / "aeon/core/aeon_core.lark"
TARGET = ROOT / "rust-compiler/src/generated/core_tables.json"


def export(start):
    p = Lark.open(GRAMMAR, parser="lalr", start=start)
    regex = sorted((x.name, x.pattern.value) for x in p.terminals if x.pattern.type == "re")
    actual = hashlib.sha256(json.dumps(regex, ensure_ascii=False, separators=(",", ":")).encode()).hexdigest()
    if actual != "e623c465336ab63c35e0e458d8478209897ca386ea1a131539db309b82c577eb":
        raise ValueError(f"Core regex terminals changed: {actual}; update native lexer first")
    return export_parser(p, start)


def export_parser(p, start):
    t = p.parser.parser._parse_table
    start_id, end_id = t.start_states[start], t.end_states[start]
    symbols = sorted(
        {str(s) for actions in t.states.values() for s in actions}
        | {r.origin.name for r in p.rules}
        | {x.name for x in p.terminals}
    )
    sym = {name: index for index, name in enumerate(symbols)}
    # Number states by deterministic traversal, not process/hash-dependent
    # Lark state IDs. Sorted edges also give canonical serialized action rows.
    states = {start_id: 0}
    q = deque([start_id])
    order = []
    while q:
        state = q.popleft()
        order.append(state)
        for _, (action, arg) in sorted(t.states[state].items()):
            if action is Shift and arg not in states:
                states[arg] = len(states)
                q.append(arg)
    rules = {r: i for i, r in enumerate(p.rules)}
    lexers = []
    lexer_indices = {}

    def lexer_id(lexer):
        scanner = lexer.scanner  # materializes the reference keyword callbacks
        scan = [sym[x.name] for x in scanner.terminals]
        unless = []
        for name, callback in sorted(lexer.callback.items()):
            if not isinstance(callback, UnlessCallback):
                raise ValueError(f"Unsupported contextual lexer callback: {name}")
            unless.extend((sym[name], sym[x.name]) for x in callback.scanner.terminals)
        record = [scan, unless]
        key = json.dumps(record, separators=(",", ":"))
        if key not in lexer_indices:
            lexer_indices[key] = len(lexers)
            lexers.append(record)
        return lexer_indices[key]

    contextual = getattr(p.parser.lexer, "lexer", p.parser.lexer)
    rows = []
    for state in order:
        actions = [
            [sym[s], states[arg] + 1 if action is Shift else -rules[arg] - 1]
            for s, (action, arg) in sorted(t.states[state].items())
        ]
        rows.append([lexer_id(contextual.lexers[state]), actions])
    root_id = lexer_id(contextual.root_lexer)
    return {
        "symbols": symbols,
        "literals": {str(sym[x.name]): x.pattern.value for x in p.terminals if x.pattern.type == "str"},
        "regex": {str(sym[x.name]): x.pattern.value for x in p.terminals if x.pattern.type == "re"},
        "ignored": sorted(sym[x] for x in p.ignore_tokens),
        "rules": [
            [
                sym[r.origin.name],
                r.alias or r.origin.name,
                len(r.expansion),
                [i for i, el in enumerate(r.expansion) if not getattr(el, "filter_out", False)],
            ]
            for r in p.rules
        ],
        "end": states[end_id],
        "root_lexer": root_id,
        "lexers": lexers,
        "states": rows,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="fail if checked-in tables differ from grammar")
    args = parser.parse_args()
    generated = (
        json.dumps(
            {"expression": export("expression"), "type": export("type")}, ensure_ascii=False, separators=(",", ":")
        )
        + "\n"
    )
    if args.check:
        if TARGET.read_text(encoding="utf-8") != generated:
            raise SystemExit("core grammar tables are stale; regenerate using the frozen uv.lock")
    else:
        TARGET.write_text(generated, encoding="utf-8")


if __name__ == "__main__":
    main()
