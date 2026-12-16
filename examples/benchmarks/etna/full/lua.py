"""SMT bindings for LuParser, using pinned Unicode intervals from Etna's Spec.

The inclusive ranges capture isUpper/isLower/underscore and the permitted
literal characters under GHC 9.14.1. Host Python versions have different
Unicode databases. Keep solver and runtime character checks in sync.
"""

from bisect import bisect_right
from contextlib import contextmanager
from functools import cache
import json
from pathlib import Path

import z3

from aeon.compilation.session import current_session
from aeon.synthesis.modules.tdsyn.constraints import eager_pruning
from aeon.verification.state import VerificationState

_TABLES = json.loads(Path(__file__).with_name("lua_unicode.json").read_text())
LETTERS = tuple(map(tuple, _TABLES["letters"]))
LITERAL = tuple(map(tuple, _TABLES["literal"]))
RESERVED = (
    "and",
    "break",
    "do",
    "else",
    "elseif",
    "end",
    "false",
    "for",
    "function",
    "goto",
    "if",
    "in",
    "local",
    "nil",
    "not",
    "or",
    "repeat",
    "return",
    "then",
    "true",
    "until",
    "while",
)


def member(c, ranges):
    n = ord(c)
    i = bisect_right(ranges, (n, 0x110000)) - 1
    return i >= 0 and n <= ranges[i][1]


def valid_name(s):
    return (
        bool(s)
        and member(s[0], LETTERS)
        and all("0" <= c <= "9" or member(c, LETTERS) for c in s[1:])
        and not any(word in s for word in RESERVED)
    )


def valid_literal(s):
    return all(member(c, LITERAL) for c in s)


@cache
def alphabet(ranges, digits=False):
    """Recognize a list of characters using the intervals computed by GHC."""
    s = z3.String("chars")
    code = z3.StrToCode(z3.SubString(s, 0, 1))
    valid = z3.Or(*(z3.And(a <= code, code <= b) for a, b in ranges))
    if digits:
        valid = z3.Or(z3.And(48 <= code, code <= 57), valid)
    check = z3.RecFunction(str(z3.FreshBool("alphabet")), z3.StringSort(), z3.BoolSort())
    z3.RecAddDefinition(check, s, z3.If(s == "", True, z3.And(valid, check(z3.SubString(s, 1, z3.Length(s))))))
    return check


@contextmanager
def refinements():
    name = alphabet(LETTERS, digits=True)
    string = alphabet(LITERAL)

    def identifier(s):
        return z3.And(
            s != "",
            z3.Not(z3.InRe(z3.SubString(s, 0, 1), z3.Range("0", "9"))),
            name(s),
            *(z3.Not(z3.Contains(s, w)) for w in RESERVED),
        )

    predicates = {"nameIsParsable": identifier, "doesNotContainQuotes": string}
    state = current_session().state(VerificationState)
    old = state.predicate_encodings
    state.predicate_encodings = {**old, **predicates}
    # Solve string constraints once per complete shape, avoiding repeated
    # Unicode queries for each partial constructor expansion.
    token = eager_pruning.set(False)
    try:
        yield
    finally:
        eager_pruning.reset(token)
        state.predicate_encodings = old


def syntax_binders(driver):
    """Keep the parser's intermediate results and helper functions out of input search."""
    from aeon.synthesis.pbt.runner import _collect_constructors

    return [
        b
        for b in _collect_constructors(driver.core, driver.constructor_names)
        if not b.name.name.startswith(("Parsed", "Operator_"))
    ]
