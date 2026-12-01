"""Inferred refinements blame the user's argument instead of an import."""

import asyncio
import io
import subprocess
import sys

from aeon.core.liquid import LiquidApp, LiquidLiteralBool, LiquidLiteralInt, LiquidVar
from aeon.core.types import LiquidHornApplication, t_int
from aeon.facade.driver import AeonConfig, AeonDriver
from aeon.lsp.aeon_adapter import _parse
from aeon.synthesis.uis.api import SilentSynthesisUI
from aeon.utils.location import FileLocation
from aeon.utils.name import Name
from aeon.verification.horn import apply_constraint, mk_arg
from aeon.verification.vcs import Conjunction, Implication, LiquidConstraint


SOURCE = (
    "open Array;\n"
    "def callback (x:{v:Int | v > 0}):Int := 10 / x;\n"
    "def main (_:Int):Int := sum (map callback (mk_1 0));\n"
)


def test_horn_substitution_preserves_every_constraint_span():
    caller = FileLocation("caller.ae", (3, 34), (3, 42))
    imported = FileLocation("library.ae", (44, 1), (44, 10))
    other = FileLocation("caller.ae", (4, 1), (4, 10))
    name = Name("x", 1)
    hole = LiquidHornApplication(Name("k", 2), [(LiquidVar(name), t_int)])
    constraint = Implication(
        name,
        t_int,
        hole,
        Conjunction(LiquidConstraint(hole, caller), LiquidConstraint(LiquidLiteralBool(False), other), caller),
        imported,
    )
    predicate = LiquidApp(Name(">", 0), [LiquidVar(mk_arg(0)), LiquidLiteralInt(0)])
    expanded = apply_constraint({hole.name: [predicate]}, constraint)
    assert expanded.loc == imported
    assert expanded.seq.loc == caller
    assert expanded.seq.c1.loc == caller
    assert expanded.seq.c2.loc == other
    assert expanded.seq.c1.expr == LiquidApp(Name(">", 0), [LiquidVar(name), LiquidLiteralInt(0)])
    assert constraint.seq.c1.expr is hole


def test_cli_names_the_callback_and_points_at_the_call_site(tmp_path):
    path = tmp_path / "callback.ae"
    path.write_text(SOURCE)
    column = SOURCE.splitlines()[2].index("callback") + 1
    result = subprocess.run([sys.executable, "-m", "aeon", "--check", str(path)], text=True, capture_output=True)
    assert result.returncode == 13
    assert f"{path}:3:{column}:" in result.stdout
    assert "Required while checking `callback`." in result.stdout
    assert "Array.ae" not in result.stdout


def test_lsp_highlights_the_callback_argument():
    driver = AeonDriver(AeonConfig("enumerative", SilentSynthesisUI(), 0))
    result = asyncio.run(_parse(io.StringIO(SOURCE), driver, "file:///callback.ae"))
    failures = [d for d in result.diagnostics if d.code == "refinement"]
    assert failures
    column = SOURCE.splitlines()[2].index("callback")
    for diagnostic in failures:
        assert diagnostic.range.start.line == diagnostic.range.end.line == 2
        assert diagnostic.range.start.character == column
        assert diagnostic.range.end.character == column + len("callback")
        assert "Required while checking `callback`." in diagnostic.message
