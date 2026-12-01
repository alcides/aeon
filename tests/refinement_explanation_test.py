"""Failed contracts keep the comparison and supplied values visible."""

import asyncio
import io
import subprocess
import sys

import pytest

from aeon.core.liquid import LiquidLiteralBool
from aeon.core.bind import bind_lq
from aeon.core.types import t_int
from aeon.errors import LiquidTypeCheckingFailedRelation
from aeon.facade.driver import AeonConfig, AeonDriver
from aeon.lsp.aeon_adapter import _parse
from aeon.synthesis.uis.api import SilentSynthesisUI
from aeon.utils.name import Name
from aeon.verification.helpers import constraint_goal, parse_liquid, prepare_vc_for_display
from aeon.verification.vcs import Implication, LiquidConstraint


def _driver():
    return AeonDriver(AeonConfig("enumerative", SilentSynthesisUI(), 0, no_main=True))


@pytest.mark.parametrize(
    "source, comparison",
    [
        (
            "def divide (n:Int) (d:{v:Int | v != 0}):Int := n / d;\ndef main (_:Int):Int := divide 12 0;",
            "(0 != 0)",
        ),
        (
            "def index (i:{v:Int | 0 <= v && v < 12}):Int := i;\ndef main (_:Int):Int := index 12;",
            "(12 < 12)",
        ),
        (
            "def split (f:{v:Float | 0.0 < v && v < 1.0}):Float := f;\ndef main (_:Int):Float := split 1.0;",
            "(1.0 < 1.0)",
        ),
    ],
    ids=["zero-divisor", "index-upper-bound", "fraction-upper-bound"],
)
def test_invalid_values_retain_the_failed_comparison(source, comparison):
    errors = list(_driver().parse(filename="contract.ae", aeon_code=source))
    failures = [error for error in errors if isinstance(error, LiquidTypeCheckingFailedRelation)]
    assert len(failures) == 1, errors
    error = failures[0]
    assert str(error.failed_predicate()) == comparison
    assert comparison in error.assumptions()
    assert str(error.diagnostic().predicate) == comparison
    assert "This condition is false for these values." in str(error)
    assert "Failed to prove `false`" not in str(error)


def test_display_option_does_not_change_solver_simplification_or_input():
    name = Name("x", 0)
    constraint = Implication(
        name,
        t_int,
        bind_lq(parse_liquid("x == 0"), [("x", name)]),
        LiquidConstraint(bind_lq(parse_liquid("x != 0"), [("x", name)])),
    )
    original = repr(constraint)
    assert constraint_goal(prepare_vc_for_display(constraint)) == LiquidLiteralBool(False)
    assert str(constraint_goal(prepare_vc_for_display(constraint, preserve_goal=True))) == "(0 != 0)"
    assert repr(constraint) == original


def test_cli_explains_the_existing_divide_by_zero_example():
    result = subprocess.run(
        [sys.executable, "-m", "aeon", "--check", "examples/liquidhaskell/negative/divide_zero.ae"],
        text=True,
        capture_output=True,
    )
    assert result.returncode == 13
    assert "(0 != 0)" in result.stdout
    assert "false for these values" in result.stdout
    assert "Failed to prove `false`" not in result.stdout


def test_lsp_explains_the_failed_condition_too():
    source = "def nonzero (x:{v:Int | v != 0}):Int := x;\ndef invalid:Int := nonzero 0;"
    result = asyncio.run(_parse(io.StringIO(source), _driver(), "file:///contract.ae"))
    assert len(result.diagnostics) == 1
    assert "(0 != 0)" in result.diagnostics[0].message
    assert "false for these values" in result.diagnostics[0].message
