"""Failed contracts keep the comparison and supplied values visible."""

import asyncio
import io
import subprocess
import sys

import pytest
from hypothesis import given, settings, strategies as st

from aeon.core.liquid import LiquidLiteralBool, LiquidLiteralInt, LiquidApp, LiquidVar
from aeon.core.bind import bind_lq
from aeon.core.types import t_int, t_bool
from aeon.errors import LiquidTypeCheckingFailedRelation
from aeon.facade.driver import AeonConfig, AeonDriver
from aeon.lsp.aeon_adapter import _parse
from aeon.synthesis.uis.api import SilentSynthesisUI
from aeon.utils.name import Name
from aeon.verification.helpers import constraint_goal, parse_liquid, prepare_vc_for_display
from aeon.verification.vcs import Implication, LiquidConstraint
from aeon.typechecking.typeinfer import constraint_to_parts
from aeon.verification.smt import smt_valid, model_for_invalid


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


@settings(max_examples=60, deadline=None)
@given(st.integers(-1000, 1000), st.integers(-1000, 1000), st.sampled_from(["==", "!=", "<", "<=", ">", ">="]))
def test_arbitrary_comparisons_keep_their_operator_values_and_validity(value, limit, operator):
    name = Name("renamed_argument", 987)
    comparison = LiquidApp(Name(operator, 0), [LiquidVar(name), LiquidLiteralInt(limit)])
    constraint = Implication(
        name, t_int, LiquidApp(Name("==", 0), [LiquidVar(name), LiquidLiteralInt(value)]), LiquidConstraint(comparison)
    )
    displayed = prepare_vc_for_display(constraint, preserve_goal=True)
    assert constraint_goal(displayed) == LiquidApp(
        Name(operator, 0), [LiquidLiteralInt(value), LiquidLiteralInt(limit)]
    )
    assert smt_valid(displayed) == smt_valid(constraint)
    assert constraint_goal(constraint) == comparison


def test_disjunction_is_one_requirement_and_its_witness_breaks_all_alternatives():
    name = Name("argument", 0)
    goal = bind_lq(parse_liquid("argument < 0 || argument > 10"), [("argument", name)])
    constraint = Implication(name, t_int, LiquidLiteralBool(True), LiquidConstraint(goal))
    parts = list(constraint_to_parts(constraint))
    assert len(parts) == 1
    assert constraint_goal(parts[0][0]) == goal
    witness = dict(model_for_invalid(parts[0][0]))
    assert 0 <= int(witness["argument"]) <= 10


@pytest.mark.parametrize("value", [-3, 5, 15])
def test_disjunctive_contract_accepts_either_alternative_and_reports_both_on_failure(value):
    source = f"def outside (x:{{v:Int | v < 0 || v > 10}}):Int := x; def test:Int := outside ({value});"
    failures = list(_driver().parse(filename="alternatives.ae", aeon_code=source))
    if value == 5:
        assert len(failures) == 1
        assert "((5 < 0) || (5 > 10))" in str(failures[0])
    else:
        assert not failures


def test_editor_proof_obligations_keep_the_condition_even_when_it_is_constant():
    from aeon.lsp.verification import proof_obligations
    from aeon.verification.trace import VerificationResult
    from aeon.utils.location import FileLocation

    goal = LiquidConstraint(parse_liquid("(7 < 2) || (7 > 20)"), FileLocation("contract.ae", (1, 1), (1, 8)))
    evidence = proof_obligations([VerificationResult(goal, "invalid")])
    assert len(evidence) == 1
    assert "((7 < 2) || (7 > 20))" in evidence[0]["obligation"]


def test_symbolic_return_contract_keeps_assumptions_and_a_falsifying_witness():
    source = "def shift (input:{v:Int | v >= 4}):{r:Int | r >= input + 3} := input + 2;"
    (failure,) = _driver().parse(filename="result.ae", aeon_code=source)
    assert isinstance(failure, LiquidTypeCheckingFailedRelation)
    assert "input" in failure.assumptions()
    assert failure.counterexample() is not None
    assert not smt_valid(failure.vc)


@settings(max_examples=20, deadline=None)
@given(value=st.booleans(), binder=st.integers(1, 10000))
def test_boolean_predicates_keep_the_requirement_and_its_binding(value, binder):
    name = Name("condition", binder)
    constraint = Implication(
        name,
        t_bool,
        LiquidApp(Name("==", 0), [LiquidVar(name), LiquidLiteralBool(value)]),
        LiquidConstraint(LiquidVar(name)),
    )
    displayed = prepare_vc_for_display(constraint, preserve_goal=True)
    assert constraint_goal(displayed) == LiquidVar(name)
    assert smt_valid(displayed) == value


@pytest.mark.parametrize(
    "source",
    [
        "def need (b:{v:Bool | v}):Bool := b; def wrong:Bool := need false;",
        'def need (s:{v:String | v = "ready"}):String := s; def wrong:String := need "busy";',
        "def measure:(n:Int)->Int := uninterpreted; def wrong (n:Int):{v:Int | measure v > 0} := n;",
    ],
)
def test_non_numeric_requirements_are_not_replaced_by_a_bare_false(source):
    failures = list(_driver().parse(filename="non-numeric.ae", aeon_code=source))
    assert failures
    for failure in failures:
        assert isinstance(failure, LiquidTypeCheckingFailedRelation)
        assert failure.failed_predicate() != LiquidLiteralBool(False)
        assert "Failed to prove `false`" not in str(failure)
