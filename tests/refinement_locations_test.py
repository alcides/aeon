"""Inferred refinements blame the user's argument instead of an import."""

import asyncio
import io
import subprocess
import sys
import os

import pytest
from hypothesis import given, settings, strategies as st

from aeon.core.liquid import LiquidApp, LiquidLiteralBool, LiquidLiteralInt, LiquidVar
from aeon.core.types import LiquidHornApplication, t_int
from aeon.facade.driver import AeonConfig, AeonDriver
from aeon.lsp.aeon_adapter import _parse
from aeon.synthesis.uis.api import SilentSynthesisUI
from aeon.utils.location import FileLocation
from aeon.utils.location import SynthesizedLocation
from aeon.utils.name import Name
from aeon.verification.horn import apply_constraint, mk_arg, split, flat
from aeon.verification.vcs import Conjunction, Implication, LiquidConstraint
from aeon.verification.trace import goal_location
from aeon.verification.helpers import (
    conjunctive_normal_form,
    prepare_vc_for_display,
    simplify_constraint_fixpoint,
    split_and_in_conclusion,
    split_or_in_conclusion,
    substitution_in_constraint,
)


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


@settings(max_examples=40, deadline=None)
@given(
    depth=st.integers(0, 6),
    line=st.integers(1, 200),
    column=st.integers(1, 80),
    synthetic=st.booleans(),
    constant=st.booleans(),
)
def test_obligation_origin_survives_the_transformation_pipeline(depth, line, column, synthetic, constant):
    caller = FileLocation("arbitrary-user-file.ae", (line, column), (line, column + 1))
    imported = FileLocation("unrelated-library.ae", (1, 1), (1, 9))
    variable = Name("user_argument", 987)
    predicate = LiquidApp(
        Name(">", 0), [LiquidLiteralInt(-1) if constant else LiquidVar(variable), LiquidLiteralInt(0)]
    )
    constraint = Implication(
        variable,
        t_int,
        LiquidLiteralBool(True),
        LiquidConstraint(predicate, SynthesizedLocation("inference") if synthetic else caller),
        caller,
    )
    for level in range(depth):
        constraint = Implication(Name("irrelevant", level), t_int, LiquidLiteralBool(True), constraint, imported)
    variants = [
        apply_constraint({}, constraint),
        substitution_in_constraint(constraint, LiquidLiteralInt(17), Name("unused", 0)),
        simplify_constraint_fixpoint(constraint),
        prepare_vc_for_display(constraint),
        *split(constraint),
        *flat(constraint),
        *conjunctive_normal_form(constraint),
        *split_and_in_conclusion(constraint),
        *split_or_in_conclusion(constraint),
    ]
    assert all(goal_location(result) == caller for result in variants)


@pytest.mark.parametrize(
    "source, expression",
    [
        ("def require (n:{v:Int | v > 9}):Int := n;\ndef wrong:Int := require 4;", "4"),
        ("def wrong (input:Int):{v:Int | v > input} := input;", "input"),
        ("def wrong (input:Int):{v:Int | v > input} := if input > 0 then input else input + 1;", "input"),
        (
            "def use (f:(x:Int) -> Int):Int := f 0;\ndef positive (n:{v:Int | v > 0}):Int := n;\ndef wrong:Int := use positive;",
            "positive",
        ),
    ],
)
def test_user_defined_contracts_point_at_the_failing_expression(source, expression):
    from aeon.errors import LiquidTypeCheckingFailedRelation

    source = "\n\n" + source
    driver = AeonDriver(AeonConfig("enumerative", SilentSynthesisUI(), 0, no_main=True))
    failures = list(driver.parse(filename="renamed-file.ae", aeon_code=source))
    assert failures
    for failure in failures:
        assert isinstance(failure, LiquidTypeCheckingFailedRelation)
        assert failure.position().file == "renamed-file.ae"
        assert failure.source_excerpt == expression
        assert failure.position().start[0] >= 3


def test_imported_failure_uses_the_imported_source_even_when_checked_from_main(tmp_path):
    imported = tmp_path / "BrokenContract.ae"
    imported.write_text("def bad (x:Int):{v:Int | v > x} := x;")
    main = tmp_path / "main.ae"
    main.write_text("import BrokenContract;\ndef main (_:Int):Int := BrokenContract.bad 3;")
    result = subprocess.run(
        [sys.executable, "-m", "aeon", "--check", str(main)],
        text=True,
        capture_output=True,
        env={**os.environ, "AEONPATH": str(tmp_path)},
    )
    assert result.returncode == 13
    assert f"{imported}:1:" in result.stdout
    assert "Required while checking `x`." in result.stdout


def test_datatype_relation_failure_retains_the_checked_value_span():
    from tests.datatype_relations_test import DUO
    from aeon.errors import LiquidTypeCheckingFailedRelation

    source = (
        DUO
        + "\ndef strengthen (value:(Duo Int){|fun x => fun y => x <= y|}):(Duo Int){|fun x => fun y => x < y|} := value;"
    )
    driver = AeonDriver(AeonConfig("enumerative", SilentSynthesisUI(), 0, no_main=True))
    failures = list(driver.parse(filename="relations.ae", aeon_code=source))
    assert failures
    for failure in failures:
        assert isinstance(failure, LiquidTypeCheckingFailedRelation)
        assert failure.position().file == "relations.ae"
        assert failure.source_excerpt == "value"


def test_goal_location_reaches_through_type_declarations():
    from aeon.verification.vcs import TypeVarDeclaration
    from aeon.verification.trace import conjuncts

    loc = FileLocation("polymorphic.ae", (9, 3), (9, 8))
    goal = LiquidConstraint(LiquidLiteralBool(False), loc)
    wrapped = TypeVarDeclaration(Name("type_parameter", 1), Conjunction(goal, goal))
    assert goal_location(wrapped) == loc
    assert all(goal_location(part) == loc for part in conjuncts(wrapped))
