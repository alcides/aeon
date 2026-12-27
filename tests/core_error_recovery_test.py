"""Recover at top-level core definition boundaries, not within a broken body."""

import asyncio
import io
from pathlib import Path
import subprocess
import sys

from aeon.errors import LiquidTypeCheckingFailedRelation, UnreachablePatternError
from aeon.facade.driver import AeonConfig, AeonDriver
from aeon.lsp import aeon_adapter
from aeon.synthesis.uis.api import SilentSynthesisUI
from aeon.utils.location import FileLocation


# Elaboration accepts each definition; the contradiction in the match is
# detected during core checking, before the final SMT entailment pass.
SOURCE = """import List;
def a (l:{l:(List Int) | List.size l > 0}) : Int := match l with | nil => 0 | cons hd tl => 1;
def independent (x:Int) : {v:Int | v > 0} := x;
def b (l:{l:(List Int) | List.size l > 0}) : Int := match l with | nil => 0 | cons hd tl => 2;
def uses_a (l:{l:(List Int) | List.size l > 0}) : Int := a l;
def valid (x:Int) : {v:Int | v > x} := x + 1;
"""


def driver():
    return AeonDriver(AeonConfig("smt", SilentSynthesisUI(), 0, no_main=True, check_only=True))


def test_reports_core_and_refinement_errors_across_definitions(tmp_path: Path):
    errors = list(driver().parse(filename=str(tmp_path / "mixed.ae"), aeon_code=SOURCE))
    assert len(errors) == 3
    assert all(isinstance(error.position(), FileLocation) for error in errors)
    assert {(type(error), error.position().start[0]) for error in errors} == {
        (UnreachablePatternError, 2),
        (LiquidTypeCheckingFailedRelation, 3),
        (UnreachablePatternError, 4),
    }


def test_recovery_does_not_accept_program_even_when_remaining_definitions_check(tmp_path: Path):
    source = "\n".join(SOURCE.splitlines()[:2] + SOURCE.splitlines()[4:])
    errors = list(driver().parse(filename=str(tmp_path / "one-error.ae"), aeon_code=source))
    assert len(errors) == 1 and isinstance(errors[0], UnreachablePatternError)
    fixed = source.replace("match l with | nil => 0 | cons hd tl => 1", "List.size l")
    assert not list(driver().parse(filename=str(tmp_path / "fixed.ae"), aeon_code=fixed))


def test_cli_rejects_program_and_reports_errors_from_all_three_definitions(tmp_path: Path):
    path = tmp_path / "mixed.ae"
    path.write_text(SOURCE, encoding="utf-8")
    result = subprocess.run(
        [sys.executable, "-m", "aeon", "--check", "--no-main", str(path)],
        capture_output=True,
        text=True,
        timeout=30,
    )
    assert result.returncode != 0
    output = result.stdout + result.stderr
    for line in (2, 3, 4):
        assert f"{path}:{line}:" in output
    assert output.count("Unreachable pattern:") == 2


def test_lsp_recovers_diagnostics_without_publishing_partial_proof_evidence(tmp_path: Path):
    uri = (tmp_path / "mixed.ae").as_uri()
    aeon_adapter.clear_cache(uri)
    result = asyncio.run(aeon_adapter._parse(io.StringIO(SOURCE), driver(), uri))
    assert {d.range.start.line for d in result.diagnostics} == {1, 2, 3}
    # Recovery checks the valid last definition, but its result is not proof
    # evidence for the original, rejected program.
    assert not any(
        p["status"] == "valid" and p["range"] is not None and p["range"]["start"]["line"] == 5
        for p in aeon_adapter.get_proof_obligations(uri)
    )


def test_stops_at_first_core_error_inside_each_definition(tmp_path: Path):
    source = """import List;
def a (l:{l:(List Int) | List.size l > 0}) : Int :=
    let x := match l with | nil => 0 | cons hd tl => 1 in
    match l with | nil => 0 | cons hd tl => x;
def b (l:{l:(List Int) | List.size l > 0}) : Int := match l with | nil => 0 | cons hd tl => 2;
"""
    errors = list(driver().parse(filename=str(tmp_path / "two-in-one.ae"), aeon_code=source))
    assert len(errors) == 2
    assert all(isinstance(error, UnreachablePatternError) for error in errors)
    assert errors[0].position().start[0] in {3, 4}
    assert errors[1].position().start[0] == 5
