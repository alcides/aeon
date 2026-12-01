"""Parser failures explain the source mistake consistently in CLI and LSP."""

import asyncio
import io
import os
import subprocess
import sys

import pytest
from lark.exceptions import UnexpectedInput

from aeon.errors.syntax import syntax_diagnostic
from aeon.facade.driver import AeonConfig, AeonDriver
from aeon.lsp.aeon_adapter import _parse
from aeon.sugar.parser import parse_main_program
from aeon.synthesis.uis.api import SilentSynthesisUI


@pytest.mark.parametrize(
    "source, explanation",
    [
        ("def x:Int := 1 +;", "Expected an expression after `+`, but found `;`."),
        ("def x:Int := (1 + 2;", "Expected `)` before `;`."),
        ("def x:Int := [1,2;", "Expected `]` before `;`."),
        ("def x:Int := if true then 1;", "Expected `else`"),
        ("def x:Int :=", "Expected an expression after `:=`, but found end of file."),
        ("def x:Int := $;", "Expected an expression after `:=`, but found `$`."),
        ('def x:String := "unclosed', "closing quote"),
        ("def x Int := 1;", "`:`"),
    ],
)
def test_syntax_explanations(source, explanation):
    with pytest.raises(UnexpectedInput) as raised:
        parse_main_program(source, "example.ae")
    detail = syntax_diagnostic(raised.value)
    assert explanation in detail.message
    assert detail.location.file == "example.ae"
    assert source in detail.render()
    assert "^" in detail.render()
    assert all(token not in detail.render() for token in ("Token(", "INTLIT", "BOOLLIT", "__ANON", "OPSECTION"))


@pytest.mark.parametrize("ending", ["", "\n", "\n\n"])
def test_end_of_file_uses_the_insertion_position(ending):
    source = "def x:Int :=" + ending
    with pytest.raises(UnexpectedInput) as raised:
        parse_main_program(source, "incomplete.ae")
    loc = syntax_diagnostic(raised.value).location
    expected = (source.count("\n") + 1, len(source.split("\n")[-1]) + 1)
    assert loc.start == loc.end == expected


def test_cli_points_at_missing_operand(tmp_path):
    path = tmp_path / "broken.ae"
    source = "def main (x:Int):Unit := print (1 +;\n"
    path.write_text(source)
    result = subprocess.run([sys.executable, "-m", "aeon", "--check", str(path)], text=True, capture_output=True)
    assert result.returncode == 3
    assert f"{path}:1:{source.index(';') + 1}" in result.stdout
    assert "Expected an expression after `+`" in result.stdout
    assert source.strip() in result.stdout
    assert "Traceback" not in result.stderr


def test_imported_syntax_error_keeps_the_imported_filename_and_source(tmp_path):
    imported = tmp_path / "Broken.ae"
    imported.write_text("def bad:Int := 1 +;")
    main = tmp_path / "main.ae"
    main.write_text("import Broken;\ndef main (_:Int):Int := 0;")
    result = subprocess.run(
        [sys.executable, "-m", "aeon", "--check", str(main)],
        text=True,
        capture_output=True,
        env={**os.environ, "AEONPATH": str(tmp_path)},
    )
    assert result.returncode == 3
    assert f"{imported}:1:{imported.read_text().index(';') + 1}" in result.stdout
    assert imported.read_text() in result.stdout


def test_lsp_uses_the_same_explanation_and_exact_token_span():
    source = "def x:Int := 1 +;"
    with pytest.raises(UnexpectedInput) as raised:
        parse_main_program(source, "file:///broken.ae")
    expected = syntax_diagnostic(raised.value)
    driver = AeonDriver(AeonConfig("enumerative", SilentSynthesisUI(), 0, no_main=True))
    result = asyncio.run(_parse(io.StringIO(source), driver, "file:///broken.ae"))
    assert len(result.diagnostics) == 1
    diagnostic = result.diagnostics[0]
    assert diagnostic.message == expected.message
    assert diagnostic.range.start.line == diagnostic.range.end.line == 0
    assert diagnostic.range.start.character == source.index(";")
    assert diagnostic.range.end.character == source.index(";") + 1


def test_tabbed_source_keeps_caret_aligned():
    source = "\tdef x:Int := 1 +;"
    with pytest.raises(UnexpectedInput) as raised:
        parse_main_program(source, "tabs.ae")
    lines = syntax_diagnostic(raised.value).render().splitlines()
    assert lines[-1].index("^") == lines[-2].index(";")
