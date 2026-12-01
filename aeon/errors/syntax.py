"""Source-oriented syntax diagnostics shared by the terminal and editor."""

from dataclasses import dataclass
import re

from lark.exceptions import UnexpectedCharacters, UnexpectedInput, UnexpectedToken

from aeon.utils.location import FileLocation


@dataclass(frozen=True)
class SyntaxDiagnostic:
    message: str
    location: FileLocation
    source_line: str

    def render(self) -> str:
        line, column = self.location.start
        prefix = f"{self.location.file}:" if self.location.file else ""
        # Expand tabs in both the excerpt and prefix so the caret stays aligned.
        padding = len(self.source_line[: column - 1].expandtabs(4))
        return (
            f">>> Syntax error at {prefix}{line}:{column}:\n"
            f"    {self.message}\n"
            f"    {self.source_line.expandtabs(4)}\n"
            f"    {' ' * padding}^"
        )


_NAMES = {
    "ID": "a name",
    "CNAME": "a name",
    "QUALIFIED_ID": "a qualified name",
    "MODULE_PATH": "a module name",
    "TYPENAME": "a type name",
    "INTLIT": "an integer",
    "FLOATLIT": "a number",
    "BOOLLIT": "a Boolean",
    "ESCAPED_STRING": "a quoted string",
    "HOLE": "a synthesis hole",
    "$END": "end of file",
}
_OPERATORS = {"+", "-", "*", "/", "%", "=", "==", "!=", "<", ">", "<=", ">=", "&&", "||", ":=", "=>"}


def syntax_diagnostic(
    error: UnexpectedInput, source: str = "", filename: str = "", spellings: dict[str, str] | None = None
) -> SyntaxDiagnostic:
    """Use parser expectations for guidance, never expose grammar token names."""
    attached = getattr(error, "aeon_diagnostic", None)
    if isinstance(attached, SyntaxDiagnostic):
        return attached
    spellings = spellings or {}
    eof = isinstance(error, UnexpectedToken) and error.token.type == "$END"
    lines = source.split("\n")
    line = len(lines) if eof else max(1, getattr(error, "line", 1) or 1)
    line = min(line, len(lines)) if source else line
    source_line = lines[line - 1] if line <= len(lines) else ""
    column = len(source_line) + 1 if eof else max(1, getattr(error, "column", 1) or 1)
    if source:
        column = min(column, len(source_line) + 1)
    expected = set(getattr(error, "expected", None) or getattr(error, "allowed", None) or ())
    token = str(error.token) if isinstance(error, UnexpectedToken) else getattr(error, "char", "")
    found = "end of file" if eof else f"`{token}`"
    history = getattr(error, "token_history", None)
    previous = str(history[-1]) if history else ""
    if not previous:
        prefix = "\n".join(lines[: line - 1] + [source_line[: column - 1]])
        match = re.search(r"(:=|=>|[+*/%=<>!-]+|\b(?:then|else|in))\s*$", prefix)
        previous = match.group(1) if match else ""

    if isinstance(error, UnexpectedCharacters):
        message = f"Unexpected character {token!r}."
        if token == '"':
            message += " The string is not closed or contains an invalid escape; check its closing quote and escapes."
    elif {"INTLIT", "BOOLLIT"} <= expected:
        after = f" after `{previous}`" if previous in _OPERATORS | {"then", "else", "in"} else ""
        message = f"Expected an expression{after}, but found {found}."
    else:
        closers = expected & {"RPAR", "RSQB", "RBRACE"}
        if len(closers) == 1 and (eof or token in {";", ")", "]", "}"}):
            closing = {"RPAR": ")", "RSQB": "]", "RBRACE": "}"}[next(iter(closers))]
            message = f"Expected `{closing}` before {found}."
        else:
            choices = sorted(
                {
                    _NAMES[name] if name in _NAMES else f"`{spellings[name]}`"
                    for name in expected
                    if name in _NAMES or name in spellings
                }
            )
            message = f"Unexpected {found}."
            if choices:
                message += (
                    " Expected "
                    + ", ".join(choices[:5])
                    + (", or another valid continuation." if len(choices) > 5 else ".")
                )
            else:
                message += " Check the surrounding expression or declaration."
    end_column = column if eof else column + max(1, len(token.split("\n")[0]))
    return SyntaxDiagnostic(message, FileLocation(filename, (line, column), (line, end_column)), source_line)
