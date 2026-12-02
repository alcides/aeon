"""Source-oriented syntax diagnostics shared by the terminal and editor."""

from dataclasses import dataclass
from functools import lru_cache

from lark import Lark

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
    "DOT_ID": "a constructor name",
    "METHOD_DOT": "a method name",
    "OPSECTION": "an operator in parentheses",
    "TACTIC_CMD": "a proof tactic",
    "MULT": "a multiplicity",
    "_ARROW": "`->`",
    "_FATARROW": "`=>`",
    "_PIPE": "`|`",
    "_NEQ": "`!=`",
    "_LE": "`<=`",
    "_GE": "`>=`",
    "$END": "end of file",
}


@lru_cache(maxsize=8)
def grammar_expectations(parser: Lark) -> tuple[tuple[frozenset[str], str], ...]:
    """Derive category starters from the grammar, including nullable prefixes.

    Labels describe language constructs; their accepted tokens come from the
    compiled grammar, so adding an operator or expression form needs no new
    diagnostic special case.
    """
    first: dict[str, set[str]] = {}
    nullable: set[str] = set()
    changed = True
    while changed:
        changed = False
        for rule in parser.rules:
            name = str(rule.origin.name)
            starters = first.setdefault(name, set())
            before = len(starters)
            for symbol in rule.expansion:
                starters.update({symbol.name} if symbol.is_term else first.get(str(symbol.name), set()))
                if symbol.is_term or str(symbol.name) not in nullable:
                    break
            else:
                if name not in nullable:
                    nullable.add(name)
                    changed = True
            changed |= len(starters) != before
    labels = {
        "type": "a type",
        "type_atom": "a type",
        "scoped_type": "a type",
        "application_t": "an expression",
        "method_recv": "an expression",
        "proof_sequence": "a proof step",
        "declaration": "a declaration",
    }
    labels.update({name: "an expression" for name in first if name.startswith("expression")})
    return tuple(
        sorted(
            {(frozenset(first[name]), label) for name, label in labels.items() if len(first.get(name, ())) > 1},
            key=lambda item: (-len(item[0]), item[1], sorted(item[0])),
        )
    )


def expected_categories(expected: set[str], groups: tuple[tuple[frozenset[str], str], ...]) -> list[str]:
    """Compress complete grammar categories; never infer one from a few tokens."""
    return list(dict.fromkeys(label for starters, label in groups if starters <= expected))


def syntax_diagnostic(
    error: UnexpectedInput,
    source: str = "",
    filename: str = "",
    spellings: dict[str, str] | None = None,
    groups: tuple[tuple[frozenset[str], str], ...] = (),
    previous: str = "",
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
    interactive = getattr(error, "interactive_parser", None)
    if interactive is not None:
        # Contextual lexer expectations include tokens accepted only by the
        # post-lexer, and may omit tokens enabled after parser reductions.
        # Ask the parser which continuations actually advance its state.
        expected = interactive.accepts() or expected
    token = str(error.token) if isinstance(error, UnexpectedToken) else getattr(error, "char", "")
    found = "end of file" if eof else f"`{token}`"
    history = getattr(error, "token_history", None)
    previous = str(history[-1]) if history and history[-1] is not None else previous
    categories = expected_categories(expected, groups)
    closers = expected & {"RPAR", "RSQB", "RBRACE"}

    if isinstance(error, UnexpectedCharacters):
        message = f"Unexpected character {token!r}."
        if token == '"':
            message += " The string is not closed or contains an invalid escape; check its closing quote and escapes."
    elif len(closers) == 1 and (eof or token in {";", ")", "]", "}"}):
        closing = {"RPAR": ")", "RSQB": "]", "RBRACE": "}"}[next(iter(closers))]
        message = f"Expected `{closing}` before {found}."
    elif categories:
        after = f" after `{previous}`" if previous else ""
        message = f"Expected {' or '.join(categories)}{after}, but found {found}."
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
