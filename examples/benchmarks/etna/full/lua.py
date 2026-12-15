"""LuParser round trips with an independent parser over the generated syntax."""

import json

from lark import Lark, Transformer

UNARY = ("-", "not", "#")
BINARY = ("+", "-", "*", "//", "%", "==", ">", ">=", "<", "<=", "..")
PARSER = Lark(
    r"""
    ?val: "nil" -> nil_val
        | "true" -> yes
        | "false" -> no
        | INT -> int_val
        | ESCAPED_STRING -> string_val
    ?expr: val -> value
         | var -> variable
         | "(" UOP expr ")" -> unary
         | "(" expr BOP expr ")" -> binary
         | "{" fields "}" -> table
    ?var: ID -> ident
        | "(" expr ")" "." ID -> dot
        | "(" expr ")" "[" expr "]" -> index
    ?fields: -> no_fields
           | ID "=" expr tail -> named
           | "[" expr "]" "=" expr tail -> keyed
    ?tail: "," fields | -> no_fields
    ?stmt: ";" -> skip
         | var "=" expr -> assign
         | "if" expr "then" block "else" block "end" -> branch
         | "while" expr "do" block "end" -> loop
         | "repeat" block "until" expr -> repeat_block
    ?block: -> stop
          | stmt block -> sequence
    ID: /x[0-9]+/
    UOP: "-" | "not" | "#"
    BOP: "+" | "-" | "*" | "//" | "%" | "==" | ">" | ">=" | "<" | "<=" | ".."
    %import common.ESCAPED_STRING
    %import common.INT
    %import common.WS
    %ignore WS
    """,
    start=["val", "expr", "stmt"],
)


class Build(Transformer):
    def __default_token__(self, token):
        if token.type == "ID":
            return int(token[1:])
        if token.type == "UOP":
            return UNARY.index(token)
        if token.type == "BOP":
            return BINARY.index(token)
        return json.loads(token)

    def __default__(self, data, children, meta):
        if data in ("yes", "no"):
            return ("Lua_boolVal", data == "yes")
        head, *rest = str(data).split("_")
        return ("Lua_" + head + "".join(x.title() for x in rest), *children)


def pretty(tree):
    tag, *a = tree
    tag = tag.removeprefix("Lua_")
    if tag == "nilVal":
        return "nil"
    if tag in ("intVal", "stringVal", "boolVal"):
        return json.dumps(a[0])
    if tag in ("value", "variable"):
        return pretty(a[0])
    if tag == "unary":
        return f"({UNARY[a[0]]} {pretty(a[1])})"
    if tag == "binary":
        return f"({pretty(a[0])} {BINARY[a[1]]} {pretty(a[2])})"
    if tag == "table":
        return "{" + pretty(a[0]) + "}"
    if tag == "ident":
        return f"x{a[0]}"
    if tag == "dot":
        return f"({pretty(a[0])}).x{a[1]}"
    if tag == "index":
        return f"({pretty(a[0])})[{pretty(a[1])}]"
    if tag in ("stop", "noFields"):
        return ""
    if tag in ("named", "keyed"):
        key = f"x{a[0]}" if tag == "named" else f"[{pretty(a[0])}]"
        rest = pretty(a[2])
        return f"{key} = {pretty(a[1])}" + (", " + rest if rest else "")
    if tag == "skip":
        return ";"
    if tag == "assign":
        return f"{pretty(a[0])} = {pretty(a[1])}"
    if tag == "branch":
        return f"if {pretty(a[0])} then {pretty(a[1])} else {pretty(a[2])} end"
    if tag == "loop":
        return f"while {pretty(a[0])} do {pretty(a[1])} end"
    if tag == "repeatBlock":
        return f"repeat {pretty(a[0])} until {pretty(a[1])}"
    if tag == "sequence":
        return f"{pretty(a[0])} {pretty(a[1])}"
    raise ValueError(tag)


def roundtrip(tree, category):
    return Build().transform(PARSER.parse(pretty(tree), start=category)) == tree
