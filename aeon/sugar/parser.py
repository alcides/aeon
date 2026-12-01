from __future__ import annotations

import ast
import pathlib
from collections import deque
from contextvars import ContextVar
from typing import Callable

from lark import Lark, Transformer, v_args
from lark.lark import PostLex
from lark.lexer import Token

from aeon.core.multiplicity import from_token, Multiplicity, MOmega
from aeon.core.types import Kind
from aeon.sugar.program import (
    Decorator,
    SAbstraction,
    SAnonConstructor,
    SAnnotation,
    SApplication,
    SQualifiedVar,
    SRefinementAbstraction,
    SRefinementApplication,
    SMatch,
    SMatchBranch,
    SMethodSelector,
    SHole,
    SBy,
    SIf,
    SLet,
    SLiteral,
    SRec,
    STerm,
    STypeAbstraction,
    STypeApplication,
    SVar,
)
from aeon.sugar.program import Definition
from aeon.sugar.program import ImportAe
from aeon.sugar.program import Program
from aeon.sugar.program import NamespaceDecl
from aeon.sugar.program import ExportDecl
from aeon.sugar.program import TypeDecl
from aeon.sugar.program import InductiveDecl
from aeon.sugar.program import ClassDecl, ClassMethod, InstanceDecl, InstanceMethod
from aeon.sugar.stypes import (
    SAbstractionType,
    SType,
    STypeConstructor,
    STypeVar,
    SRefinedType,
    STypePolymorphism,
    SRefinementPolymorphism,
)

from aeon.sugar.ast_helpers import i0
from aeon.sugar.ast_helpers import st_int, st_bool, st_string, st_float, st_unit
from aeon.sugar.stypes import builtin_types
from aeon.utils.name import Name, fresh_counter

from aeon.utils.location import FileLocation, Location


def ensure_list(a):
    if isinstance(a, list):
        return a
    else:
        return [a]


def _split_arg_multiplicities(fn_args):
    """Each entry in ``fn_args`` is one of:
      * a ``(name, type)`` 2-tuple from the plain-arg productions,
      * a ``(name, type, multiplicity)`` 3-tuple from ``mult_arg``, or
      * a ``(name, type, multiplicity, is_instance)`` 4-tuple from
        ``instance_arg``.
    Return a list of 2-tuples plus parallel tuples of multiplicities
    (defaulting to ``MOmega``) and instance flags (defaulting to ``False``)."""
    plain: list = []
    mults: list[Multiplicity] = []
    flags: list[bool] = []
    for a in fn_args:
        if isinstance(a, tuple) and len(a) == 4:
            plain.append((a[0], a[1]))
            mults.append(a[2])
            flags.append(a[3])
        elif isinstance(a, tuple) and len(a) == 3:
            plain.append((a[0], a[1]))
            mults.append(a[2])
            flags.append(False)
        else:
            plain.append(a)
            mults.append(MOmega)
            flags.append(False)
    return plain, tuple(mults), tuple(flags)


# Token types that can end a method-call *receiver*. An immediately-following
# ``.name`` (no intervening whitespace) is then a method dot, Lean-style — not an
# anonymous constructor. (Bare ``x.name`` never reaches here: the lexer already
# fuses it into a single ``QUALIFIED_ID``.)
_RECEIVER_END_TOKENS = frozenset(
    {
        "RPAR",  # (e).m
        "RSQB",  # [1,2,3].m  (list/array literal)
        "RBRACE",  # f{Int}.m  (closing a type application)
        "INTLIT",  # 1.m
        "FLOATLIT",  # 1.5.m
        "BOOLLIT",
        "ESCAPED_STRING",
        "ID",  # Any bare ident not fused into QUALIFIED_ID
        "HOLE",  # ?x.m
        "QUALIFIED_ID",  # x.a.m  -> (x.a).m
        "METHOD_DOT",  # 1.a.b chains
    }
)


# Surface spellings of operator sections whose builtin name differs
# (the inverse of the pretty-printer's INFIX_DISPLAY map).
_OP_SECTION_CANON = {"=": "==", "≠": "!=", "≤": "<=", "≥": ">="}

# Only retain the previous/current significant tokens, scoped to this parse.
# Lexer comments and whitespace cannot masquerade as an operator at EOF.
_syntax_tokens: ContextVar[deque[Token] | None] = ContextVar("syntax_tokens", default=None)


class MethodDotPostLex(PostLex):
    """Distinguish a method/projection dot from an anonymous-constructor dot by
    whitespace, mirroring Lean (issue #27).

    A ``DOT_ID`` (``.name``) that is *attached* to the previous token — no
    whitespace, and that token can end a receiver — is retagged ``METHOD_DOT``
    and binds tighter than application (``f 1.toString`` ≡ ``f (1.toString)``).
    A leading or space-separated ``.name`` stays a ``DOT_ID`` anonymous
    constructor (``.mk .sc_blue 40``)."""

    # Ensure the contextual LALR lexer always offers ``DOT_ID`` (``METHOD_DOT``
    # has no pattern; it is produced only here), so attached dots are lexable in
    # states that expect a method dot.
    always_accept = ("DOT_ID",)

    def process(self, stream):
        recent = _syntax_tokens.get()
        prev: Token | None = None
        for tok in stream:
            if (
                tok.type == "DOT_ID"
                and prev is not None
                and prev.type in _RECEIVER_END_TOKENS
                and prev.end_pos is not None
                and tok.start_pos is not None
                and prev.end_pos == tok.start_pos
            ):
                tok.type = "METHOD_DOT"
            prev = tok
            if recent is not None:
                recent.append(tok)
            yield tok


class AnnotatedStr(str):
    loc: Location

    def __init__(self, value: str, loc: Location):
        self.loc = loc


class TreeToSugar(Transformer):
    filename: str
    counter: int

    def __init__(self, filename: str, start_counter: int = 0):
        self.filename = filename
        self.counter = start_counter

    def _loc(self, meta):
        return FileLocation(self.filename, start=(meta.line, meta.column), end=(meta.end_line, meta.end_column))

    def same(self, args):
        return args[0]

    # Types
    def refined_t(self, args):
        return SRefinedType(Name(args[0]), args[1], args[2])

    def abstraction_t(self, args):
        return SAbstractionType(Name(args[0]), args[1], args[2])

    def polymorphism_t(self, args):
        return STypePolymorphism(Name(args[0]), args[1], args[2])

    def pred_sort(self, args):
        # The sort of an abstract-refinement parameter, parsed as a bare arrow
        # chain ``d1 -> d2 -> ... -> Bool``. Fold it (right-associatively) into
        # the curried predicate type, which is stored directly as the
        # refinement's ``sort``. Unary ``d -> Bool`` yields ``SAbstractionType(d,
        # Bool)``; binary ``d -> d -> Bool`` yields ``d -> (d -> Bool)``; etc.
        domains = list(args[:-1])
        sort: SType = args[-1]
        for d in reversed(domains):
            sort = SAbstractionType(Name("_"), d, sort)
        return sort

    def refinement_polymorphism_t(self, args):
        return SRefinementPolymorphism(Name(args[0]), args[1], args[2])

    def base_angle_refined_t(self, args):
        base_str = str(args[0])
        pred_str = str(args[1])
        if base_str in builtin_types:
            base_ty = STypeConstructor(Name(base_str, 0))
        else:
            base_ty = STypeVar(Name(base_str))
        binder = Name(f"_r{fresh_counter.fresh()}")
        refinement = SApplication(SVar(Name(pred_str)), SVar(binder))
        return SRefinedType(binder, base_ty, refinement)

    def simple_t(self, args):
        name_str = str(args[0])
        if name_str in builtin_types:
            name = Name(name_str, 0)
            # Bare ``Set`` is the integer set. ``(Set a)`` is the applied form.
            if name_str == "Set":
                return STypeConstructor(name, [STypeConstructor(Name("Int", 0))])
            return STypeConstructor(name)
        else:
            name = Name(name_str)
            return STypeVar(name)

    def type_name(self, args):
        return args[0]

    def constructor_t(self, args):
        return STypeConstructor(Name(args[0]), args[1:])

    @v_args(meta=True)
    def apply_type_left(self, meta, args):
        constructor, *arguments = args
        if isinstance(constructor, STypeVar):
            return STypeConstructor(constructor.name, arguments, loc=self._loc(meta))
        if isinstance(constructor, STypeConstructor):
            return STypeConstructor(
                constructor.name,
                [*constructor.args, *arguments],
                loc=self._loc(meta),
                refinements=constructor.refinements,
            )
        from aeon.errors import TypeApplicationSyntaxError

        raise TypeApplicationSyntaxError(self._loc(meta))

    @v_args(meta=True)
    def apply_type_right(self, meta, args):
        return self.apply_type_left(meta, [args[1], args[0]])

    def datatype_refinement_t(self, args):
        ty, predicate = args
        if isinstance(ty, STypeVar):
            ty = STypeConstructor(ty.name, loc=ty.loc)
        if not isinstance(ty, STypeConstructor):
            raise ValueError("Predicate arguments require a datatype")
        return STypeConstructor(ty.name, ty.args, loc=ty.loc, refinements=[*ty.refinements, predicate])

    # Expressions
    @v_args(meta=True)
    def annotation(self, meta, args):
        return SAnnotation(args[0], args[1], loc=self._loc(meta))

    @v_args(meta=True)
    def minus(self, meta, args):
        if isinstance(args[0], SLiteral) and type(args[0].value) is int:
            return SLiteral(-args[0].value, args[0].type, loc=self._loc(meta))
        return self.binop([i0, args[0]], "-", meta)

    @v_args(meta=True)
    def let_e(self, meta, args):
        return SLet(Name(args[0]), args[1], args[2], loc=self._loc(meta))

    @v_args(meta=True)
    def mult_let_e(self, meta, args):
        # `let MULT ID = value in body`
        return SLet(Name(args[1]), args[2], args[3], loc=self._loc(meta), multiplicity=from_token(str(args[0])))

    @v_args(meta=True)
    def rec_e(self, meta, args):
        return SRec(Name(args[0]), args[1], args[2], args[3], decreasing_by=(), loc=self._loc(meta))

    @v_args(meta=True)
    def mult_rec_e(self, meta, args):
        # `let MULT ID : type = value in body`
        return SRec(
            Name(args[1]),
            args[2],
            args[3],
            args[4],
            decreasing_by=(),
            loc=self._loc(meta),
            multiplicity=from_token(str(args[0])),
        )

    @v_args(meta=True)
    def rec_refined_e(self, meta, args):
        name = Name(args[0])
        refined_type = SRefinedType(name, args[1], args[2])
        return SRec(name, refined_type, args[3], args[4], decreasing_by=(), loc=self._loc(meta))

    @v_args(meta=True)
    def mult_rec_refined_e(self, meta, args):
        # `let MULT ID : type | refinement = value in body`
        name = Name(args[1])
        refined_type = SRefinedType(name, args[2], args[3])
        return SRec(
            name,
            refined_type,
            args[4],
            args[5],
            decreasing_by=(),
            loc=self._loc(meta),
            multiplicity=from_token(str(args[0])),
        )

    def _let_pat(self, meta, constructor, binders, value, body, qualifier=None):
        # `let (<pattern>) := value in body` destructures a single-constructor
        # value by lowering to a one-branch match:
        #   match value with | <pattern> => body
        loc = self._loc(meta)
        branch = SMatchBranch(
            constructor=constructor,
            binders=[Name(b) for b in binders],
            body=body,
            qualifier=qualifier,
            loc=loc,
        )
        return SMatch(value, [branch], loc=loc)

    @v_args(meta=True)
    def let_pat_e(self, meta, args):
        # let (Constructor binders) := value in body
        return self._let_pat(meta, Name(args[0]), args[1], args[2], args[3])

    @v_args(meta=True)
    def let_pat_qualified_e(self, meta, args):
        # let (Type.Constructor binders) := value in body
        qualifier, cname = str(args[0]).split(".", 1)
        return self._let_pat(meta, Name(cname), args[1], args[2], args[3], qualifier=qualifier)

    @v_args(meta=True)
    def let_pat_anon_e(self, meta, args):
        # let (.Constructor binders) := value in body
        bare = str(args[0])[1:]  # strip leading dot
        return self._let_pat(meta, Name(bare), args[1], args[2], args[3])

    @v_args(meta=True)
    def if_e(self, meta, args):
        return SIf(args[0], args[1], args[2], loc=self._loc(meta))

    def TACTIC_CMD(self, tok):
        return str(tok)

    def tactic_steps(self, args):
        return tuple(s for s in args if s != ";")

    def by_body_atomic(self, args):
        return (args[0],)

    def by_body_paren(self, args):
        return args[0]

    @v_args(meta=True)
    def by_e(self, meta, args):
        steps = args[0]
        assert isinstance(steps, tuple)
        return SBy(steps, loc=self._loc(meta))

    @v_args(meta=True)
    def match_e(self, meta, args):
        # match <scrutinee> with <branches>
        return SMatch(args[0], args[1], loc=self._loc(meta))

    @v_args(meta=True)
    def match_branch(self, meta, args):
        # | <Constructor> <binders>* => <body>
        constructor_name = Name(args[0])
        binders = [Name(b) for b in args[1]]
        return SMatchBranch(constructor=constructor_name, binders=binders, body=args[2], loc=self._loc(meta))

    @v_args(meta=True)
    def match_branch_qualified(self, meta, args):
        # | Type.Constructor <binders>* => <body>
        parts = str(args[0]).split(".", 1)
        qualifier = parts[0]
        constructor_name = Name(parts[1])
        binders = [Name(b) for b in args[1]]
        return SMatchBranch(
            constructor=constructor_name, binders=binders, body=args[2], qualifier=qualifier, loc=self._loc(meta)
        )

    @v_args(meta=True)
    def match_branch_anon(self, meta, args):
        # | .Constructor <binders>* => <body>
        bare = str(args[0])[1:]  # strip leading dot
        constructor_name = Name(bare)
        binders = [Name(b) for b in args[1]]
        return SMatchBranch(constructor=constructor_name, binders=binders, body=args[2], loc=self._loc(meta))

    @v_args(meta=True)
    def anon_constructor(self, meta, args):
        bare = str(args[0])[1:]  # strip leading dot
        return SAnonConstructor(bare, loc=self._loc(meta))

    @v_args(meta=True)
    def nnot(self, meta, args):
        return SApplication(SVar(Name("!", 0), loc=self._loc(meta)), args[0], loc=self._loc(meta))

    @v_args(meta=True)
    def binop_eq(self, meta, args):
        return self.binop(args, "==", meta)

    @v_args(meta=True)
    def binop_neq(self, meta, args):
        return self.binop(args, "!=", meta)

    @v_args(meta=True)
    def binop_and(self, meta, args):
        return self.binop(args, "&&", meta)

    @v_args(meta=True)
    def binop_or(self, meta, args):
        return self.binop(args, "||", meta)

    @v_args(meta=True)
    def binop_lt(self, meta, args):
        return self.binop(args, "<", meta)

    @v_args(meta=True)
    def binop_le(self, meta, args):
        return self.binop(args, "<=", meta)

    @v_args(meta=True)
    def binop_gt(self, meta, args):
        return self.binop(args, ">", meta)

    @v_args(meta=True)
    def binop_ge(self, meta, args):
        return self.binop(args, ">=", meta)

    @v_args(meta=True)
    def binop_imp(self, meta, args):
        return self.binop(args, "-->", meta)

    @v_args(meta=True)
    def binop_plus(self, meta, args):
        return self.binop(args, "+", meta)

    @v_args(meta=True)
    def binop_minus(self, meta, args):
        return self.binop(args, "-", meta)

    @v_args(meta=True)
    def binop_mult(self, meta, args):
        return self.binop(args, "*", meta)

    @v_args(meta=True)
    def binop_div(self, meta, args):
        return self.binop(args, "/", meta)

    @v_args(meta=True)
    def binop_mod(self, meta, args):
        return self.binop(args, "%", meta)

    @v_args(meta=True)
    def binop_dollar(self, meta, args):
        # `$` is syntactic sugar for function application (right-associative by grammar).
        return SApplication(args[0], args[1], loc=self._loc(meta))

    def _proof_call(self, meta, name, args):
        result = SQualifiedVar("ProofCombinators", Name(name), loc=self._loc(meta))
        for arg in args:
            result = SApplication(result, arg, loc=self._loc(meta))
        return result

    @v_args(meta=True)
    def proof_eq(self, meta, args):
        return self._proof_call(meta, "eq", args)

    @v_args(meta=True)
    def proof_because(self, meta, args):
        return self._proof_call(meta, "because", args)

    @v_args(meta=True)
    def proof_qed(self, meta, args):
        return self._proof_call(meta, "qed", args)

    def binop(self, args, op: str, meta):
        return SApplication(
            SApplication(SVar(Name(op, 0), loc=self._loc(meta)), args[0], loc=self._loc(meta)),
            args[1],
            loc=self._loc(meta),
        )

    @v_args(meta=True)
    def application_e(self, meta, args):
        return SApplication(args[0], args[1], loc=self._loc(meta))

    @v_args(meta=True)
    def reverse_application_e(self, meta, args):
        return SApplication(args[1], args[0], loc=self._loc(meta))

    @v_args(meta=True)
    def method_access(self, meta, args):
        # ``receiver.method`` (issue #27). ``args[0]`` is the receiver expression
        # and ``args[1]`` is the ``DOT_ID`` token ``.method``. The receiver is the
        # *argument* of the selector so existing ``SApplication``-recursing passes
        # walk into it without needing a dedicated case.
        receiver = args[0]
        method = str(args[1])[1:]  # strip leading dot
        loc = self._loc(meta)
        return SApplication(SMethodSelector(Name(method), loc=loc), receiver, loc=loc)

    @v_args(meta=True)
    def abstraction_e(self, meta, args):
        return SAbstraction(Name(args[0]), args[1], loc=self._loc(meta))

    @v_args(meta=True)
    def tabstraction_e(self, meta, args):
        return STypeAbstraction(Name(args[0]), args[1], args[2], loc=self._loc(meta))

    @v_args(meta=True)
    def rabstraction_e(self, meta, args):
        return SRefinementAbstraction(Name(args[0]), args[1], args[2], loc=self._loc(meta))

    @v_args(meta=True)
    def type_application_e(self, meta, args):
        # ``receiver {type}`` — the ``{``/``}`` are filtered, so ``args`` is
        # ``[receiver, type]``.
        return STypeApplication(args[0], args[-1], loc=self._loc(meta))

    @v_args(meta=True)
    def list_literal(self, meta, args):
        # ``[e1, ..., en]`` => ``List.cons e1 (... (List.cons en List.nil))``.
        # Element type (and abstract refinement) are inferred by elaboration.
        loc = self._loc(meta)
        items = args[0] if args else []
        result: STerm = SQualifiedVar("List", Name("nil"), loc=loc)
        for e in reversed(items):
            cons = SQualifiedVar("List", Name("cons"), loc=loc)
            result = SApplication(SApplication(cons, e, loc=loc), result, loc=loc)
        return result

    @v_args(meta=True)
    def array_literal(self, meta, args):
        # Build power-of-two chunks (up to 32 elements), then concatenate them
        # in a balanced tree. Evaluation remains left-to-right, and large
        # literals do not create a deeply nested chain of applications.
        loc = self._loc(meta)
        items = args[0] if args else []

        def call(name: str, *values: STerm) -> STerm:
            term: STerm = SQualifiedVar("Array", Name(name), loc=loc)
            for value in values:
                term = SApplication(term, value, loc=loc)
            return term

        if not items:
            # Applied action: each evaluation allocates its own empty array.
            return call("mk_empty", SLiteral(None, st_unit, loc=loc))

        chunks: list[STerm] = []
        offset = 0
        while offset < len(items):
            arity = min(32, 1 << ((len(items) - offset).bit_length() - 1))
            chunks.append(call(f"mk_{arity}", *items[offset : offset + arity]))
            offset += arity
        while len(chunks) > 1:
            chunks = [
                call("mk_concat", chunks[i], chunks[i + 1]) if i + 1 < len(chunks) else chunks[i]
                for i in range(0, len(chunks), 2)
            ]
        return chunks[0]

    @v_args(meta=True)
    def refinement_application_e(self, meta, args):
        return SRefinementApplication(args[0], args[1], loc=self._loc(meta))

    @v_args(meta=True)
    def var(self, meta, args):
        return SVar(Name(args[0]), loc=self._loc(meta))

    @v_args(meta=True)
    def var_op(self, meta, args):
        # Operator section ``(op)``: strip the parens and canonicalise the
        # surface spelling to the builtin operator name (``(=)`` is ``==``).
        op = str(args[0])[1:-1]
        return SVar(Name(_OP_SECTION_CANON.get(op, op)), loc=self._loc(meta))

    @v_args(meta=True)
    def qualified_var(self, meta, args):
        qualifier, name = str(args[0]).rsplit(".", 1)
        return SQualifiedVar(qualifier, Name(name), loc=self._loc(meta))

    @v_args(meta=True)
    def hole(self, meta, args):
        return SHole(Name(str(args[0])[1:]), loc=self._loc(meta))

    @v_args(meta=True)
    def int_lit(self, meta, args):
        return SLiteral(int(args[0]), type=st_int, loc=self._loc(meta))

    @v_args(meta=True)
    def float_lit(self, meta, args):
        return SLiteral(float(args[0]), type=st_float, loc=self._loc(meta))

    @v_args(meta=True)
    def bool_lit(self, meta, args):
        value = str(args[0]) == "true"
        return SLiteral(value, type=st_bool, loc=self._loc(meta))

    @v_args(meta=True)
    def string_lit(self, meta, args):
        return SLiteral(args[0], type=st_string, loc=self._loc(meta))

    def ESCAPED_STRING(self, val):
        return ast.literal_eval(str(val))

    def base_kind(self, args):
        return Kind.BASE

    def star_kind(self, args):
        return Kind.STAR

    def arrow_kind(self, args):
        from aeon.core.types import ArrowKind

        return ArrowKind(args[0], args[1])

    def list(self, args):
        return args

    def mutual_block(self, args):
        # A ``mutual ... end`` block contributes a list of Definitions all sharing
        # one fresh group id. Returned as a list; flattened in ``program``.
        gid = fresh_counter.fresh()
        defs = [d for d in args if isinstance(d, Definition)]
        return [
            Definition(
                d.name,
                d.foralls,
                d.args,
                d.type,
                d.body,
                d.decorators,
                d.rforalls,
                decreasing_by=d.decreasing_by,
                loc=d.loc,
                mutual_group_id=gid,
                arg_multiplicities=d.arg_multiplicities,
                instance_flags=d.instance_flags,
            )
            for d in defs
        ]

    def program(self, args):
        declaration_section = args[1:]
        flat_declarations: list = []
        export_names: list[str] = []
        reexports: list[tuple[str, list[str]]] = []

        def flatten(items, prefix: str = ""):
            for item in items:
                if isinstance(item, list):
                    flatten(item, prefix)
                    continue
                if isinstance(item, NamespaceDecl):
                    nested_prefix = f"{prefix}.{item.path}" if prefix else item.path
                    flatten(item.declarations, nested_prefix)
                    continue
                if isinstance(item, ExportDecl):
                    if item.module_path is None:
                        export_names.extend(item.names)
                    else:
                        reexports.append((item.module_path, item.names))
                    continue
                if prefix and isinstance(item, (Definition, TypeDecl, InductiveDecl, ClassDecl)):
                    item.name = Name(f"{prefix}.{item.name.name}", item.name.id)
                flat_declarations.append(item)

        flatten(declaration_section)
        # ``mutual`` blocks arrive as nested lists of Definitions; flatten them.
        flat_defs: list = []
        for el in flat_declarations:
            if isinstance(el, list):
                flat_defs.extend(el)
            else:
                flat_defs.append(el)
        inductive = [el for el in flat_declarations if isinstance(el, InductiveDecl)]
        classes = [el for el in flat_declarations if isinstance(el, ClassDecl)]
        type_decls = [el for el in flat_declarations if isinstance(el, TypeDecl)]
        definitions = [el for el in flat_defs if isinstance(el, Definition)]
        instances = [el for el in flat_defs if isinstance(el, InstanceDecl)]
        return Program(args[0], type_decls, inductive, definitions, classes, instances, export_names, reexports)

    def namespace_block(self, args):
        return NamespaceDecl(str(args[0]), list(args[1:]))

    def export_list(self, args):
        return ExportDecl(None, [str(name) for name in args[0]])

    def reexport_list(self, args):
        return ExportDecl(str(args[0]), [str(name) for name in args[1]])

    # ------- Typeclasses -------

    def class_param(self, args):
        return (Name(args[0]), args[1])

    def class_supers(self, args):
        return list(args)

    @v_args(meta=True)
    def class_method(self, meta, args):
        return ClassMethod(Name(args[0]), [], args[1], default=None, loc=self._loc(meta))

    @v_args(meta=True)
    def class_method_default(self, meta, args):
        return ClassMethod(Name(args[0]), [], args[1], default=args[2], loc=self._loc(meta))

    @v_args(meta=True)
    def class_decl(self, meta, args):
        name, params, supers, members = args
        return ClassDecl(
            Name(name),
            type_params=list(params),
            supers=list(supers),
            methods=list(members),
            loc=self._loc(meta),
        )

    def inst_name_none(self, args):
        return None

    def inst_name_given(self, args):
        return Name(args[0])

    def constraint_type(self, args):
        return STypeConstructor(Name(str(args[0])), list(args[1]))

    def inst_constraint(self, args):
        return args[0]

    @v_args(meta=True)
    def instance_method(self, meta, args):
        name, binders, body = args[0], args[1], args[2]
        method_args = [(Name(b), None) for b in binders]
        return InstanceMethod(Name(name), method_args, body, loc=self._loc(meta))

    @v_args(meta=True)
    def instance_decl(self, meta, args):
        inst_name, constraints, class_tok, type_atoms, members = args
        return InstanceDecl(
            class_name=Name(str(class_tok)),
            type_args=list(type_atoms),
            constraints=list(constraints),
            methods=list(members),
            name=inst_name,
            loc=self._loc(meta),
        )

    def module_path(self, args):
        return ".".join(str(a) for a in args)

    @v_args(meta=True)
    def module_imp(self, meta, args):
        alias = str(args[1]) if len(args) > 1 else None
        return ImportAe(args[0], alias=alias, loc=self._loc(meta))

    @v_args(meta=True)
    def module_selective_imp(self, meta, args):
        has_alias = len(args) == 3
        alias = str(args[1]) if has_alias else None
        names = [str(n) for n in args[2] if has_alias] if has_alias else [str(n) for n in args[1]]
        return ImportAe(args[0], selected_names=names, alias=alias, loc=self._loc(meta))

    @v_args(meta=True)
    def open_imp(self, meta, args):
        return ImportAe(args[0], is_open=True, loc=self._loc(meta))

    @v_args(meta=True)
    def type_decl(self, meta, args):
        rforalls = ensure_list(args[1]) if len(args) > 1 else []
        return TypeDecl(Name(args[0]), [], rforalls, loc=self._loc(meta))

    @v_args(meta=True)
    def type_constructor_decl(self, meta, args):
        # Last arg is the (possibly empty) inductive_rforalls list; preceding args are the type params.
        rforalls = ensure_list(args[-1]) if len(args) > 1 else []
        return TypeDecl(Name(args[0]), [Name(i) for i in args[1:-1]], rforalls, loc=self._loc(meta))

    @v_args(meta=True)
    def linear_type_decl(self, meta, args):
        rforalls = ensure_list(args[1]) if len(args) > 1 else []
        return TypeDecl(Name(args[0]), [], rforalls, loc=self._loc(meta), linear=True)

    @v_args(meta=True)
    def linear_type_constructor_decl(self, meta, args):
        rforalls = ensure_list(args[-1]) if len(args) > 1 else []
        return TypeDecl(
            Name(args[0]),
            [Name(i) for i in args[1:-1]],
            rforalls,
            loc=self._loc(meta),
            linear=True,
        )

    def inductive_rforall_binding(self, args):
        return (Name(args[0]), args[1])

    @v_args(meta=True)
    def inductive(self, meta, args):
        return InductiveDecl(
            Name(args[0]),
            [Name(i) for i in args[1]],
            ensure_list(args[2]),
            ensure_list(args[3]),
            ensure_list(args[4]),
            loc=self._loc(meta),
        )

    @v_args(meta=True)
    def def_ind_cons(self, meta, args):
        plain_args, mults, flags = _split_arg_multiplicities(args[1])
        return Definition(
            Name(args[0]),
            [],
            plain_args,
            args[2],
            SLiteral(None, st_unit),
            loc=self._loc(meta),
            arg_multiplicities=mults,
            instance_flags=flags,
        )

    def decreasing_by_none(self, args):
        return []

    def decreasing_exprs(self, args):
        return list(args)

    @v_args(meta=True)
    def decreasing_by_list(self, meta, args):
        return args[0]

    @v_args(meta=True)
    def def_fun(self, meta, args):
        if len(args) == 5:
            name, fn_args, rtype, decr, body = args
            plain_args, mults, flags = _split_arg_multiplicities(fn_args)
            return Definition(
                Name(name),
                [],
                plain_args,
                rtype,
                body,
                decreasing_by=ensure_list(decr),
                loc=self._loc(meta),
                arg_multiplicities=mults,
                instance_flags=flags,
            )
        if len(args) == 6:
            decorators, name, fn_args, rtype, decr, body = args
            plain_args, mults, flags = _split_arg_multiplicities(fn_args)
            return Definition(
                Name(name),
                [],
                plain_args,
                rtype,
                body,
                decorators,
                [],
                decreasing_by=ensure_list(decr),
                loc=self._loc(meta),
                arg_multiplicities=mults,
                instance_flags=flags,
            )
        raise AssertionError(f"def_fun: unexpected args {args!r}")

    @v_args(meta=True)
    def def_cons(self, meta, args):
        is_private = bool(args.pop(0)) if args and isinstance(args[0], bool) else False
        decorators = [] if len(args) == 4 else args.pop(0)
        name, ty, decreasing, body = args
        return Definition(
            Name(name),
            [],
            [],
            ty,
            body,
            decorators,
            decreasing_by=decreasing or [],
            loc=self._loc(meta),
            is_private=is_private,
        )

    @v_args(meta=True)
    def def_fun_eq(self, meta, args):
        is_private = bool(args.pop(0)) if args and isinstance(args[0], bool) else False
        definition = self.def_fun(meta, args)
        definition.is_private = is_private
        return definition

    @v_args(meta=True)
    def theorem_decl(self, meta, args):
        from aeon.sugar.proofs import proposition

        private, name, fn_args, goal, decreasing, body = args
        plain_args, mults, flags = _split_arg_multiplicities(fn_args)
        return Definition(
            Name(name),
            [],
            plain_args,
            proposition(goal, self._loc(meta)),
            body,
            decreasing_by=decreasing,
            loc=self._loc(meta),
            arg_multiplicities=mults,
            instance_flags=flags,
            is_private=private,
            is_theorem=True,
        )

    @v_args(meta=True)
    def proof_smt(self, meta, args):
        from aeon.sugar.proofs import unit

        return unit(self._loc(meta))

    def proof_exact(self, args):
        return args[0]

    @v_args(meta=True)
    def proof_legacy(self, meta, args):
        return SBy(args[0], loc=self._loc(meta))

    def proof_block(self, args):
        return args[0]

    @v_args(meta=True)
    def proof_have(self, meta, args):
        from aeon.sugar.proofs import proposition

        name, goal, proof, rest = args
        loc = self._loc(meta)
        return SLet(Name(name), SAnnotation(proof, proposition(goal, loc), loc=loc), rest, loc=loc)

    @v_args(meta=True)
    def proof_simp(self, meta, args):
        from aeon.sugar.proofs import sequence, unit

        loc = self._loc(meta)
        return sequence([(Name("_fact", fresh_counter.fresh()), fact) for fact in args[0]], unit(loc), loc)

    @v_args(meta=True)
    def proof_rewrite(self, meta, args):
        from aeon.sugar.proofs import sequence

        loc = self._loc(meta)
        return sequence([(Name("_rewrite", fresh_counter.fresh()), fact) for fact in args[0]], args[1], loc)

    @v_args(meta=True)
    def proof_cases(self, meta, args):
        return SMatch(args[0], args[1], loc=self._loc(meta))

    @v_args(meta=True)
    def proof_induction(self, meta, args):
        from aeon.sugar.program import SInduction

        return SInduction(Name(args[0]), args[1], loc=self._loc(meta))

    def calc_step(self, args):
        return tuple(args)

    def calc_next(self, args):
        return (None, *args)

    @v_args(meta=True)
    def proof_calc(self, meta, args):
        from aeon.sugar.proofs import calc

        return calc(args[0], self._loc(meta))

    def private_visibility(self, args):
        return True

    def public_visibility(self, args):
        return False

    @v_args(meta=True)
    def axiom_decl(self, meta, args):
        # ``axiom name : <type> ;`` — Lean-style trusted declaration. The type
        # may be a dependent, refined arrow; we peel its leading binders into a
        # Definition's foralls / refinement-foralls / value args so that the
        # usual lambda-wrapping makes the axiom *callable* (it is instantiated
        # by application, ghost-lemma style). The body is a trusted ``native``
        # token: never checked against the refinement, and — like a Lean axiom
        # — not meant to be computed (applying it yields an opaque value).
        is_private, name, ty = args
        loc = self._loc(meta)
        foralls: list = []
        rforalls: list = []
        fn_args: list = []
        mults: list = []
        flags: list = []
        while isinstance(ty, STypePolymorphism):
            foralls.append((ty.name, ty.kind))
            ty = ty.body
        while isinstance(ty, SRefinementPolymorphism):
            rforalls.append((ty.name, ty.sort))
            ty = ty.body
        while isinstance(ty, SAbstractionType):
            fn_args.append((ty.var_name, ty.var_type))
            mults.append(ty.multiplicity)
            flags.append(ty.is_instance)
            ty = ty.type
        body = SApplication(
            SVar(Name("native"), loc=loc),
            SLiteral("()", type=st_string, loc=loc),
            loc=loc,
        )
        return Definition(
            Name(name),
            foralls,
            fn_args,
            ty,
            body,
            rforalls=rforalls,
            arg_multiplicities=tuple(mults),
            instance_flags=tuple(flags),
            loc=loc,
            is_private=is_private,
        )

    def macros(self, args):
        return args

    @v_args(meta=True)
    def macro(self, meta, args):
        name = Name(args[0])
        macro_args_raw = args[1]
        positional = [a for a in macro_args_raw if not isinstance(a, tuple)]
        named = {a[0]: a[1] for a in macro_args_raw if isinstance(a, tuple)}
        return Decorator(name, positional, named, loc=self._loc(meta))

    def macro_args(self, args):
        return args

    def named_macro_arg(self, args):
        return (Name(args[0]), args[1])

    def positional_macro_arg(self, args):
        return args[0]

    def empty_list(self, args):
        return []

    def args(self, args):
        return args

    def arg(self, args):
        return (Name(args[0]), args[1])

    def refined_arg(self, args):
        return Name(args[0]), SRefinedType(Name(args[0]), args[1], args[2])

    def mult_arg(self, args):
        # (MULT ID : type) — multiplicity-annotated parameter.
        # Returns a 3-tuple so def_fun can pick up the multiplicity.
        return (Name(args[1]), args[2], from_token(str(args[0])))

    def mult_refined_arg(self, args):
        # (MULT ID : type | refinement)
        ty = SRefinedType(Name(args[1]), args[2], args[3])
        return (Name(args[1]), ty, from_token(str(args[0])))

    def instance_arg(self, args):
        # [type] — instance-implicit dictionary parameter. The binder name is
        # synthesized; callers never write it (elaboration resolves it).
        ty = args[0]
        name = Name(f"_inst{fresh_counter.fresh()}")
        return (name, ty, MOmega, True)

    def abstraction_refined_t(self, args):
        type = SRefinedType(Name(args[0]), args[1], args[2])
        return SAbstractionType(Name(args[0]), type, args[3])

    def mult_abstraction_t(self, args):
        # (MULT ID : type) -> type
        return SAbstractionType(Name(args[1]), args[2], args[3], multiplicity=from_token(str(args[0])))

    def mult_abstraction_refined_t(self, args):
        # (MULT ID : type | refinement) -> type
        ty = SRefinedType(Name(args[1]), args[2], args[3])
        return SAbstractionType(Name(args[1]), ty, args[4], multiplicity=from_token(str(args[0])))

    def abstraction_et(self, args):
        return SAnnotation(
            SAbstraction(Name(args[0]), args[2]),
            SAbstractionType(Name(args[0]), args[1], STypeVar(Name("?t", fresh_counter.fresh()))),
        )


_parser_cache: dict[str, Lark] = {}


def _get_cached_parser(rule: str) -> Lark:
    if rule not in _parser_cache:
        _parser_cache[rule] = Lark.open(
            pathlib.Path(__file__).parent.absolute() / "aeon_sugar.lark",
            parser="lalr",
            start=rule,
            import_paths=[pathlib.Path(__file__).parent.parent.absolute() / "frontend"],
            propagate_positions=True,
            postlex=MethodDotPostLex(),
        )
    return _parser_cache[rule]


def mk_parser(rule="start", start_counter: int = 0, filename: str = ""):
    parser = _get_cached_parser(rule)
    transf = TreeToSugar(filename, start_counter)

    def parse(s: str):
        from aeon.sugar.proof_layout import proof_layout

        from lark.exceptions import UnexpectedInput
        from aeon.errors.syntax import syntax_diagnostic, grammar_expectations

        recent: deque[Token] = deque(maxlen=2)
        context_token = _syntax_tokens.set(recent)
        try:
            tree = parser.parse(proof_layout(s))
        except UnexpectedInput as error:
            spellings = {t.name: t.pattern.value for t in parser.terminals if t.pattern.type == "str"}
            if recent and recent[-1] is getattr(error, "token", None):
                recent.pop()
            previous = str(recent[-1]) if recent else ""
            error.aeon_diagnostic = syntax_diagnostic(
                error, s, filename, spellings, grammar_expectations(parser), previous
            )
            raise
        finally:
            _syntax_tokens.reset(context_token)
        from lark.exceptions import VisitError
        from aeon.errors import AeonError

        try:
            return transf.transform(tree)
        except VisitError as error:
            if isinstance(error.orig_exc, AeonError):
                raise error.orig_exc from error
            raise

    return parse


parse_expression: Callable[[str], STerm] = mk_parser("expression")
parse_program: Callable[[str], Program] = mk_parser("program")
parse_type: Callable[[str], SType] = mk_parser("type", filename="<prelude>")


def parse_main_program(source: str, filename: str) -> Program:
    return mk_parser("program", filename=filename)(source)
