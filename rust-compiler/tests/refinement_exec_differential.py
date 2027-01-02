"""Compare the actual refinement-execution pass and its bound lowered output."""

import contextlib
import io
from types import SimpleNamespace
from pathlib import Path

from aeon.backend.evaluator import HoleEvaluationError
from aeon.sugar import program as P
from aeon.sugar.ast_helpers import st_int, st_bool
from aeon.sugar.parser import parse_type, mk_parser
from aeon.utils.name import Name
from aeon.verification.refinement_exec import execute_refinements_in_sterm
from surface_ast_differential import encode
from surface_ops_differential import decode
import ast_differential as core_wire
import runtime_differential as R


def fold(term, deps):
    out = io.StringIO()
    try:
        with contextlib.redirect_stdout(out):
            folded = execute_refinements_in_sterm(term, [SimpleNamespace(core_spine=t) for t in deps])
    except HoleEvaluationError:
        return {"stage": "refinement_execution", "status": "HoleEvaluationError"}, None
    return {
        "stage": "refinement_execution",
        "status": "folded",
        "term": encode(folded),
        "output": out.getvalue(),
        "deferred": [],
    }, folded


def oracle(r):
    req = r["request"]
    return fold(decode(req["term"]), [core_wire.decode("term", d) for d in req.get("deps", [])])[0]


def req(t, deps=()):
    return {
        "op": "refinement_exec",
        "request": {"term": encode(t), "deps": [core_wire.encode("term", d) for d in deps]},
    }


def annotated(ty):
    return P.SAnnotation(P.SLiteral(0, st_int), ty)


def corpus():
    for ty in [
        "{a:Int | 1 + 2 > 0}",
        "{a:Int | 1 > 2}",
        "{a:Int | a > 1+2}",
        "{a:Int | a=1+2}",
        "{a:Int | a > 0}",
        "{a:Int | print 7 > 0}",
        "{a:Int | a > print 7}",
        "{a:Int | true = (1+2>0)}",
        "{a:Int | a > 1/0}",
        "{a:Int | 1/0 > 0}",
        "{a:Int | a = (0-7)/3}",
        "{a:Int | a = 7%(0-3)}",
        "{a:Float | a > 0.1+0.2}",
        "{a:Int | if true then 1>0 else 1/0>0}",
        "{a:Int | if false then 1/0>0 else 1>0}",
        "{a:Int | a > unknown}",
        "{a:Int | a > ?x}",
        "{a:Int | a > (let x:=1+2 in x)}",
        "{a:Int | a > ((fun x=>x+1) 3)}",
        "{a:Int | (fun x=>x>0) 3}",
        '{a:String | a = "é😀"+"Ω"}',
        "{a:Int | a > 1}",
        "{a:Bool | a = true}",
        "(x:{v:Int | 1+2>0})->{r:Int | r=x+1+2}",
        "forall a:B,{r:Int | r>1+2}",
    ]:
        yield req(annotated(parse_type(ty)))
    exp = mk_parser("expression", filename="fold.ae")
    for e in ["?hole", "?main", "fun x=>?hole", "let x:=?hole in 0", "if true then 1 else ?hole"]:
        yield req(exp(e))
    for n in range(1, 7):
        # The original program spine (not the transformed result) supplies the
        # exact Name-keyed definitions when a closed predicate calls a function.
        name = Name("f", 90)
        binder = Name("x", 91)
        f = P.SAbstraction(
            binder, P.SApplication(P.SApplication(P.SVar(Name("+", 0)), P.SVar(binder)), P.SLiteral(n, st_int))
        )
        from aeon.sugar.stypes import SRefinedType, SAbstractionType

        pred = P.SApplication(
            P.SApplication(P.SVar(Name(">", 0)), P.SApplication(P.SVar(name), P.SLiteral(n, st_int))),
            P.SLiteral(5, st_int),
        )
        t = annotated(SRefinedType(Name("v", 92), st_int, pred))
        yield req(P.SRec(name, SAbstractionType(binder, st_int, st_int), f, t))
        # Dependency spines with a non-Rec local program, actual link_rec_spines.
        dep = R.rec("k", R.lit(n), R.lit(0), i=95)
        ref = P.SApplication(P.SApplication(P.SVar(Name(">", 0)), P.SVar(Name("k", 95))), P.SLiteral(3, st_int))
        yield req(annotated(SRefinedType(Name("v", 92), st_int, ref)), [dep])
    # Explicit same-base-name binder vs different id; not executed in full.
    from aeon.sugar.stypes import SRefinedType

    ref = P.SApplication(P.SApplication(P.SVar(Name(">", 0)), P.SVar(Name("x", 11))), P.SLiteral(0, st_int))
    yield req(annotated(SRefinedType(Name("x", 12), st_int, ref)))
    # Source does not enter polymorphic term abstraction wrappers in the pass.
    from aeon.core.types import Kind

    yield req(P.STypeAbstraction(Name("a", 0), Kind.BASE, annotated(parse_type("{a:Int | 1+2>0}"))))
    yield req(P.SRefinementAbstraction(Name("p", 0), st_bool, annotated(parse_type("{a:Int | 1>2}"))))


def connected_corpus():
    from module_differential import fixture

    root = fixture()
    package = Path(__file__).resolve().parents[2] / "aeon"
    sources = [
        "def main(u:Int):Int:=let a:{a:Int | 1+2>0}:=0 in a;",
        "def main(u:Int):Int:=let a:{a:Int | 1>2}:=0 in a;",
        "def main(u:Int):Int:=let a:{a:Int | a>1+2}:=4 in a;",
        "def main(u:Int):Int:=let a:{a:Int | a=1+2}:=3 in a;",
        "import List; def main(u:Int):Int:=let a:{a:Int | List.all (fun x=>x>0) [1,2,3]}:=0 in a;",
        "import List; def main(u:Int):Int:=let a:{a:Int | List.all (fun x=>x>0) [1,0,3]}:=0 in a;",
        "import List; def main(u:Int):Int:=let a:{a:Int | true=List.all (fun x=>x>0) [1,2,3]}:=0 in a;",
        "def f(x:Int):Int:=x+1; def main(u:Int):Int:=let a:{a:Int | f 2>0}:=0 in a;",
        "def f(x:{x:Int | x>0}):Int:=x; def main(u:Int):Int:=let a:{a:Int | f 0>0}:=0 in a;",
        "import List; def f(x:{x:Int | x>0}):Int:=x; def main(u:Int):Int:=let a:{a:Int | List.all (fun x=>f (0-1)>0) [1]}:=0 in a;",
        "def main(u:Int):Int:=let a:{a:Int | 1+2>0}:=0 in ?hole;",
        "def f(x:Int):Int:=x; def next(x:{v:Int | 1+2>0}):Int:=x;",
        "def main(u:Int):Int:=let a:{a:Int | a>1/0}:=0 in a;",
        "def effect:{v:Unit | print 7=unit}:=unit; def f(x:{x:Int | x>0}):Int:=x; def bad:{p:Unit | f 0>0}:=unit; def main(u:Int):Int:=?hole;",
        "def effect:{v:Unit | print 7=unit}:=unit; def f(x:{x:Int | x>0}):Int:=x; def good:{p:Unit | f 1>0}:=unit; def main(u:Int):Int:=?hole;",
        "def main(u:Int):Int:=let a:{a:Int | 1+2>0}:=0 in ?main;",
        "def effect:{v:Unit | print 7=unit}:=unit; def main(u:Int):Int:=0;",
    ]
    for src in sources:
        yield {
            "op": "desugar",
            "request": {
                "source": src,
                "cwd": str(root / "project"),
                "package": str(package),
                "main_hole": True,
                "module": None,
                "bind_result": True,
                "lower": True,
                "execute_refinements": True,
            },
        }
