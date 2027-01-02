"""Inductive/refinement inference, expansion, registry lifetimes and proof
induction, independently from actual source strings."""

import ast
import re
from pathlib import Path
from dataclasses import fields
from copy import deepcopy
from aeon.compilation.session import CompilationSession
from aeon.errors import AeonError
from aeon.sugar.parser import parse_main_program
from aeon.sugar.bind import bind_program
from aeon.sugar.inductives import infer_inductive_rforall_decls, expand_inductive_decls
from aeon.sugar.induction import expand_induction
from aeon.sugar.typeclasses import expand_typeclasses
from aeon.sugar.instance_registry import InstanceRegistry
from aeon.verification.constructor_registry import ConstructorRegistry, clear_constructor_registry
from aeon.utils.name import fresh_counter
from lark.exceptions import UnexpectedToken, UnexpectedCharacters, VisitError
from surface_ast_differential import encode
from module_differential import parse_error


def oracle(r):
    old = fresh_counter.counter
    fresh_counter.counter = 0
    session = CompilationSession()
    out = []
    try:
        with session.activate():
            for step in r["steps"]:
                if step.get("clear_registry", False):
                    clear_constructor_registry()
                try:
                    p = parse_main_program(step["source"], filename="test.ae")
                    imported = []
                    for i, s in enumerate(step.get("imported", [])):
                        imported.extend(parse_main_program(s, filename=f"import{i}.ae").inductive_decls)
                    for phase in step["phases"]:
                        if phase == "induction":
                            p = expand_induction(p, imported)
                        elif phase == "bind":
                            p = bind_program(p, [], expand_classes=False)
                        elif phase == "classes":
                            p = expand_typeclasses(p)
                        elif phase == "infer":
                            p = infer_inductive_rforall_decls(p)
                        elif phase == "expand":
                            p = expand_inductive_decls(p)
                        else:
                            raise AssertionError(phase)
                    result = {"ast": encode(p)}
                except (UnexpectedToken, UnexpectedCharacters, VisitError, AeonError) as e:
                    result = parse_error(e)
                except (TypeError, ValueError, KeyError) as e:
                    result = {"error": type(e).__name__, "message": str(e)}
                except AssertionError:
                    result = {"error": "AssertionError"}
                registry = session.state(ConstructorRegistry)
                cls = session.state(InstanceRegistry)
                out.append(
                    {
                        "result": result,
                        "registry": {f.name: deepcopy(getattr(registry, f.name)) for f in fields(registry)},
                        "typeclasses": {
                            "classes": {k: encode(v) for k, v in cls.classes.items()},
                            "instances": {k: encode(v) for k, v in cls.instances.items()},
                        },
                        "fresh": str(fresh_counter.counter),
                    }
                )
    finally:
        fresh_counter.counter = old
    return out


def corpus():
    root = Path(__file__).resolve().parents[2]
    inductive_pattern = re.compile(r"(?m)(?:^|;)\s*inductive\s+")
    induction_pattern = re.compile(r"\binduction\s+\w+\s+with")
    programs = []
    ind_proofs = []
    # Restrict to actual declarations/induction, not comments in generated
    # benchmark files. Include source test literals and concatenations.
    filenames = (
        "match_inductive_test.py",
        "inductive_measure_test.py",
        "smt_datatype_test.py",
        "datatype_relations_test.py",
        "inductive_refinement_test.py",
        "theorem_syntax_test.py",
        "recursive_reflection_test.py",
        "elaboration_diagnostics_test.py",
        "liquidhaskell_compatibility_test.py",
        "typeclass_test.py",
    )
    for filename in filenames:
        path = root / "tests" / filename
        if not path.exists():
            continue
        tree = ast.parse(path.read_text())
        constants = {
            n.targets[0].id: n.value.value
            for n in tree.body
            if isinstance(n, ast.Assign)
            and len(n.targets) == 1
            and isinstance(n.targets[0], ast.Name)
            and isinstance(n.value, ast.Constant)
            and isinstance(n.value.value, str)
        }

        def string_expr(n):
            if isinstance(n, ast.Constant) and isinstance(n.value, str):
                return n.value
            if isinstance(n, ast.Name):
                return constants.get(n.id)
            if isinstance(n, ast.BinOp) and isinstance(n.op, ast.Add):
                a, b = string_expr(n.left), string_expr(n.right)
                return a + b if a is not None and b is not None else None
            return None

        for n in ast.walk(tree):
            s = string_expr(n)
            if s and inductive_pattern.search(s):
                programs.append(s)
            if s and induction_pattern.search(s):
                ind_proofs.append(s)
    for path in (
        sorted(root.glob("aeon/libraries/**/*.ae"))
        + sorted(root.glob("examples/syntax/**/*.ae"))
        + sorted(root.glob("examples/benchmarks/equational_reasoning/**/*.ae"))
    ):
        s = path.read_text()
        if inductive_pattern.search(s):
            programs.append(s)
        if induction_pattern.search(s):
            ind_proofs.append(s)
    nat = """inductive Nat
| zero : {x:Nat | size x = 0}
| succ (n:Nat) : {x:Nat | size x = size n + 1}
+ size (n:Nat) : Int
"""
    tree = """inductive Tree
| leaf : {x:Tree | size x = 1}
| node (l:Tree) (r:Tree) : {x:Tree | size x = size l + size r + 1}
+ size (t:Tree) : Int
"""
    programs += [
        "",
        "def main:Int:=1;",
        nat,
        tree,
        nat + tree,
        nat.replace("size x = 0", "0 = size x").replace("size x = size n + 1", "(size n + 1 = size x) && true"),
        nat.replace("size x = size n + 1", "size x = size n + size n + 1"),
        nat.replace("size x = 0", "size x = true"),
        nat.replace("size x = 0", "size x = 123456789012345678901234567890 + -123456789012345678901234567890"),
        nat.replace("size x = 0", "size x = 1"),
        nat.replace("size x = size n + 1", "size x = 1"),
        nat.replace("size x = size n + 1", "size x = f n + 1"),
        "inductive Box | mk : {v:Box | p v}",
        "inductive Box a | mk (x:{v:a | p v}) : {r:Box a | p r}",
        "inductive Box a | mk (x:{v:a | p v}) : {r:Box a | q r}",
        "inductive Box | mk (x:Int):{r:Box | p r}; def p(b:Box):Bool:=true;",
        "inductive Box forall <p:Int -> Bool> | mk (x:Int):Box<p>",
        "inductive Box forall <p:Int -> Bool> | mk (x:Int):Box{|p|}",
        "inductive Box forall <p:Int -> Bool> | mk (x:Int):Box{|q|}",
        "inductive Box forall <p:Int -> Bool> | empty:Box{|p|} | mk(x:Int):Box",
        "inductive Triple forall <r:Int -> Int -> Bool> forall <s:Int -> Int -> Bool> | mk(x:Int):Triple{|s|}{|r|}",
        "inductive Triple forall <r:Int -> Int -> Bool> forall <s:Int -> Int -> Bool> | mk(x:Int):Triple{|r|}{|s|}",
        "inductive Box forall <p:Int -> Bool> | mk (x:Int):Box<q>",
        "inductive Box forall <p:Int -> Bool> | empty:Box<p> | mk(x:Int):Box",
        "inductive P a b forall <p:a -> Bool> forall <q:b -> Bool> | mk(x:a)(y:b):P a b {|p|} {|q|}",
        "inductive Pair a b | mk (borrow x:a) (1 y:b):Pair a b",
        "inductive H (f:(B -> B)) | mk (x:f Int):H f",
        "class Eq (a:B) where eq:(x:a)->(y:a)->Bool; instance : Eq Int where eq x y:=true;",
        "inductive Nat | zero:Nat | succ(n:Nat):Nat",
    ]

    def step(source, phases, imported=(), clear=False):
        return {"source": source, "phases": phases, "imported": list(imported), "clear_registry": clear}

    def req(*steps):
        return {"op": "inductive_pipeline", "steps": list(steps)}

    for source in dict.fromkeys(programs):
        for phases in (["infer"], ["expand"], ["infer", "expand"], ["bind", "infer", "expand"]):
            yield req(step(source, phases))
        if "class " in source or "instance " in source:
            yield req(step(source, ["bind", "classes", "infer", "expand"]))
    list_lib = (root / "aeon/libraries/List.ae").read_text()
    local = (
        nat.replace("+ size (n: Nat)", "+ structuralRank (n: Nat)")
        if "+ size (n: Nat)" in nat
        else nat.replace("size", "structuralRank")
    )
    ind_proofs.extend(
        [
            """inductive Nat a |zero:Nat a |succ(n:Nat a):Nat a + structuralRank(n:Nat a):Int
theorem self (n:Nat Int):n=n:=by
  induction n with
  | zero => smt
  | succ x ih => smt
""",
            local
            + """theorem self (n:Nat):n=n:=by
  induction n with
  | zero => smt
  | succ x ih => smt
""",
            nat
            + """theorem self (n:Nat):n=n decreasing_by [Nat.size n]:=by
  induction n with
  | zero => smt
  | succ x ih => smt
""",
            nat
            + """theorem self (n:Nat):n=n:=by
  induction n with
  | zero => smt
  | succ x ih => smt
""",
            local
            + """theorem self (n:Nat):n=n:=by
  induction n with
  | zero => smt
  | succ x => smt
""",
            local
            + """theorem self (n:Nat):n=n:=by
  induction n with
  | wrong => smt
""",
            """theorem wrong (n:Int):n=n:=by
  induction n with
  | zero => smt
""",
            """theorem wrong (n:Unknown):n=n:=by
  induction n with
  | zero => smt
""",
            """import List;
theorem self (xs:List Int)(y:Int):xs=xs:=by
  induction xs with
  | nil => smt
  | cons h t ih => smt
""",
        ]
    )
    for src in dict.fromkeys(ind_proofs):
        imported = [list_lib] if "import List" in src else []
        yield req(step(src, ["induction"], imported))
        yield req(step(src, ["induction", "bind", "infer", "expand"], imported))
    # Session registry reuse is deliberately separate from proof success.
    # Same type re-registration does not clear unrelated field entries or
    # older measures unless clear_constructor_registry is explicitly called.
    yield req(
        step(nat, ["expand"]),
        step(tree, ["expand"]),
        step("inductive Nat | zero:Nat", ["expand"]),
        step("type Nat;", ["infer", "expand"], clear=True),
        step(nat, ["bind", "infer", "expand"]),
    )
    yield req(
        step(nat + tree, ["expand"]),
        step(nat.replace("size x = 0", "size x = 1"), ["expand"]),
        step(nat, ["expand"], clear=True),
    )
