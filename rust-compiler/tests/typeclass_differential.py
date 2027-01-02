"""Independent native/reference expansion and default binding of typeclasses."""

import ast
import re
from pathlib import Path
import surface_ast_differential


def corpus():
    programs = []
    declaration = re.compile(r"(?m)(?:^|;)\s*(?:class|instance)\s+")
    for req in surface_ast_differential.corpus():
        if req.get("domain", "program") == "program" and declaration.search(req["source"]):
            programs.append(req["source"])
    root = Path(__file__).resolve().parents[2]
    for filename in (
        "typeclass_test.py",
        "typeclass_higher_kinds_test.py",
        "typeclass_resolution_test.py",
        "synthesis_typeclasses_test.py",
    ):
        tree = ast.parse((root / "tests" / filename).read_text())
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
            source = string_expr(n)
            if source and declaration.search(source):
                programs.append(source)
    for path in sorted(root.glob("aeon/libraries/**/*.ae")) + sorted(root.glob("examples/**/*.ae")):
        data = path.read_text()
        if declaration.search(data):
            programs.append(data)
    eq = "class Eq (a:B) where eq:(x:a)->(y:a)->Bool;"
    inst = "instance : Eq Int where eq x y := x = y;"
    order = "class Ord (a:B) extends Eq a where lt:(x:a)->(y:a)->Bool;"
    ordinst = "instance : Ord Int where lt x y := x < y;"
    programs.extend(
        [
            "",
            "def f:Int:=1;",
            eq,
            eq + inst,
            eq + eq,
            order + eq + ordinst + inst,
            eq + order + inst + ordinst,
            "class A (a:B) extends B a where f:a; class B (a:B) extends A a where g:a;",
            "class A (a:B) extends Missing a where f:a;",
            "class A (a:B) extends Missing where f:a;",
            "class A (a:B) where f:a; " + "class B (a:B) extends A Int Bool where g:a;",
            "class A (a:B) where f:a; f:a;",
            "instance : Missing Int where f := 0;",
            eq + "instance : Eq Int Bool where eq x y := true;",
            eq + "instance : Eq Int where eq x y := true; eq x y := false;",
            eq + "instance : Eq Int where extra := 0; eq x y := true;",
            eq + "instance : Eq Int where extra := 0;",
            eq + "instance : Eq Int where",
            eq + inst + "instance : Eq Int where eq x y := false;",
            eq + "instance named : Eq Int where eq x y := true; instance named : Eq Bool where eq x y := false;",
            eq + "instance : Eq (List a) where eq x y := true; instance : Eq (List Int) where eq x y := false;",
            eq + "instance : Eq (List Int) where eq x y := true; instance : Eq (List Bool) where eq x y := false;",
            eq + "instance [Eq a] : Eq (List a) where eq x y := true;",
            eq + "instance : Eq Network where eq x y := true;",
            eq + "instance : Eq (Pair Int Network) where eq x y := true;",
            eq + "instance : Eq ((x:Int)->Int) where eq x y := true;",
            "class C (a:B) where f: forall b:B, (x:b)->b := fun x => x; instance : C Int where",
            "class C (a:B) where f:(borrow x:a)->(1 y:a)->a; instance : C Int where f x y := x;",
            "class H (f:(B -> B)) where h:(x:f Int)->Int; instance : H List where h x := 0;",
        ]
    )
    for source in dict.fromkeys(programs):
        for bind in (False, True):
            yield {"op": "parse_surface_ast", "source": source, "expand_classes": True, "bind": bind}
