"""A native constructor must not introduce assumptions about its inputs."""

import pytest

from aeon.compilation.compile import compile_and_link_program, compile_program
from aeon.errors import ConstructorRefinementError
from aeon.sugar.ast_helpers import st_top
from tests.driver import check_compile


@pytest.mark.parametrize(
    "proof",
    [
        """def bogus (n:Int) : {v:Int | v = 0} :=
               let b := Box.mk n in n""",
        """def bogus (n:Int) : {v:Int | false} :=
               let b := Box.mk 42 in n""",
    ],
)
def test_constructor_cannot_prove_false(proof):
    source = f"""inductive Box
| mk (m:Int) : {{p:Box | m = 0}}
{proof}
def main (args:Int) : Int := bogus 42
"""
    errors = compile_and_link_program(source, use_cache=False)[-1]
    assert len(errors) == 1
    assert isinstance(errors[0], ConstructorRefinementError)
    assert errors[0].constructor == "Box.mk"
    assert errors[0].position().start == (2, 1)


@pytest.mark.parametrize(
    "predicate",
    [
        "false",
        "value p = m && m = 0",
        "value p = value p + 1",
        "value p = m && Box.value p = m + 1",
        "value p = other p && other p = value p + 1",
        "value p = 0 || m = 1",
        "value p = (if m = 0 then 0 else value p + 1)",
        "value p = m && value p >= 0",
        "p != p",
    ],
)
def test_invalid_measure_equations_are_rejected_even_when_unused(predicate):
    source = f"""inductive Box
| mk (m:Int) : {{p:Box | {predicate}}}
+ value (b:Box) : Int
+ other (b:Box) : Int
def main (args:Int) : Int := 0
"""
    errors = compile_and_link_program(source, use_cache=False)[-1]
    assert len(errors) == 1
    assert isinstance(errors[0], ConstructorRefinementError)


def test_constructor_measure_equations_still_prove_client_contracts():
    source = """
inductive Chain
| end : {c:Chain | !present c && count c = 0}
| link (x:Int) (tail:Chain) : {c:Chain | present c && x = first c && count c = count tail + 1}
+ present (c:Chain) : Bool
+ count (c:Chain) : {n:Int | n >= 0}
+ first (c:Chain) : Int

def singleton (x:Int) : {c:Chain | Chain.present c && Chain.first c = x && Chain.count c = 1} :=
    Chain.link x Chain.end

def main (args:Int) : Int := 0
"""
    assert check_compile(source, st_top)
    assert not check_compile(source.replace("Chain.count c = 1", "Chain.count c = 2"), st_top)


@pytest.mark.parametrize(
    "signature",
    [
        "mk : {p:{q:Box | false} | true}",
        "mk : {p:Box | value p = 1}\n+ value (p:Box) : {v:Int | v = 0}",
        "mk : {p:Box | r p}",
        "mk : Box\n+ value (p:Box) : {v:Int | false}",
        "mk (n:Int) : {p:Box | value p = n}\n+ value (p:Box) : {v:Int | v >= 0}",
    ],
)
def test_invalid_constructor_declarations_in_library_modules(signature):
    _, errors = compile_program(f"inductive Box\n| {signature}\n", is_main=False, use_cache=False)
    assert len(errors) == 1
    assert isinstance(errors[0], ConstructorRefinementError)


def test_field_preconditions_justify_extra_facts_and_measure_ranges():
    source = """
inductive Box
| mk (n:{x:Int | x >= 0}) : {p:Box | Box.value p >= 0 && value p = n}
+ value (p:Box) : {v:Int | v >= 0}

def main (args:Int) : Int := let b := Box.mk 1 in 0
"""
    assert check_compile(source, st_top)
    assert not check_compile(source.replace("Box.mk 1", "Box.mk (0 - 1)"), st_top)
