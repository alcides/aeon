"""Actual runtime contract behavior on independent checked source files.

The native binary runs outside the checkout with Python absent from PATH.
Compare real source CLI verdict, blame, predicate, location and observed
output. Normalize only fresh binder ids, as in the check-mode harness.
"""

import argparse
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

from native_check_cli import alpha_diagnostic

REPO = Path(__file__).resolve().parents[2]


def cases():
    successes = [
        ("pure", "def inc(i:Int):{v:Int | v>i}:=i+1; def main(u:Int):Unit:=print (inc 3);", (), "4\n"),
        ("alias", "def inc(i:Int):{v:Int | v>i}:=i+1; def main(u:Int):Unit:=print (inc 3);", ("--contracts",), "4\n"),
        (
            "native-constant-good",
            'def limit:Int:=5; def good:{v:Int | v>limit}:=native "6"; def main(u:Int):Unit:=print good;',
            (),
            "6\n",
        ),
        (
            "uninterpreted",
            'def p:(x:Int)->Bool:=uninterpreted; def bad(i:Int):{v:Int | p v}:=native "i"; def main(u:Int):Unit:=print (bad 4);',
            (),
            "4\n",
        ),
        (
            "float-division-skipped",
            'def bad(i:Float):{v:Float | v / 2.0 > 0.0}:=native "i"; def main(u:Int):Unit:=print (bad (0.0 - 1.0));',
            (),
            "-1.0\n",
        ),
        ("erased", 'def main(u:Int):Unit:=let 0 ghost:Int:=native "1/0" in print u;', (), "1\n"),
        (
            "array-callback",
            "import Array; def main(u:Int):Unit:=print (Array.consume Array.sum (Array.map (fun x=>x+1) #[1,2,3]));",
            (),
            "9\n",
        ),
        (
            "curried",
            "def f(x:Int)(y:{v:Int | v>x}):{r:Int | r>x}:=y; def main(u:Int):Unit:=let low:=f 0 in let high:=f 10 in let p:=print (low 5) in print (high 11);",
            (),
            "5\n11\n",
        ),
        (
            "reflected",
            "def p(x:Int):Bool:=x>0; def f(x:{v:Int | v>0}):{v:Int | p v}:=x; def main(u:Int):Unit:=print (f 5);",
            (),
            "5\n",
        ),
        (
            "mutual",
            """
mutual
  def even(n:{x:Int | x>=0}):Bool decreasing_by [n]:=if n=0 then true else odd (n-1);
  def odd(n:{x:Int | x>=0}):Bool decreasing_by [n]:=if n=0 then false else even (n-1);
end
def main(u:Int):Unit:=print (even 6);
""",
            (),
            "True\n",
        ),
    ]
    failures = [
        (
            "native-result",
            'def bad_abs(i:Int):{v:Int | v>=0}:=native "i - 10"; def main(a:Int):Int:=bad_abs 5;',
            "callee",
            "bad_abs",
        ),
        (
            "dependent-return",
            'def bad(i:Int)(j:Int):{v:Int | v>i+j}:=native "i + j - 1"; def main(u:Int):Int:=bad 5 3;',
            "callee",
            "bad",
        ),
        (
            "dependent-param",
            'def f(x:Int)(y:{v:Int | v>x}):Int:=y; def main(u:Int):Int:=f 10 (native "5");',
            "caller",
            "f",
        ),
        ("caller", 'def f(x:{v:Int | v>0}):Int:=x; def main(u:Int):Int:=f (native "-1");', "caller", "f"),
        (
            "lexical",
            'def limit:Int:=10; def bad(i:Int):{v:Int | v>limit}:=native "i"; def main(u:Int):Int:=bad 5;',
            "callee",
            "bad",
        ),
        (
            "annotation",
            'def f(i:Int):Int:=((native "i - 10"):{v:Int | v>i}); def main(u:Int):Int:=f 5;',
            "callee",
            "<annotation>",
        ),
        ("value-binding", 'def bad:{v:Int | v>0}:=native "-1"; def main(u:Int):Int:=bad;', "callee", "bad"),
        ("local-binding", 'def main(u:Int):Int:=let bad:{v:Int | v>0}:=native "-1" in bad;', "callee", "bad"),
        ("mutual-binding", 'mutual def bad:{v:Int | v>0}:=native "-1"; end def main(u:Int):Int:=bad;', "callee", "bad"),
        (
            "callback-parameter",
            'def use(f:(x:{v:Int | v>0})->Int):Int:=native "f(-1)"; def main(u:Int):Int:=use (fun x=>x);',
            "callee",
            "use",
        ),
        (
            "callback-result",
            'def use(f:(x:Int)->{v:Int | v>0}):Int:=f 1; def main(u:Int):Int:=use (fun x=>native "-1");',
            "caller",
            "use",
        ),
        (
            "callback-partial",
            'def use(n:Int)(f:(x:{v:Int | v>n})->Int):Int:=native "f(5)"; def main(u:Int):Unit:=let low:=use 0 in let high:=use 10 in let p:=print (low (fun x=>x)) in print (high (fun x=>x));',
            "callee",
            "use",
        ),
        (
            "recursive-wrap",
            'def recur(x:{v:Int | v>=0}):Int:=if x=0 then 0 else native "recur(-1)"; def main(u:Int):Int:=recur 1;',
            "caller",
            "recur",
        ),
        (
            "shadowed-predicate",
            'def p(x:Int):Bool:=x>0; def f(x:Int):{v:Int | p v}:=native "-1"; def p(x:Int):Bool:=true; def main(u:Int):Int:=f 5;',
            "callee",
            "f",
        ),
        (
            "nested-predicate-violation",
            'def p(x:Int):{v:Bool | v=true}:=native "False"; def f(x:Int):{v:Int | p v}:=native "x"; def main(u:Int):Int:=f 1;',
            "callee",
            "p",
        ),
    ]
    return successes, failures


def verify(binary, native_only=False, source_only=False):
    with tempfile.TemporaryDirectory(prefix="aeon-native-contract-installed-") as root:
        base = Path(root)
        executable = base / "prefix/bin/aeon-native"
        executable.parent.mkdir(parents=True)
        if not source_only:
            shutil.copy2(binary, executable)
        shutil.copytree(
            REPO / "aeon/libraries",
            base / "prefix/share/aeon/libraries",
            ignore=shutil.ignore_patterns("*.aec", "__pycache__"),
        )
        project = base / "project"
        project.mkdir()
        common = dict(os.environ)
        common.pop("AEONPATH", None)
        common.pop("AEON_NATIVE_LIBRARIES", None)
        native_env = {**common, "PATH": "/nonexistent"}

        def run(name, text, flags, source=False):
            path = project / f"{name}.ae"
            path.write_text(text)
            exe = [sys.executable, "-m", "aeon"] if source else [str(executable)]
            proc = subprocess.run(
                [*exe, str(path), *flags],
                cwd=project,
                env=common if source else native_env,
                capture_output=True,
                encoding="utf-8",
                timeout=120,
            )
            return proc.returncode, proc.stdout, proc.stderr

        successes, failures = cases()
        counts = {"exact_success": 0, "blame": 0, "disabled": 0, "unsupported": 0}
        for name, text, flags, output in successes:
            flags = flags or ("--runtime-verification",)
            value = run(name, text, flags, source=source_only)
            assert value[0:2] == (0, output), (name, value)
            if not source_only and not native_only:
                assert value == run(name, text, flags, source=True), (name, value)
            counts["exact_success"] += 1
            print(name, value, flush=True)

        for name, text, blame, binding in failures:
            flags = ("--runtime-verification",)
            value = run(name, text, flags, source=source_only)
            assert value[0] == 16 and f"Contract violation (blame: {blame}): binding '{binding}'" in value[1], (
                name,
                value,
            )
            if name == "callback-partial":
                assert value[1].startswith("5\n"), (name, value)
            if not source_only and not native_only:
                ref = run(name, text, flags, source=True)
                assert (value[0], alpha_diagnostic(value[1]), value[2]) == (ref[0], alpha_diagnostic(ref[1]), ref[2]), (
                    name,
                    value,
                    ref,
                )
            counts["blame"] += 1
            print(name, value, flush=True)
            # Do not run recursive-wrap without contracts: source would
            # recurse on the intentionally dishonest callback forever.
            if name not in ("recursive-wrap",):
                disabled = run(name, text, (), source=source_only)
                assert disabled[0] == 0, (name, disabled)
                if not source_only and not native_only:
                    assert disabled == run(name, text, (), source=True), (name, disabled)
                counts["disabled"] += 1

        # A source-supported but unported host global in a refinement
        # callable must not be silently skipped as an Unevaluable predicate.
        text = 'def p(x:Int):Bool:=native "abs(x) > 0"; def f(i:Int):{v:Int | p v}:=native "i"; def main(u:Int):Unit:=print (f 3);'
        flags = ("--runtime-verification",)
        if not source_only:
            native = run("unsupported-provider", text, flags)
            assert native[0] == 16 and "UnsupportedNative" in native[2], native
        if not native_only:
            assert run("unsupported-provider", text, flags, source=True) == (0, "3\n", "")
        counts["unsupported"] += 1
        print(f"Native installed runtime contract CLI: {counts}; zero mismatches")


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("--binary", type=Path)
    p.add_argument("--native-only", action="store_true")
    p.add_argument("--source-only", action="store_true")
    args = p.parse_args()
    if not args.source_only and args.binary is None:
        p.error("--binary required unless --source-only")
    verify(args.binary, args.native_only, args.source_only)
