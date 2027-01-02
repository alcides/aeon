"""Real outside-checkout native check-mode acceptance and process parity.

No Python process is delegated to by the Rust executable. The independent
reference is invoked separately on the same .ae files. The staged install
contains the native executable and actual packaged .ae libraries only.
"""

import argparse
import ast
import os
import re
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

REPO = Path(__file__).resolve().parents[2]


def cases(project):
    (project / "Counter.ae").write_text("def inc(n:Int):Int:=n+1;")
    (project / "Decorated.ae").write_text('@doc("library")\n@llvm\ndef inc(n:Int):Int:=n+1;')
    (project / "BadProvider.ae").write_text("def bad:{r:Int | r > 0}:=0;")
    (project / "EffectA.ae").write_text("def effect:{v:Unit | print 7=unit}:=unit; def value:Int:=41;")
    (project / "EffectB.ae").write_text(
        "import EffectA; def effectB:{v:Unit | print 8=unit}:=unit; def value:Int:=EffectA.value+1;"
    )
    (project / "EffectC.ae").write_text("def effectC:{v:Unit | print 9=unit}:=unit; def value:Int:=1;")
    external = project.parent / "external"
    external.mkdir()
    (external / "Extra.ae").write_text("def value:Int:=41;")
    source = ast.parse((REPO / "tests/theorem_syntax_test.py").read_text())
    induction = ast.literal_eval(
        next(n for n in source.body if isinstance(n, ast.FunctionDef) and n.name == "test_list_induction").body[0].value
    )
    # name, actual source, flags, expected exit, exact stream parity
    values = [
        ("good", "def main(u:Int):{r:Int | r=42}:=42;", [], 0, True),
        ("hole", "def main(u:Int):Int:=?answer;", [], 0, True),
        ("no-main", "def f(x:Int):Int:=x+1;", ["--no-main"], 0, True),
        ("no-execution", "def main(u:Int):Unit:=print 987654321;", [], 0, True),
        ("imports", "import Counter as C; def main(u:Int):Int:=C.inc 41;", [], 0, True),
        ("aeonpath", "import Extra; def main(u:Int):Int:=Extra.value+1;", [], 0, True),
        ("installed-list", "import List; def main(u:Int):Int:=List.length [1,2,3];", [], 0, True),
        ("installed-math", "import Math; def main(u:Int):Float:=Math.PI;", [], 0, True),
        ("induction", induction, ["--no-main"], 0, True),
        ("induction-bad", induction.replace("simp [ih]", "exact ?unfinished"), ["--no-main"], 16, True),
        (
            "literal-theorem",
            "def make(x:{v:Int | v=3}):{p:Unit | true}:=unit; theorem witness:true:=by (constructor; choose_literal);",
            ["--no-main"],
            0,
            True,
        ),
        ("refinement", "def main(u:Int):{r:Int | r>0}:=0;", [], 13, False),
        ("type", "def main(u:Int):Int:=true;", [], 5, False),
        ("name", "def main(u:Int):Int:=missing;", [], 8, False),
        ("missing-import", "import Missing; def main(u:Int):Int:=0;", [], 4, True),
        ("syntax", "def main(u:Int):Int:=;", [], 3, True),
        ("linearity", "def main(u:Int):Int:=let 1 x:=u in 0;", [], 12, False),
        ("strict", "def mul(x:Int)(y:Int):{r:Int | r=x*y}:=x*y;", ["--strict-decidable", "--no-main"], 15, True),
        ("warn", "def mul(x:Int)(y:Int):{r:Int | r=x*y}:=x*y;", ["--no-main"], 0, True),
        ("precondition", "def f(x:{v:Int | v>0}):Int:=x; def g:{v:Int | f 0>0}:=0;", ["--no-main"], 13, False),
    ]
    values.extend(
        [
            (
                "array-borrow",
                "import Array; def main(_:Int):Int:=let 1 arr:=#[5,9] in let n:=Array.length arr in n+(Array.consume Array.sum) arr;",
                [],
                0,
                True,
            ),
            (
                "array-unused",
                "import Array; def main(_:Int):Int:=let 1 arr:=#[5,9] in Array.length arr;",
                [],
                12,
                False,
            ),
            ("denser-smoke", (REPO / "examples/benchmarks/denser/smoke.ae").read_text(), ["--no-main"], 0, True),
            (
                "probabilistic-good",
                (REPO / "examples/probabilistic/normal_below_7_good.ae").read_text(),
                ["--no-main"],
                0,
                True,
            ),
            (
                "probabilistic-bad",
                (REPO / "examples/probabilistic/normal_below_7_bad.ae").read_text(),
                ["--no-main"],
                13,
                False,
            ),
        ]
    )
    values.extend(
        [
            ("core-after", "@after_typecheck\ndef f(x:Int):Int:=x+1; def main(u:Int):Int:=f u;", [], 0, True),
            (
                "core-llvm-no-execution",
                "@llvm(debug:=true,cache:=true)\ndef f(x:Int):Int:=x+1; def main(u:Int):Unit:=print (f u);",
                [],
                0,
                True,
            ),
            (
                "core-gpu",
                '@gpu(target:="cuda",block_size:=128,thread_count:=32)\ndef f(x:Int):Int:=x+1; def main(u:Int):Int:=f u;',
                [],
                0,
                True,
            ),
            ("core-import", "import Decorated as D; def main(u:Int):Int:=D.inc 41;", [], 0, True),
            (
                "core-assertion",
                "@after_typecheck(1)\ndef f(x:Int):Int:=x+1; def main(u:Int):Int:=f u;",
                [],
                1,
                "assertion",
            ),
            (
                "core-assertion-on-link",
                "@after_typecheck(1)\ndef f(x:Int):{r:Int | r>x}:=x; def main(u:Int):Int:=f u;",
                [],
                1,
                "assertion",
            ),
            (
                "comparison-zero",
                "def divide (n:Int) (d:{v:Int | v != 0}):Int := n / d;\ndef main (_:Int):Int := divide 12 0;",
                ["--no-main"],
                13,
                True,
            ),
            (
                "comparison-range",
                "def index (i:{v:Int | 0 <= v && v < 12}):Int := i;\ndef main (_:Int):Int := index 12;",
                ["--no-main"],
                13,
                True,
            ),
            (
                "comparison-float",
                "def split (f:{v:Float | 0.0 < v && v < 1.0}):Float := f;\ndef main (_:Int):Float := split 1.0;",
                ["--no-main"],
                13,
                True,
            ),
            (
                "comparison-disjunction",
                "def outside (x:{v:Int | v < 0 || v > 10}):Int := x; def test:Int := outside (5);",
                ["--no-main"],
                13,
                True,
            ),
            (
                "comparison-symbolic",
                "def shift (input:{v:Int | v >= 4}):{r:Int | r >= input + 3} := input + 2;",
                ["--no-main"],
                13,
                "alpha",
            ),
            (
                "comparison-boolean",
                "def need (b:{v:Bool | v}):Bool := b; def wrong:Bool := need false;",
                ["--no-main"],
                13,
                "alpha",
            ),
            ("comparison-import", "import BadProvider; def main(u:Int):Int:=BadProvider.bad;", [], 13, True),
            (
                "comparison-unicode",
                'def need(s:{v:String | v="ready"}):String:=s; def wrong:String:=need "é😀";',
                ["--no-main"],
                13,
                "alpha",
            ),
            ("fold-deps", "import EffectB; def main(u:Int):Int:=EffectB.value;", [], 0, True),
            (
                "fold-order",
                "import EffectA; import EffectC; def main(u:Int):Int:=EffectA.value+EffectC.value;",
                [],
                0,
                True,
            ),
            (
                "fold-order-reversed",
                "import EffectC; import EffectA; def main(u:Int):Int:=EffectA.value+EffectC.value;",
                [],
                0,
                True,
            ),
            (
                "fold-assertion",
                "import EffectA; @after_typecheck(1)\ndef f(x:Int):Int:=x; def main(u:Int):Int:=f u;",
                [],
                1,
                "assertion",
            ),
        ]
    )
    for name, text, flags, expected, exact in values:
        path = project / f"{name}.ae"
        path.write_text(text)
        yield name, path, flags, expected, exact


def alpha_diagnostic(text):
    """Normalize only generated numeric binder IDs on explicitly chosen
    symbolic cases. Preserve distinct binders and every repeated occurrence,
    goal/witness values, Unicode, whitespace, and actual file coordinates.
    """
    seen = {}
    counts = {}

    def rename(match):
        base, ident = match.groups()
        key = (base, ident)
        if key not in seen:
            counts[base] = counts.get(base, 0) + 1
            seen[key] = counts[base]
        return f"{base}<binder{seen[key]}>"

    return re.sub(r"([A-Za-z_][A-Za-z0-9_]*)([⁰¹²³⁴⁵⁶⁷⁸⁹]+)", rename, text)


def check(binary, compare=True):
    with tempfile.TemporaryDirectory(prefix="aeon-native-installed-") as root:
        base = Path(root)
        bin_dir = base / "prefix" / "bin"
        bin_dir.mkdir(parents=True)
        executable = bin_dir / "aeon-native"
        shutil.copy2(binary, executable)
        shutil.copytree(
            REPO / "aeon/libraries",
            base / "prefix/share/aeon/libraries",
            ignore=shutil.ignore_patterns("*.aec", "__pycache__"),
        )
        project = base / "project"
        project.mkdir()
        common = {**os.environ, "AEONPATH": str(base / "external")}
        common.pop("AEON_NATIVE_LIBRARIES", None)
        native_env = {**common, "PATH": "/nonexistent"}
        count, streams, alpha_streams, assertion_streams, mismatches = 0, 0, 0, 0, []
        for name, path, flags, expected, exact in cases(project):
            args = [str(path), "--check", *flags]
            native = subprocess.run(
                [str(executable), *args],
                cwd=project,
                env=native_env,
                capture_output=True,
                encoding="utf-8",
                timeout=120,
            )
            count += 1
            if native.returncode != expected:
                mismatches.append(
                    (name, "native exit", expected, native.returncode, native.stdout[:500], native.stderr[:500])
                )
            if compare:
                source = subprocess.run(
                    [sys.executable, "-m", "aeon", *args],
                    cwd=project,
                    env=common,
                    capture_output=True,
                    encoding="utf-8",
                    timeout=120,
                )
                if source.returncode != expected or source.returncode != native.returncode:
                    mismatches.append(
                        (
                            name,
                            "source exit",
                            source.returncode,
                            native.returncode,
                            source.stdout[:500],
                            source.stderr[:500],
                        )
                    )
                if exact == "assertion":
                    assertion_streams += 1
                    # Source raises an uncaught Python assertion; the native
                    # process returns the same exit class and actual message
                    # without a Python runtime/traceback.
                    if source.stdout != native.stdout or source.stderr.splitlines()[-1] != native.stderr.strip():
                        mismatches.append(
                            (name, "assertion", source.stdout, native.stdout, source.stderr[-500:], native.stderr)
                        )
                elif exact == "alpha":
                    alpha_streams += 1
                    if (alpha_diagnostic(source.stdout), source.stderr) != (
                        alpha_diagnostic(native.stdout),
                        native.stderr,
                    ):
                        mismatches.append(
                            (name, "alpha streams", source.stdout, native.stdout, source.stderr, native.stderr)
                        )
                elif exact:
                    streams += 1
                    actual_stdout = native.stdout
                    if name == "missing-import":
                        # The standalone install must report its actual
                        # resource search path, not the reference checkout.
                        installed = str(base / "prefix/share/aeon/libraries")
                        assert installed in actual_stdout and str(REPO / "aeon/libraries") not in actual_stdout
                        actual_stdout = actual_stdout.replace(installed, str(REPO / "aeon/libraries"))
                    if (source.stdout, source.stderr) != (actual_stdout, native.stderr):
                        mismatches.append(
                            (
                                name,
                                "streams",
                                source.stdout[:1000],
                                native.stdout[:1000],
                                source.stderr[:1000],
                                native.stderr[:1000],
                            )
                        )
                elif native.returncode:
                    # Preserve the actual error's source span/header at
                    # this stage; full VC display and detailed advice are
                    # not claimed equivalent yet.
                    src_header = next((x for x in source.stdout.splitlines() if x.startswith(">>> ")), None)
                    native_header = next((x for x in native.stdout.splitlines() if x.startswith(">>> ")), None)
                    if src_header != native_header:
                        mismatches.append((name, "header", src_header, native_header))
            expected_output = {
                "fold-deps": "7\n7\n8\n",
                "fold-order": "9\n7\n9\n7\n",
                "fold-order-reversed": "7\n9\n7\n9\n",
                "fold-assertion": "7\n7\n",
            }
            if name in expected_output and native.stdout != expected_output[name]:
                mismatches.append((name, "observed compile-time output", expected_output[name], native.stdout))
            if name in {"no-execution", "core-llvm-no-execution"} and (native.stdout or native.stderr):
                mismatches.append((name, "native ran user main", native.stdout, native.stderr))
        # The same verified print program actually runs without --check.
        executed = subprocess.run(
            [str(executable), str(project / "no-execution.ae")],
            cwd=project,
            env=native_env,
            capture_output=True,
            encoding="utf-8",
            timeout=30,
        )
        assert (executed.returncode, executed.stdout, executed.stderr) == (0, "987654321\n", "")
        print(
            f"Native installed --check: {count} file invocations; {streams} exact stream comparisons; "
            f"{alpha_streams} binder-only normalized and {assertion_streams} assertion-message comparisons; {len(mismatches)} mismatches"
        )
        for m in mismatches:
            print(m)
        if mismatches:
            raise AssertionError(mismatches)


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("--binary", required=True, type=Path)
    p.add_argument("--native-only", action="store_true")
    args = p.parse_args()
    check(args.binary.resolve(), not args.native_only)
