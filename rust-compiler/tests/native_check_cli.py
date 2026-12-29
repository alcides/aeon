"""Real outside-checkout native check-mode acceptance and process parity.

No Python process is delegated to by the Rust executable. The independent
reference is invoked separately on the same .ae files. The staged install
contains the native executable and actual packaged .ae libraries only.
"""

import argparse
import ast
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

REPO = Path(__file__).resolve().parents[2]


def cases(project):
    (project / "Counter.ae").write_text("def inc(n:Int):Int:=n+1;")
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
    for name, text, flags, expected, exact in values:
        path = project / f"{name}.ae"
        path.write_text(text)
        yield name, path, flags, expected, exact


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
        count, streams, mismatches = 0, 0, []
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
                if exact:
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
            if name == "no-execution" and (native.stdout or native.stderr):
                mismatches.append((name, "native ran user main", native.stdout, native.stderr))
        # Non-check invocation is rejected rather than silently typechecking.
        denied = subprocess.run(
            [str(executable), str(project / "good.ae")],
            cwd=project,
            env=native_env,
            capture_output=True,
            encoding="utf-8",
            timeout=30,
        )
        assert denied.returncode == 16 and "only --check" in denied.stderr
        print(
            f"Native installed --check: {count} file invocations; {streams} exact stream comparisons; {len(mismatches)} mismatches"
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
