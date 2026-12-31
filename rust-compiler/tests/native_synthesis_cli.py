"""Compare the actual installed native synthesis CLI with the original CLI.

Only the original terminal's time-dependent progress lines are omitted. The
result mapping, lifted program, pretty output, exit and error are compared.
No native subprocess has Python on PATH. The source executes a separate
process and is never imported or called by the native binary.
"""

import argparse
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

REPO = Path(__file__).resolve().parents[2]


def without_progress(stdout):
    return "".join(
        line for line in stdout.splitlines(keepends=True) if not line.startswith(("# Synthesizing ", "# best t="))
    )


def verify(binary):
    with tempfile.TemporaryDirectory(prefix="aeon-native-synthesis-installed-") as root:
        base = Path(root)
        executable = base / "prefix/bin/aeon-native"
        executable.parent.mkdir(parents=True)
        shutil.copy2(binary, executable)
        shutil.copytree(
            REPO / "aeon/libraries",
            base / "prefix/share/aeon/libraries",
            ignore=shutil.ignore_patterns("*.aec", "__pycache__"),
        )
        project = base / "project"
        project.mkdir()
        (project / "Helper.ae").write_text("def inc(x:Int):Int:=x+1;", encoding="utf-8")
        common = dict(os.environ)
        common.pop("AEON_NATIVE_LIBRARIES", None)
        common.pop("AEONPATH", None)
        native_env = {**common, "PATH": "/nonexistent"}

        def run(name, program, flags, source=False):
            path = project / f"{name}.ae"
            path.write_text(program, encoding="utf-8")
            cmd = [sys.executable, "-m", "aeon"] if source else [str(executable)]
            proc = subprocess.run(
                [*cmd, str(path), *flags],
                cwd=project,
                env=common if source else native_env,
                capture_output=True,
                encoding="utf-8",
                timeout=120,
            )
            return proc.returncode, without_progress(proc.stdout) if source else proc.stdout, proc.stderr

        scalar = "def answer:{v:Int | v=3}:=?answer;"
        concrete = "def main(u:Int):Unit:=print 99;"
        function = "def f(x:{v:Int | v=3}):{v:Int | v=3}:=?answer; def main(u:Int):Unit:=print (f 3);"
        joint = "def f:{v:Int | v=3}:=?one; def g:{v:Bool | v=true}:=?two; def main(u:Int):Unit:=print f;"
        external = "def answer:{v:Int | v=3}:=?body; @require(answer=3) def benchmark:Bool:=true;"
        typeclass = (
            "class Convert (a:B) (b:B) where convert : (x:a) -> b; "
            "instance : Convert Int Bool where convert x := x>0; "
            "def f [Convert a b] (x:a):b:=?first;"
        )
        counts = {"exact": 0, "native_guard": 0}
        exact = [
            ("random", scalar, ("-s", "random_search", "--budget", "10", "--seed", "7"), 0, "?answer: 3"),
            ("fifo", scalar, ("-s", "enumerative", "--budget", "0"), 0, "?answer: 3"),
            ("random-zero", scalar, ("-s", "random_search", "--budget", "0"), 2, "unfilled holes: answer"),
            ("random-negative", scalar, ("-s", "random_search", "--budget", "-1"), 2, "unfilled holes: answer"),
            (
                "function",
                function,
                ("--synthesizer=random_search", "--budget=10", "--seed=7", "--synthesis-format=json"),
                0,
                '"?answer": "3"',
            ),
            (
                "joint",
                joint,
                ("-s", "random_search", "--budget", "10", "--seed", "7", "--synthesis-format", "json"),
                0,
                '"?two": "true"',
            ),
            (
                "external-random",
                external,
                ("-s", "random_search", "--budget", "10", "--seed", "7"),
                0,
                "?body: 3",
            ),
            (
                "invalid-require",
                "def answer:{v:Int | v=3}:=?body; @require(answer=4) def benchmark:Bool:=true;",
                ("-s", "enumerative", "--budget", "0"),
                2,
                "unfilled holes: body",
            ),
            (
                "imported-program",
                "import Helper; def answer:{v:Int | v=3}:=?body;",
                ("-s", "enumerative", "--budget", "0"),
                0,
                "?body: 3",
            ),
            ("external-fifo", external, ("-s", "enumerative", "--budget", "10"), 0, "?body: 3"),
            (
                "typeclass",
                typeclass,
                ("-s", "random_search", "--budget", "10", "--seed", "7", "--synthesis-format", "json"),
                0,
                '"?first": "convert _inst5 x"',
            ),
            (
                "bound-main",
                "def answer:{v:Int | v=3}:=?main;",
                ("-s", "random_search", "--budget", "10", "--seed", "7"),
                0,
                "?main: 3",
            ),
            (
                "bound-main-zero",
                "def answer:{v:Int | v=3}:=?main;",
                ("-s", "random_search", "--budget", "0"),
                2,
                "unfilled holes: main",
            ),
            ("joint-zero", joint, ("-s", "random_search", "--budget", "0"), 2, "unfilled holes: one"),
            (
                "unicode-json",
                'def answer:{v:String | v="é😀"}:=?answer;',
                ("-s", "enumerative", "--budget", "0", "--synthesis-format", "json"),
                0,
                r"\u00e9\ud83d\ude00",
            ),
            ("no-main", scalar, ("-s", "enumerative", "--budget", "0", "-n"), 0, "?answer: 3"),
            ("large-seed", scalar, ("-s", "random_search", "--seed", "-1208925819614629174706176"), 0, "?answer: 3"),
            ("no-holes", concrete, ("-s", "enumerative"), 2, "No holes to synthesize."),
            ("no-holes-budget", concrete, ("--budget=0",), 2, "No holes to synthesize."),
            ("no-holes-equals", concrete, ("--synthesizer=enumerative",), 0, "99\n"),
            ("check-precedes-search", scalar, ("-s", "random_search", "--budget", "0", "--check"), 0, ""),
        ]
        for name, program, flags, status, evidence in exact:
            native = run(name, program, flags)
            source = run(name, program, flags, source=True)
            assert native == source, (name, native, source)
            assert native[0] == status and evidence in native[1] + native[2], (name, native)
            if status == 0 and evidence.startswith(("?", '"?')):
                assert "Synthesized:\n#str\n" in native[1] and "\n#pprint\n" in native[1], native
                assert not any(line in ("3", "99") for line in native[1].splitlines()), native
            counts["exact"] += 1
            print(f"synthesis exact: {name}", flush=True)

        # These are specifically documented incomplete native entrypoints,
        # not claims that the Python source has the same limitation.
        guards = [
            ("unsupported-default", scalar, ("--budget", "1"), "Unsupported native synthesizer: tdsyn_enumerative"),
            ("unsupported-backend", scalar, ("-s", "smt"), "Unsupported native synthesizer: smt"),
            (
                "contracts",
                scalar,
                ("-s", "random_search", "--runtime-verification"),
                "Native synthesis with runtime refinement contracts is not implemented",
            ),
            ("multi-fifo", joint, ("-s", "enumerative"), "multi-site ordinary enumeration"),
            ("bad-budget", scalar, ("-s", "random_search", "--budget", "x"), "Invalid synthesis budget"),
            ("bad-format", scalar, ("-s", "random_search", "--synthesis-format", "x"), "Invalid synthesis format"),
            (
                "deterministic",
                scalar,
                ("-s", "random_search", "--opcode-budget", "100"),
                "Unsupported native CLI option",
            ),
        ]
        for name, program, flags, evidence in guards:
            native = run(name, program, flags)
            assert native[0] == 16 and native[1] == "" and evidence in native[2], (name, native)
            counts["native_guard"] += 1
        print(f"Native installed synthesis CLI: {counts}; zero comparison-contract mismatches")


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--binary", required=True, type=Path)
    verify(parser.parse_args().binary.resolve())
