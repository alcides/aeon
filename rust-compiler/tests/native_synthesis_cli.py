"""Compare the actual installed native synthesis CLI with the original CLI.

Only the original terminal's progress display (including changing Pareto
fronts, which depend on wall-time) is omitted. The
result mapping, lifted program, pretty output, exit and error are compared.
No native subprocess has Python on PATH. The source executes a separate
process and is never imported or called by the native binary.
"""

import argparse
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

REPO = Path(__file__).resolve().parents[2]


def without_progress(stdout):
    return "".join(
        line
        for line in stdout.splitlines(keepends=True)
        if not line.startswith(("# Synthesizing ", "# best t=", "# pareto t=", "# final t=", "#   "))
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
        common.pop("AEON_SEED", None)
        native_env = {**common, "PATH": "/nonexistent"}

        def run(name, program, flags, source=False, env_seed=None):
            path = project / f"{name}.ae"
            path.write_text(program, encoding="utf-8")
            cmd = [sys.executable, "-m", "aeon"] if source else [str(executable)]
            proc = subprocess.run(
                [*cmd, str(path), *flags],
                cwd=project,
                env={**(common if source else native_env), **({"AEON_SEED": env_seed} if env_seed is not None else {})},
                capture_output=True,
                encoding="utf-8",
                timeout=120,
            )
            if source and name == "tdsyn-require":
                assert "#   []  3" in proc.stdout, proc.stdout
            if source and name == "tdsyn-size":
                assert "#   [1.0]  3" in proc.stdout or "#   [1]  3" in proc.stdout, proc.stdout
            if source and name == "tdsyn-cnf":
                assert "#   [1.0]  true" in proc.stdout, proc.stdout
            if source and name == "tdsyn-require-search":
                assert "#   []  true" in proc.stdout and "#   []  false" not in proc.stdout, proc.stdout
            if source and name == "tdsyn-property-nonzero":
                assert "#   [4.0]  3" in proc.stdout, proc.stdout
            if source and name == "tdsyn-example-nonzero":
                assert "#   [1.0]  3" in proc.stdout, proc.stdout
            if source and name in ("tdsyn-partial-many", "fifo-partial-many"):
                # The source proceeds to a later independent owner even
                # though the first owner retains its second open hole.
                assert "# Synthesizing ?first" in proc.stdout and "# Synthesizing ?third" in proc.stdout
                assert "# Synthesizing ?second" not in proc.stdout
            if source and name == "fifo-failed-site":
                assert "# Synthesizing ?first" in proc.stdout and "# Synthesizing ?second" in proc.stdout
            if source and name in ("tdsyn-singleton-mutual", "fifo-singleton-mutual"):
                assert proc.stdout.index("# Synthesizing ?second") < proc.stdout.index("# Synthesizing ?first")
            if source and name == "mutual-tdsyn-invalid-stubs":
                assert proc.stdout.count("# Synthesizing ?first (budget=1.0s)") == 3, proc.stdout
                assert proc.stdout.count("# Synthesizing ?second (budget=1.0s)") == 3, proc.stdout
            if source and name == "mutual-fifo-stub-recovery":
                assert proc.stdout.count("# Synthesizing ?first (budget=1.0s)") == 2, proc.stdout
                assert proc.stdout.count("# Synthesizing ?second (budget=1.0s)") == 2, proc.stdout
            if source and name in ("mutual-mixed-tdsyn", "mutual-mixed-fifo"):
                order = [
                    proc.stdout.index(f"# Synthesizing ?{h}") for h in ("solo", "first", "second", "third", "fourth")
                ]
                assert order == sorted(order), proc.stdout
            if source and name == "mutual-mixed-tdsyn":
                assert "# Synthesizing ?first (budget=1.6666666666666667s)" in proc.stdout
            if source and name in ("mutual-partial-tdsyn", "mutual-partial-fifo"):
                assert "# Synthesizing ?extra" not in proc.stdout, proc.stdout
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
        counts = {"exact": 0, "rejected_mutual": 0, "native_guard": 0}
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
        # These now exercise actual AeonDriver.synth -> synthesize_holes
        # -> _synthesize_one with the real TDSyn and EvaluationPool, rather than
        # reconstructing its callbacks in the source differential fixture.
        exact.extend(
            [
                ("tdsyn-implicit", scalar, (), 0, "?answer: 3"),
                ("tdsyn-default", scalar, ("--budget", "10"), 0, "?answer: 3"),
                ("tdsyn-eager", scalar, ("-s", "tdsyn_enumerative", "--budget", "10", "--seed", "7"), 0, "?answer: 3"),
                ("tdsyn-lazy", function, ("-s", "tdsyn", "--tdsyn-expansion=lazy", "--budget", "10"), 0, "?answer: 3"),
                ("tdsyn-random", scalar, ("-s", "tdsyn_random", "--budget", "10", "--seed", "7"), 0, "?answer: 3"),
                (
                    "tdsyn-random-lazy",
                    scalar,
                    ("-s", "tdsyn_random", "--tdsyn-expansion", "lazy", "--budget", "10"),
                    0,
                    "?answer: 3",
                ),
                ("tdsyn-backward", scalar, ("-s", "tdsyn_backward", "--budget", "10"), 0, "?answer: 3"),
                (
                    "tdsyn-backward-lazy",
                    scalar,
                    ("-s", "tdsyn_backward", "--tdsyn-expansion", "lazy", "--budget", "10"),
                    0,
                    "?answer: 3",
                ),
                (
                    "tdsyn-zero",
                    scalar,
                    ("--budget", "0"),
                    2,
                    "TDSynSynthesizer: no valid candidate found within budget",
                ),
                (
                    "tdsyn-negative",
                    scalar,
                    ("--budget", "-1"),
                    2,
                    "TDSynSynthesizer: no valid candidate found within budget",
                ),
                ("tdsyn-no-main", scalar, ("--budget", "10", "-n"), 0, "?answer: 3"),
                ("tdsyn-import", "import Helper; def answer:{v:Int | v=3}:=?body;", ("--budget", "10"), 0, "?body: 3"),
                ("tdsyn-typeclass", typeclass, ("--budget", "10", "--synthesis-format=json"), 0, "convert _inst"),
                ("tdsyn-linear", "def f(1 x:Int):Int:=?body;", ("--budget", "10"), 0, "?body: x"),
                (
                    "tdsyn-recursive-ctx",
                    "def f(n:{v:Int|v>=0}):{v:Int|v=0} decreasing_by [n] := ?body;",
                    ("--budget", "10"),
                    0,
                    "?body: 0",
                ),
                ("tdsyn-bool", "def f:{v:Bool|v=true}:=?body;", ("--budget", "10"), 0, "?body: true"),
                ("tdsyn-require", external, ("--budget", "4", "--seed", "7"), 0, "?body: 3"),
                (
                    "tdsyn-require-rejected",
                    "def answer:{v:Int | v=3}:=?body; @require(answer=4) def benchmark:Bool:=true;",
                    ("--budget", "2"),
                    2,
                    "TDSynSynthesizer: no valid candidate found within budget",
                ),
                (
                    "tdsyn-require-error",
                    '@require(native "1 // 0 == 0") def f:{v:Int|v=1}:=?h;',
                    ("--budget", "3"),
                    2,
                    "TDSynSynthesizer: no valid candidate found within budget",
                ),
                ("tdsyn-size", "@minimize_size " + scalar, ("--budget", "4"), 0, "?answer: 3"),
                (
                    "tdsyn-cnf",
                    "@bounded_cnf(0) @minimize_size def f(x:Bool):{v:Bool|v=true}:=?body;",
                    ("--budget", "4"),
                    0,
                    "?body: true",
                ),
                (
                    "tdsyn-require-search",
                    "def f:Bool:=?body; @require(f) def benchmark:Bool:=true;",
                    ("--budget", "4"),
                    0,
                    "?body: true",
                ),
                # Optimizers rank these finite nonzero scores; they are not hard
                # specifications. Both actual CLIs must return the typed literal.
                (
                    "tdsyn-property-nonzero",
                    "def f(x:Int):{v:Int|v=3}:=?body; @property(4) def p(x:Int):Bool:=f x = 4;",
                    ("--budget", "4"),
                    0,
                    "?body: 3",
                ),
                (
                    "tdsyn-example-nonzero",
                    "@example(f 0 = 4) def f(x:Int):{v:Int|v=3}:=?body;",
                    ("--budget", "4"),
                    0,
                    "?body: 3",
                ),
            ]
        )
        independent = "def f:{v:Int|v=3}:=?first; def g:{v:Bool|v=true}:=?second;"
        same = "def f:{v:Int|v=3}:=?same; def g:{v:Bool|v=true}:=?same;"
        partial = "def f(x:{v:Int|v=1}):Int:=let a:= (?first:{v:Int|v=1}) in (a+(?second:{v:Int|v=2}));"
        partial_many = partial + " def g:{v:Bool|v=true}:=?third;"
        failed_site = "def f:{v:Int|v=3 && v=4}:=?first; def g:{v:Bool|v=true}:=?second;"
        multi_goal = "def f:{v:Int|v=3}:=?first; @minimize_size def g:{v:Bool|v=true}:=?second;"
        multi_prop = independent + " @property(4) def p(x:Int):Bool:=f = x;"
        multi_require = "def f:{v:Int|v=3}:=?first; @require(f=3) def g:{v:Bool|v=true}:=?second;"
        multi_cnf = "@bounded_cnf(1) def f:Bool:=?first; def g:Bool:=?second;"
        multi_typeclass = typeclass + " def g [Convert a b] (x:a):b:=?second;"
        singleton_mutual = (
            "mutual\n"
            "  def f(n:{v:Int|v>=0}):{v:Int|v=3} decreasing_by [n] := ?first;\n"
            "  def fixed(n:{v:Int|v>=0}):{v:Int|v=1} decreasing_by [n] := 1;\n"
            "end\ndef g:{v:Bool|v=true}:=?second;"
        )
        mutual = (
            "mutual\n"
            "  def f(n:{v:Int|v>=0}):{v:Int|v=3} decreasing_by [n] := ?first;\n"
            "  def g(n:{v:Int|v>=0}):{v:Int|v=2} decreasing_by [n] := ?second;\n"
            "end"
        )
        mutual_valid = mutual.replace("v=3", "v>=0").replace("v=2", "v>=0")
        mutual_partial = (
            "mutual "
            "def f(n:{v:Int|v>=0}):Int decreasing_by [n] := let a:= (?first:{v:Int|v=0}) in (a+(?extra:{v:Int|v=0})); "
            "def g(n:{v:Int|v>=0}):{v:Int|v>=0} decreasing_by [n] := ?second; end"
        )
        mutual_mixed = (
            mutual_valid
            + "\ndef solo:{v:Bool|v=true}:=?solo;\n"
            + mutual_valid.replace("def f(", "def h(")
            .replace("def g(", "def j(")
            .replace("?first", "?third")
            .replace("?second", "?fourth")
        )
        mutual_adt = "inductive Choice | a : Choice | b : Choice | c : Choice\n" + mutual_valid.replace(
            "):{v:Int|v>=0}", "):Choice"
        )
        mutual_scalars = (
            "mutual def f(n:{v:Int|v>=0}):Float decreasing_by [n] := ?float; "
            "def g(n:{v:Int|v>=0}):String decreasing_by [n] := ?string; "
            "def h(n:{v:Int|v>=0}):Bool decreasing_by [n] := ?boolean; end"
        )
        mutual_relational = (
            "mutual @example(f 0 = true) def f(n:{v:Int|v>=0}):Bool decreasing_by [n] := ?first; "
            "def g(n:{v:Int|v>=0}):Bool decreasing_by [n] := ?second; end"
        )
        mutual_closed = (
            "mutual @example(f 0=true) def f(n:{v:Int|v>=0}):{r:Bool|r=true} decreasing_by [n] := ?first; "
            "@example(g 0=false) def g(n:{v:Int|v>=0}):{r:Bool|r=false} decreasing_by [n] := ?second; end "
            "@property(3) def p(b:Bool):Bool := f 0 != g 0;"
        )
        mutual_rejected = mutual_closed.replace("f 0 != g 0", "false")
        mutual_open_examples = mutual_relational + " def solo:Bool:=?solo;"
        mutual_non_scalar = "inductive Choice | a : Choice | b : Choice\n" + mutual_relational.replace(
            "def g(n:{v:Int|v>=0}):Bool", "def g(n:{v:Int|v>=0}):Choice"
        )
        mutual_multi_example_groups = (
            mutual_relational
            + "\n"
            + mutual_valid.replace("def f(", "def h(")
            .replace("def g(", "def j(")
            .replace("?first", "?third")
            .replace("?second", "?fourth")
        )
        objective_error = (
            "Unsupported synthesis goal: This backend cannot evaluate objectives or properties over multiple open holes"
        )
        cnf_error = "Unsupported synthesis goal: multiple @bounded_cnf holes require a joint synthesizer"
        # Actual source entrypoint, no reconstruction of selectors/callbacks:
        # independent owners all use the original program, and only the
        # first hole of each owner is synthesized. Source prints no completed
        # program while even one original hole remains.
        exact.extend(
            [
                ("tdsyn-independent", independent, (), 0, "?second: true"),
                ("tdsyn-independent-main", joint, ("--budget", "10"), 0, "?two: true"),
                ("tdsyn-independent-no-main", independent, ("-n", "--budget", "10"), 0, "?second: true"),
                (
                    "tdsyn-independent-lazy",
                    independent,
                    ("-s", "tdsyn", "--tdsyn-expansion", "lazy", "--budget", "10"),
                    0,
                    "?second: true",
                ),
                ("tdsyn-independent-random", independent, ("-s", "tdsyn_random", "--budget", "10"), 0, "?second: true"),
                (
                    "tdsyn-independent-random-lazy",
                    independent,
                    ("-s", "tdsyn_random", "--tdsyn-expansion", "lazy", "--budget", "10"),
                    0,
                    "?second: true",
                ),
                (
                    "tdsyn-independent-backward",
                    independent,
                    ("-s", "tdsyn_backward", "--tdsyn-expansion", "lazy", "--budget", "10"),
                    0,
                    "?second: true",
                ),
                ("fifo-independent", joint, ("-s", "enumerative", "--budget", "10"), 0, "?two: true"),
                ("fifo-independent-zero", independent, ("-s", "enumerative", "--budget", "0"), 0, "?second: true"),
                (
                    "tdsyn-independent-zero",
                    independent,
                    ("--budget", "0"),
                    2,
                    "TDSynSynthesizer: no valid candidate found within budget",
                ),
                ("tdsyn-same-spelling", same, ("--budget", "10"), 0, "?same: true"),
                (
                    "fifo-same-spelling-json",
                    same,
                    ("-s", "enumerative", "--budget", "10", "--synthesis-format=json"),
                    0,
                    '"?same": "true"',
                ),
                ("tdsyn-partial", partial, ("--budget", "10"), 2, "unfilled holes: second"),
                ("fifo-partial", partial, ("-s", "enumerative", "--budget", "10"), 2, "unfilled holes: second"),
                ("tdsyn-partial-many", partial_many, ("--budget", "10"), 2, "unfilled holes: second"),
                (
                    "fifo-partial-many",
                    partial_many,
                    ("-s", "enumerative", "--budget", "10"),
                    2,
                    "unfilled holes: second",
                ),
                ("fifo-failed-site", failed_site, ("-s", "enumerative", "--budget", "0"), 2, "unfilled holes: first"),
                ("tdsyn-multi-goal", multi_goal, ("--budget", "10"), 2, objective_error),
                ("fifo-multi-goal", multi_goal, ("-s", "enumerative", "--budget", "10"), 2, objective_error),
                ("tdsyn-multi-require", multi_require, ("--budget", "10"), 2, objective_error),
                ("fifo-multi-require", multi_require, ("-s", "enumerative", "--budget", "10"), 2, objective_error),
                ("tdsyn-multi-property", multi_prop, ("--budget", "10"), 2, objective_error),
                ("fifo-multi-property", multi_prop, ("-s", "enumerative", "--budget", "10"), 2, objective_error),
                ("tdsyn-multi-cnf", multi_cnf, ("--budget", "10"), 2, cnf_error),
                ("fifo-multi-cnf", multi_cnf, ("-s", "enumerative", "--budget", "10"), 2, cnf_error),
                ("tdsyn-multi-typeclass", multi_typeclass, ("--budget", "10"), 0, "?second:"),
                ("fifo-multi-typeclass", multi_typeclass, ("-s", "enumerative", "--budget", "10"), 0, "?second:"),
                (
                    "tdsyn-multi-linear",
                    "def f(1 x:Int):Int:=?first; def g(1 y:Int):Int:=?second;",
                    ("--budget", "10"),
                    0,
                    "?second: f y",
                ),
                ("tdsyn-singleton-mutual", singleton_mutual, ("--budget", "10", "--seed", "7"), 0, "?first: 3"),
                ("fifo-singleton-mutual", singleton_mutual, ("-s", "enumerative", "--budget", "10"), 0, "?first: 3"),
                ("mutual-tdsyn-valid", mutual_valid, ("--budget", "0"), 0, "?second: 0"),
                ("mutual-fifo-valid", mutual_valid, ("-s", "enumerative", "--budget", "0"), 0, "?second: 0"),
                ("mutual-tdsyn-invalid-stubs", mutual, ("--budget", "0"), 2, "unfilled holes: first"),
                ("mutual-fifo-stub-recovery", mutual, ("-s", "enumerative", "--budget", "0"), 0, "?second: 2"),
                ("mutual-partial-tdsyn", mutual_partial, ("--budget", "0"), 2, "unfilled holes: extra"),
                (
                    "mutual-partial-fifo",
                    mutual_partial,
                    ("-s", "enumerative", "--budget", "0"),
                    2,
                    "unfilled holes: extra",
                ),
                ("mutual-mixed-tdsyn", mutual_mixed, ("--budget", "10"), 0, "?fourth: 0"),
                ("mutual-mixed-fifo", mutual_mixed, ("-s", "enumerative", "--budget", "0"), 0, "?fourth: 0"),
                ("mutual-mixed-zero-tdsyn", mutual_mixed, ("--budget", "0"), 2, "budget"),
                ("mutual-adt-tdsyn", mutual_adt, ("--budget", "0"), 0, "?second: Choice_a"),
                ("mutual-adt-fifo", mutual_adt, ("-s", "enumerative", "--budget", "0"), 0, "?second: Choice_a"),
                ("mutual-tdsyn-random", mutual_valid, ("-s", "tdsyn_random", "--budget", "0"), 0, "?second: 0"),
                (
                    "mutual-tdsyn-random-lazy",
                    mutual_valid,
                    ("-s", "tdsyn_random", "--tdsyn-expansion", "lazy", "--budget", "0"),
                    0,
                    "?second: 0",
                ),
                (
                    "mutual-tdsyn-lazy",
                    mutual_valid,
                    ("-s", "tdsyn", "--tdsyn-expansion", "lazy", "--budget", "0"),
                    0,
                    "?second: 0",
                ),
                (
                    "mutual-tdsyn-enumerative-lazy",
                    mutual_valid,
                    ("-s", "tdsyn_enumerative", "--tdsyn-expansion", "lazy", "--budget", "0"),
                    0,
                    "?second: 0",
                ),
                (
                    "mutual-tdsyn-backward-lazy",
                    mutual_valid,
                    ("-s", "tdsyn_backward", "--tdsyn-expansion", "lazy", "--budget", "0"),
                    0,
                    "?second: 0",
                ),
                ("mutual-scalars-tdsyn", mutual_scalars, ("--budget", "0"), 0, "?boolean: true"),
                ("mutual-scalars-fifo", mutual_scalars, ("-s", "enumerative", "--budget", "0"), 0, "?boolean: true"),
                # Former normal-CLI guard: this now reaches real search.
                # Invalid refinement stubs fail all three rounds; compare the
                # actual source/native unfilled result rather than the old guard.
                (
                    "mutual-example-invalid-stubs",
                    mutual.replace("def f(", "@example(f 0 = 3) def f("),
                    ("--budget", "0"),
                    2,
                    "unfilled holes: first",
                ),
                ("mutual-open-examples-tdsyn", mutual_open_examples, ("--budget", "1"), 2, objective_error),
                ("mutual-closed-fifo", mutual_closed, ("-s", "enumerative", "--budget", "6"), 0, "?second: false"),
                ("mutual-closed-tdsyn", mutual_closed, ("--budget", "6"), 0, "?second: false"),
            ]
        )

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

        # AeonDriver sets the configured seed after constructing the TDSyn
        # instance. AEON_SEED still controls the persistent expansion RNG.
        # This is deliberately separate from the per-walk/Pareto seed.
        seed_flags = ("--budget", "10", "--seed", "7")
        seed_program = "def f:Bool:=?body;"
        native = run("tdsyn-factory-seed", seed_program, seed_flags, env_seed="4")
        source = run("tdsyn-factory-seed", seed_program, seed_flags, source=True, env_seed="4")
        assert native == source and native[0] == 0 and "?body: false" in native[1], (native, source)
        counts["exact"] += 1
        print("synthesis exact: tdsyn-factory-seed", flush=True)

        multi_seed = "inductive Choice | a : Choice | b : Choice | c : Choice\ndef f:Choice:=?first; def g:Choice:=?second; def h:Choice:=?third;"
        native = run("tdsyn-shared-factory-seed", multi_seed, seed_flags, env_seed="4")
        source = run("tdsyn-shared-factory-seed", multi_seed, seed_flags, source=True, env_seed="4")
        assert native == source and native[0] == 0, (native, source)
        assert "?first: Choice_b" in native[1] and "?second: f" in native[1] and "?third: Choice_a" in native[1], native
        counts["exact"] += 1
        print("synthesis exact: tdsyn-shared-factory-seed", flush=True)

        # The source CLI displays a genuine fallback as a solution even
        # when its independent whole-program gate rejected all three rounds.
        # Native returns a failure, makes the candidate-only status explicit,
        # and never emits a completed program. Verify the actual source
        # candidate mapping separately from this intentionally stricter status.
        for backend in ("enumerative", "tdsyn_enumerative"):
            for fmt in ("default", "json"):
                name = f"mutual-rejected-{backend}-{fmt}"
                flags = ("-s", backend, "--budget", "6", "--synthesis-format", fmt)
                native = run(name, mutual_rejected, flags)
                source = run(name, mutual_rejected, flags, source=True)
                assert source[0] == 0 and "Synthesized:" in source[1] and not source[2], (name, source)
                assert (
                    native[0] == 2 and native[2] == "Mutual synthesis rejected by the joint gate: PropertyRejected\n"
                ), (name, native)
                assert native[1].startswith("Rejected mutual candidate holes:\n"), native
                assert "Synthesized:" not in native[1] and "#pprint" not in native[1], native
                source_mapping = source[1].split("Synthesized holes:\n", 1)[1].split("Synthesized:\n", 1)[0].strip()
                native_mapping = native[1].split("Rejected mutual candidate holes:\n", 1)[1].strip()
                if fmt == "json":
                    assert (
                        json.loads(source_mapping)
                        == json.loads(native_mapping)
                        == {"?first": "true", "?second": "false"}
                    )
                else:
                    assert source_mapping == native_mapping == "?first: true\n?second: false"
                counts["rejected_mutual"] += 1
                print(f"synthesis rejected mapping: {name}", flush=True)

        # These are specifically documented incomplete native entrypoints,
        # not claims that the Python source has the same limitation.
        guards = [
            (
                "mutual-non-scalar-tdsyn",
                mutual_non_scalar,
                ("--budget", "1"),
                "objective-bearing mutual search requires scalar stubs and ordinary goals",
            ),
            ("bad-expansion", scalar, ("--tdsyn-expansion", "other"), "Invalid TDSyn expansion"),
            ("unsupported-backend", scalar, ("-s", "smt"), "Unsupported native synthesizer: smt"),
            (
                "contracts",
                scalar,
                ("-s", "random_search", "--runtime-verification"),
                "Native synthesis with runtime refinement contracts is not implemented",
            ),
            (
                "mutual-multiple-example-groups-fifo",
                mutual_multi_example_groups,
                ("-s", "enumerative"),
                "objective-bearing mutual search requires one closed mutual owner group",
            ),
            (
                "mutual-non-scalar-fifo",
                mutual_non_scalar,
                ("-s", "enumerative"),
                "objective-bearing mutual search requires scalar stubs and ordinary goals",
            ),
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
