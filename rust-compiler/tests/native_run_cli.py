"""Normal installed native CLI parity, on independently compiled .ae files.

The same files go through the native binary (Python absent from PATH)
and the real original Aeon CLI. The native CLI never calls the oracle.
Guard cases separately verify that unsupported modes cannot succeed.
"""

import argparse
import os
from pathlib import Path
import re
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
    (project / "EffectA.ae").write_text("def effect:{v:Unit | print 7=unit}:=unit; def value:Int:=41;")
    (project / "EffectB.ae").write_text(
        "import EffectA; def effectB:{v:Unit | print 8=unit}:=unit; def value:Int:=EffectA.value+1;"
    )
    # Exact complete stdout/stderr/exit, independently from the reference.
    programs = [
        ("hello", 'def main(u:Int):Unit:=print "Hello World";', (), "Hello World\n"),
        ("argument", "def main(u:Int):Unit:=print u;", (), "1\n"),
        ("argument-no-main", "def main(u:Int):Unit:=print u;", ("-n",), "1\n"),
        ("discard", "def main(u:Int):Int:=42;", (), ""),
        ("no-main-effects", "def value:Unit:=print 12; def f(x:Int):Int:=x+1;", ("--no-main",), "12\n"),
        (
            "bigint",
            "def main(u:Int):Unit:=print (9007199254740993 + 1208925819614629174706176);",
            (),
            "1208925828621828429447169\n",
        ),
        ("int-floor", "def main(u:Int):Unit:=let p:=print ((0-7)/3) in print (7%(0-3));", (), "-3\n-2\n"),
        ("unicode", 'def identity(x:a):a:=x; def main(u:Int):Unit:=print (identity "é😀");', (), "é😀\n"),
        (
            "float",
            "def main(u:Int):Unit:=let p:=print (0.1 + 0.2) in print (toFloat 42);",
            (),
            "0.30000000000000004\n42.0\n",
        ),
        ("if", 'def main(u:Int):Unit:=if u=1 then print "yes" else print "no";', (), "yes\n"),
        ("curried", "def add(x:Int)(y:Int):Int:=x+y; def main(u:Int):Unit:=let f:=add 30 in print (f 12);", (), "42\n"),
        (
            "recursive",
            "def sum(n:{v:Int | v>=0}):Int:=if n=0 then 0 else n+(sum (n-1)); def main(u:Int):Unit:=print (sum 10);",
            (),
            "55\n",
        ),
        (
            "mutual",
            """
mutual
  def even(n:{x:Int | x>=0}):Bool decreasing_by [n]:=if n=0 then true else odd (n-1);
  def odd(n:{x:Int | x>=0}):Bool decreasing_by [n]:=if n=0 then false else even (n-1);
end
def main(u:Int):Unit:=let p:=print (even 7) in print (odd 7);
""",
            (),
            "False\nTrue\n",
        ),
        ("erased", 'def main(u:Int):Unit:=let 0 ghost:Int:=native "1/0" in print "erased";', (), "erased\n"),
        ("imports", "import Counter as C; def main(u:Int):Unit:=print (C.inc 41);", (), "42\n"),
        ("aeonpath", "import Extra; def main(u:Int):Unit:=print (Extra.value+1);", (), "42\n"),
        ("list-length", "import List; def main(u:Int):Unit:=print (List.length [1,2,3]);", (), "3\n"),
        ("list-map", "import List; def main(u:Int):Unit:=print (List.sum (List.map (fun x=>x+1) [1,2,3]));", (), "9\n"),
        (
            "list-tuple",
            "import List; def main(u:Int):Unit:=print (List.reversed [1,2,3]);",
            (),
            "('List_cons', 3, ('List_cons', 2, ('List_cons', 1, ('List_nil',))))\n",
        ),
        ("typeclass", "open Copy; def main(u:Int):Unit:=print (duplicate 5);", (), "5\n"),
        ("math", "import Math; def main(u:Int):Unit:=print Math.PI;", (), "3.141592653589793\n"),
        ("local-native", 'def pass(x:Int):Int:=native "x"; def main(u:Int):Unit:=print (pass 7);', (), "7\n"),
        ("scalar-native", 'def main(u:Int):Unit:=print (native "1+2" : Int);', (), "3\n"),
        (
            "llvm-actual",
            "@llvm\ndef f(x:Int):Int:=x+1; def main(u:Int):Unit:=print (f 2147483647);",
            (),
            "-2147483648\n",
        ),
        (
            "backend-disabled",
            "@llvm(llvm:=false)\ndef f(x:Int):Int:=x+1; def main(u:Int):Unit:=print (f u);",
            (),
            "2\n",
        ),
        ("gpu-disabled", "@gpu(gpu:=false)\ndef f(x:Int):Int:=x+1; def main(u:Int):Unit:=print (f u);", (), "2\n"),
        ("after-typecheck", "@after_typecheck\ndef f(x:Int):Int:=x+1; def main(u:Int):Unit:=print (f u);", (), "2\n"),
        ("fold", "def effect:{v:Unit | print 7=unit}:=unit; def main(u:Int):Unit:=print 8;", (), "7\n8\n"),
        ("fold-imports", "import EffectB; def main(u:Int):Unit:=print EffectB.value;", (), "7\n7\n8\n42\n"),
        ("contracts-check", "def main(u:Int):Unit:=print u;", ("--runtime-verification", "--check"), ""),
        ("contracts-alias-check", "def main(u:Int):Unit:=print u;", ("--contracts", "--check"), ""),
        (
            "array-borrow",
            "import Array; def main(u:Int):Unit:=let 1 arr:=#[5,9] in let n:=Array.length arr in print (n+(Array.consume Array.sum) arr);",
            (),
            "16\n",
        ),
        (
            "array-read",
            "import Array; def main(u:Int):Unit:=let 1 arr:=#[5,9] in let n:=Array.get arr 1 in let d:=Array.dispose arr in print n;",
            (),
            "9\n",
        ),
        (
            "array-map",
            "import Array; def main(u:Int):Unit:=let 1 arr:=#[5,9] in print (Array.consume Array.sum (Array.map (fun x=>x+1) arr));",
            (),
            "16\n",
        ),
        (
            "array-reduce",
            "import Array; def main(u:Int):Unit:=let 1 arr:=#[1,2,3] in print (Array.reduce (fun x=>fun a=>x-a) 0 arr);",
            (),
            "2\n",
        ),
        (
            "array-set",
            "import Array; def main(u:Int):Unit:=let 1 arr:=#[5,9] in print (Array.consume Array.sum (Array.set arr 1 7));",
            (),
            "12\n",
        ),
        (
            "array-empty",
            "import Array; def main(u:Int):Unit:=let 1 arr:=Array.mk_empty unit in let n:=Array.length arr in let d:=Array.dispose arr in print n;",
            (),
            "0\n",
        ),
        (
            "array-filter",
            "import Array; def main(u:Int):Unit:=print (Array.consume Array.sum (Array.filter (fun x=>x>1) #[1,2,3]));",
            (),
            "5\n",
        ),
        (
            "array-get-wrapper",
            "import Array; def main(u:Int):Unit:=print (Array.with_get (Array.get_at #[1,2] 0) (fun x=>fun a=>x+(Array.consume Array.sum) a));",
            (),
            "4\n",
        ),
        (
            "array-copy-wrapper",
            "import Array; def main(u:Int):Unit:=print (Array.with_pair (Array.copy #[1,2]) (fun a=>fun b=>(Array.consume Array.sum) a+(Array.consume Array.sum) b));",
            (),
            "6\n",
        ),
        (
            "array-copy-update",
            """import Array;
def main(u:Int):Unit:=print
  (Array.with_pair (Array.copy #[1,2]) (fun left=>fun right=>
   let 1 updated:=Array.set left 0 7 in
   let value:=Array.get right 0 in let d:=Array.dispose updated in
   let e:=Array.dispose right in value));
""",
            (),
            "1\n",
        ),
        (
            "array-mean",
            "import Array; def main(u:Int):Unit:=print (Array.consume Array.mean #[1.0,2.0,3.0]);",
            (),
            "2.0\n",
        ),
        (
            "array-zip",
            "import Array; def main(u:Int):Unit:=print (Array.consume Array.sum (Array.zipWith (fun x=>fun y=>x+y) #[1,2] #[7,9]));",
            (),
            "19\n",
        ),
        ("ndarray-reshape-example", (REPO / "examples/llvm/ndarray_reshape.ae").read_text(), (), "6\n"),
        (
            "ndarray-collectives",
            """import Array;
open NDArray
def main (u:Int):Unit :=
    let 1 arr := full2 2 3 2 in
    let 1 arr := arr.map (fun x=>x+u) in
    let 1 arr := arr.scan (fun a=>fun x=>a+x) 0 in
    let total := arr.reduce (fun a=>fun x=>a+x) 0 in
    let 1 flat := arr.to_1d in
    let 1 packed := flat.filter (fun x=>x>6) in
    let 1 values := packed.to_array in
    let v := (Array.consume Array.sum) values in
    print (total+v);
""",
            (),
            "117\n",
        ),
        (
            "ndarray-iterate",
            """import Array;
import ReadOnly;
open NDArray
def main (u:Int):Unit :=
    let 1 arr := full1 2 3 in
    let 1 arr := arr.iterate 3 0 (fun step => fun xs => fun output =>
        NDArray.map output (fun x=>((ReadOnly.read xs 0)+1))) in
    let n := arr.get1 0 in
    let _ := arr.discard in
    print n;
""",
            (),
            "6\n",
        ),
        (
            "ndarray-host-pipeline",
            (REPO / "examples/llvm/gpu/array_pipeline.ae").read_text().replace("@gpu\n", ""),
            (),
            "15426\n",
        ),
    ]
    for name, source, flags, output in programs:
        path = project / f"{name}.ae"
        path.write_text(source)
        yield name, path, flags, output


def verify(binary, native_only=False):
    with tempfile.TemporaryDirectory(prefix="aeon-native-run-installed-") as root:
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
        common = {**os.environ, "AEONPATH": str(base / "external")}
        common.pop("AEON_NATIVE_LIBRARIES", None)
        native_env = {**common, "PATH": "/nonexistent"}

        def run(path, flags=(), source=False):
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

        def file(name, src):
            path = project / f"{name}.ae"
            path.write_text(src)
            return path

        counts = {"exact": 0, "error_class": 0, "guard": 0, "cache": 0}
        for name, path, flags, output in cases(project):
            native = run(path, flags)
            assert native == (0, output, ""), (name, native)
            if not native_only:
                ref = run(path, flags, source=True)
                assert native == ref, (name, native, ref)
            counts["exact"] += 1
            print(f"run exact: {name}", flush=True)

        # Static failure must not execute a main, even if it includes print.
        for name, src in [
            ("refinement", "def main(u:Int):{r:Int | r>0}:=0;"),
            ("guard", "def f(x:{v:Int | v>0}):Int:=x; def main(u:Int):Unit:=let p:=print 73 in print (f 0);"),
        ]:
            path = file(name, src)
            native = run(path)
            assert native[0] == 13 and "Failed to prove" in native[1] and "73\n" not in native[1], native
            if not native_only:
                assert native == run(path, source=True), (name, native)
            counts["exact"] += 1

        # A dishonest explicit foreign signature can pass static checking;
        # the actual native arithmetic must still fail with the right runtime
        # exception class and output produced before this failure.
        path = file(
            "trusted-zero",
            'def pretend(x:Int):{r:Int | r>0}:=native "x"; def main(u:Int):Unit:=let p:=print 9 in print (10 / (pretend 0));',
        )
        native = run(path)
        assert native[0:2] == (1, "9\n") and native[2].startswith("ZeroDivisionError:"), native
        if not native_only:
            ref = run(path, source=True)
            assert ref[0:2] == native[0:2] and ref[2].splitlines()[-1].startswith("ZeroDivisionError:"), ref
        counts["error_class"] += 1

        guards = [
            (
                # Single closed scalar groups now reach actual synthesis (see
                # native_synthesis_cli); two objective-bearing mutual groups
                # remain a deliberate guard in implicit synthesis mode.
                "mutual-relational-multiple-groups",
                "mutual\n @example(f 0 = 3) def f(n:{v:Int|v>=0}):{v:Int|v=3} decreasing_by [n]:=?first;\n def g(n:{v:Int|v>=0}):{v:Int|v=2} decreasing_by [n]:=?second;\nend\n"
                "mutual\n def h(n:{v:Int|v>=0}):{v:Int|v=3} decreasing_by [n]:=?third;\n def j(n:{v:Int|v>=0}):{v:Int|v=2} decreasing_by [n]:=?fourth;\nend",
                (),
                "objective-bearing mutual search requires one closed mutual owner group",
                "",
                ("--check",),
                (0, "", ""),
            ),
            ("synthetic-main", "def f(x:Int):Int:=x+1;", (), "open holes: main", "", ("--check",), (0, "", "")),
            (
                "gpu",
                "@gpu\ndef f(x:Int):Int:=x+1; def main(u:Int):Unit:=print (f u);",
                (),
                "selected LLVM/GPU backend for f",
                "",
                ("--check",),
                (0, "", ""),
            ),
            (
                "foreign",
                'def main(u:Int):Unit:=let p:=print 9 in print (native "abs(-3)" : Int);',
                (),
                "UnsupportedNative",
                "9\n",
                (),
                (0, "9\n3\n", ""),
            ),
            (
                "property-mode",
                "def main(u:Int):Unit:=print u;",
                ("--test",),
                "Unsupported native CLI option",
                "",
                None,
                None,
            ),
        ]
        for name, src, flags, message, output, ref_flags, expected_ref in guards:
            path = file(name, src)
            native = run(path, flags)
            assert native[0:2] == (16, output) and message in native[2], (name, native)
            if not native_only and ref_flags is not None:
                assert run(path, ref_flags, source=True) == expected_ref, name
            counts["guard"] += 1

        # Warm artifact hits must still execute the actual imported runtime
        # body; no replay of purely compile-time output.
        file("CacheModule", "def effect:Unit:=print 19; def value:Int:=41;")
        path = file("cached-run", "import CacheModule; def main(u:Int):Unit:=print (CacheModule.value+1);")
        cache = base / "cache"
        flags = ("--cache-dir", str(cache), "--cache-stats")
        for expected_stats in ((0, 1, 1), (1, 0, 0)):
            native = run(path, flags)
            assert native[:2] == (0, "19\n42\n"), native
            m = re.fullmatch(r"Native artifact cache: hits=(\d+) misses=(\d+) writes=(\d+)\n", native[2])
            assert m and tuple(map(int, m.groups())) == expected_stats, native
            if not native_only:
                assert run(path, source=True) == (0, native[1], ""), native
            counts["cache"] += 1
        print(f"Native installed normal CLI: {counts}; zero mismatches")


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("--binary", required=True, type=Path)
    p.add_argument("--native-only", action="store_true")
    args = p.parse_args()
    verify(args.binary.resolve(), args.native_only)
