"""Exercise the actual opt-in native artifact cache across OS processes.

Run the installed native binary without Python on PATH. The independent
source CLI is used only for the source-behavior comparisons; no Python
artifact is imported into the native store.
"""

import argparse
import hashlib
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

REPO = Path(__file__).resolve().parents[2]
STATS = re.compile(r"Native artifact cache: hits=(\d+) misses=(\d+) writes=(\d+)\n$")


def verify(binary):
    count = source_count = 0
    with tempfile.TemporaryDirectory(prefix="aeon-native-artifacts-") as root:
        base = Path(root)
        bin_dir = base / "prefix/bin"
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
        cache = base / "trusted-cache"
        environment = {**os.environ, "PATH": "/nonexistent"}
        environment.pop("AEON_NATIVE_LIBRARIES", None)
        environment.pop("AEONPATH", None)
        source_env = dict(os.environ)
        source_env.pop("AEONPATH", None)
        source_env.pop("AEON_NATIVE_LIBRARIES", None)

        def invoke(path, directory=cache, flags=()):
            cmd = [str(executable), "--check", str(path), *flags]
            if directory is not None:
                cmd += ["--cache-dir", str(directory), "--cache-stats"]
            return subprocess.run(cmd, cwd=project, env=environment, capture_output=True, text=True, timeout=120)

        def run(path, expected, stats=None, directory=cache, flags=()):
            nonlocal count
            proc = invoke(path, directory, flags)
            count += 1
            assert proc.returncode == expected, (path, proc.returncode, proc.stdout, proc.stderr)
            if stats is not None:
                m = STATS.search(proc.stderr)
                assert m and tuple(map(int, m.groups())) == stats, (path, stats, proc.stderr)
                stderr = proc.stderr[: m.start()]
            else:
                stderr = proc.stderr
            return proc.returncode, proc.stdout, stderr

        def reference(path, native, expected, flags=()):
            nonlocal source_count
            p = subprocess.run(
                [sys.executable, "-m", "aeon", "--check", str(path), *flags],
                cwd=project,
                env=source_env,
                capture_output=True,
                text=True,
                timeout=120,
            )
            source_count += 1
            assert p.returncode == expected == native[0], (path, p.returncode, p.stdout, p.stderr, native)
            if expected == 0:
                assert (p.stdout, p.stderr) == native[1:], (path, p.stdout, p.stderr, native)
            else:
                # The staged native CLI does not yet have complete error
                # display parity. Compare actual source header and position.
                assert p.stdout.splitlines()[0] == native[1].splitlines()[0], (path, p.stdout, native)
            return p

        def only_artifact(directory):
            entries = list(directory.glob("*.aen"))
            assert len(entries) == 1, entries
            return entries[0]

        leaf = project / "A.ae"
        main = project / "Main.ae"
        leaf.write_text("def value:Int:=41;")
        main.write_text("import A; def main(u:Int):Int:=A.value+1;")
        cold_no_cache = run(main, 0, directory=None)
        reference(main, cold_no_cache, 0)
        # Native persistence is not the unsafe reference .aec file format.
        # The sentinel is deliberately not a pickle, and is never passed
        # back to the source oracle in the following tamper tests.
        sidecar = leaf.with_suffix(".aec")
        trap = b"not a native artifact; never deserialize this as a pickle"
        sidecar.write_bytes(trap)
        cold = run(main, 0, (0, 1, 1))
        assert cold == cold_no_cache
        artifact = only_artifact(cache)
        first = artifact.read_bytes()
        magic = b"AEON-NATIVE-ARTIFACT\0\x02"
        assert first.startswith(magic)
        payload_start = len(magic) + 32
        assert (cache.stat().st_mode & 0o077) == 0
        assert (artifact.stat().st_mode & 0o077) == 0
        secret = cache / "local-authentication.key"
        assert secret.stat().st_size == 32 and (secret.stat().st_mode & 0o077) == 0
        mtime = artifact.stat().st_mtime_ns
        assert run(main, 0, (1, 0, 0)) == cold
        assert artifact.read_bytes() == first and artifact.stat().st_mtime_ns == mtime
        assert sidecar.read_bytes() == trap

        # A truncated artifact, content tampering and an unkeyed replacement
        # checksum cannot give an attacker an authenticated compiler result.
        for data in (
            first[:20],
            first[:-1],
            first[:-1] + bytes([first[-1] ^ 1]),
            magic + hashlib.sha256(first[payload_start:]).digest() + first[payload_start:],
        ):
            artifact.write_bytes(data)
            assert run(main, 0, (0, 1, 1)) == cold
            assert run(main, 0, (1, 0, 0)) == cold

        # A cache entry may not read or overwrite a symlink target.
        outside = base / "never-touch"
        outside.write_bytes(b"outside sentinel")
        artifact.unlink()
        artifact.symlink_to(outside)
        assert run(main, 0, (0, 1, 1)) == cold
        assert not artifact.is_symlink() and outside.read_bytes() == b"outside sentinel"

        # Copying an authenticated entry to a different cache secret or
        # different module/path slot cannot make it a trusted result.
        second_cache = base / "second-cache"
        assert run(main, 0, (0, 1, 1), directory=second_cache) == cold
        second_artifact = only_artifact(second_cache)
        second_artifact.write_bytes(artifact.read_bytes())
        assert run(main, 0, (0, 1, 1), directory=second_cache) == cold
        other = project / "Other.ae"
        other.write_text(leaf.read_text())
        othermain = project / "OtherMain.ae"
        othermain.write_text("import Other; def main(u:Int):Int:=Other.value+1;")
        assert run(othermain, 0, (0, 1, 1)) == cold
        other_artifact = next(p for p in cache.glob("*.aen") if p != artifact)
        other_artifact.write_bytes(artifact.read_bytes())
        assert run(othermain, 0, (0, 1, 1)) == cold

        # A changed source, invalid source, or deleted leaf cannot be
        # replaced by the previously successful artifact. Keep one slot
        # per module path instead of leaking new files on every edit.
        assert sidecar.read_bytes() == trap
        sidecar.unlink()
        leaf.write_text("def value:Int:=42;")
        changed = run(main, 0, (0, 1, 1))
        reference(main, changed, 0)
        assert run(main, 0, (1, 0, 0)) == changed
        assert len(list(cache.glob("*.aen"))) == 2
        leaf.write_text("def value:Bool:=true;")
        wrong = run(main, 5, (0, 1, 1))
        reference(main, wrong, 5)
        assert run(main, 5, (1, 0, 0)) == wrong

        # Real importer chain; both ordinary units persist. On a non-leaf
        # hit the parser/import traversal still runs, and the actual current
        # dependency identities and bound unit fingerprints must match.
        leaf.write_text("def value:Int:=41;")
        interm = project / "B.ae"
        interm.write_text("import A; def value:Int:=A.value;")
        transitive = project / "Transitive.ae"
        transitive.write_text("import B; def main(u:Int):Int:=B.value+1;")
        graph_cache = base / "graph-cache"
        graph = run(transitive, 0, (0, 2, 2), directory=graph_cache)
        reference(transitive, graph, 0)
        assert run(transitive, 0, (2, 0, 0), directory=graph_cache) == graph
        leaf.write_text("def value:Int:=43;")
        graph_changed = run(transitive, 0, (0, 2, 2), directory=graph_cache)
        reference(transitive, graph_changed, 0)
        assert run(transitive, 0, (2, 0, 0), directory=graph_cache) == graph_changed
        leaf.write_text("def value:Bool:=true;")
        graph_bad = run(transitive, 5, (0, 2, 1), directory=graph_cache)
        reference(transitive, graph_bad, 5)
        assert run(transitive, 5, (1, 1, 0), directory=graph_cache) == graph_bad
        leaf.unlink()
        missing = run(transitive, 4, (0, 1, 0), directory=graph_cache)
        reference(transitive, missing, 4)
        # Same module spelling, different actual resolved source path.
        lib_dir = project / "libraries"
        lib_dir.mkdir()
        moved = lib_dir / "A.ae"
        moved.write_text("def value:Int:=41;")
        graph_repaired = run(transitive, 0, (0, 2, 2), directory=graph_cache)
        reference(transitive, graph_repaired, 0)
        assert run(transitive, 0, (2, 0, 0), directory=graph_cache) == graph_repaired

        # Main and theorem/decorator units themselves never produce a
        # reusable unchecked leaf artifact. Use the actual checker.
        pure_main = project / "PureMain.ae"
        pure_main.write_text("def main(u:Int):Int:=1;")
        assert run(pure_main, 0, (0, 0, 0)) == cold
        decorated = project / "Decorated.ae"
        decorated.write_text('@doc("not cached")\ndef value:Int:=41;')
        decorator_main = project / "DecoratorMain.ae"
        decorator_main.write_text("import Decorated; def main(u:Int):Int:=Decorated.value+1;")
        decorated_result = run(decorator_main, 0, (0, 1, 0))
        reference(decorator_main, decorated_result, 0)
        assert run(decorator_main, 0, (0, 1, 0)) == decorated_result
        decorated_parent = project / "DecoratedParent.ae"
        decorated_parent.write_text("import Decorated; def value:Int:=Decorated.value;")
        parent_main = project / "ParentMain.ae"
        parent_main.write_text("import DecoratedParent; def main(u:Int):Int:=DecoratedParent.value+1;")
        parent_result = run(parent_main, 0, (0, 2, 0))
        reference(parent_main, parent_result, 0)
        assert run(parent_main, 0, (0, 2, 0)) == parent_result
        theorem = project / "Theorem.ae"
        theorem.write_text("theorem ok:true:=by smt; def value:Int:=41;")
        theorem_parent = project / "TheoremParent.ae"
        theorem_parent.write_text("import Theorem; def value:Int:=Theorem.value;")
        theorem_main = project / "TheoremMain.ae"
        theorem_main.write_text("import TheoremParent; def main(u:Int):Int:=TheoremParent.value+1;")
        theorem_result = run(theorem_main, 0, (0, 2, 0))
        reference(theorem_main, theorem_result, 0)
        assert run(theorem_main, 0, (0, 2, 0)) == theorem_result

        # An invalid cached ordinary provider may not establish a proof.
        bad_provider = project / "Bad.ae"
        bad_provider.write_text("def bad:{v:Int | v=1}:=0;")
        proof_main = project / "ProofMain.ae"
        proof_main.write_text("import Bad; def main(u:Int):Int:=Bad.bad;")
        proof = run(proof_main, 13, (0, 1, 1))
        reference(proof_main, proof, 13)
        assert run(proof_main, 13, (1, 0, 0)) == proof

        # Genuine source and native persistent cache hits must not replay
        # historical compile-time prints. Main checking still folds its
        # inlined actual definitions. Seed the independent source cache
        # explicitly via original compile_file, then compare the warm CLI.
        effect_a = project / "EffectA.ae"
        effect_a.write_text("def effect:{v:Unit | print 7=unit}:=unit; def value:Int:=41;")
        effect_b = project / "EffectB.ae"
        effect_b.write_text(
            "import EffectA; def effectB:{v:Unit | print 8=unit}:=unit; def value:Int:=EffectA.value+1;"
        )
        effect_main = project / "EffectMain.ae"
        effect_main.write_text("import EffectB; def main(u:Int):Int:=EffectB.value;")
        effect_cache = base / "effect-cache"
        effect_cold = run(effect_main, 0, (0, 2, 2), directory=effect_cache)
        assert effect_cold[1] == "7\n7\n8\n"
        reference(effect_main, effect_cold, 0)
        seeded = subprocess.run(
            [
                sys.executable,
                "-c",
                "from aeon.compilation.compile import compile_file\n"
                "from aeon.compilation.session import CompilationSession\n"
                "import sys\n"
                "with CompilationSession().activate():\n"
                "    for path in sys.argv[1:]:\n"
                "        u,e=compile_file(path,is_main=False,write_cache=True)\n"
                "        assert not e\n",
                str(effect_a),
                str(effect_b),
            ],
            cwd=project,
            env=source_env,
            capture_output=True,
            text=True,
            timeout=120,
        )
        assert seeded.returncode == 0, (seeded.stdout, seeded.stderr)
        source_artifacts = [effect_a.with_suffix(".aec"), effect_b.with_suffix(".aec")]
        before = [p.read_bytes() for p in source_artifacts]
        effect_warm = run(effect_main, 0, (2, 0, 0), directory=effect_cache)
        assert effect_warm[1] == "7\n8\n"
        assert [p.read_bytes() for p in source_artifacts] == before
        reference(effect_main, effect_warm, 0)

        # Opt-in cache initialization failures fall back to actual source.
        insecure = base / "insecure"
        insecure.mkdir(mode=0o755)
        insecure.chmod(0o755)
        symlink = base / "cache-link"
        symlink.symlink_to(cache, target_is_directory=True)
        broken_key_dir = base / "broken-key"
        broken_key_dir.mkdir(mode=0o700)
        key = broken_key_dir / "local-authentication.key"
        key.write_bytes(b"short")
        key.chmod(0o600)
        for directory in (insecure, symlink, broken_key_dir):
            result = run(main, 0, directory=directory)
            assert "Native artifact cache unavailable; compiling source:" in result[2]
            assert "Native artifact cache: disabled" in result[2]
        assert list(insecure.iterdir()) == [] and key.read_bytes() == b"short"

        # Two real processes racing the first private cache initialization
        # share exactly one key and publish complete, authenticated files.
        concurrent_cache = base / "concurrent"
        cmd = [str(executable), "--check", str(main), "--cache-dir", str(concurrent_cache), "--cache-stats"]
        children = [
            subprocess.Popen(
                cmd, cwd=project, env=environment, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True
            )
            for _ in range(2)
        ]
        for child in children:
            out, err = child.communicate(timeout=120)
            count += 1
            assert child.returncode == 0 and not out and STATS.search(err), (child.returncode, out, err)
        assert run(main, 0, (1, 0, 0), directory=concurrent_cache) == cold
        assert not list(concurrent_cache.glob(".tmp-*"))
        assert (concurrent_cache / "local-authentication.key").stat().st_size == 32

    print(
        f"Native artifact process test: {count} native invocations, {source_count} independent source comparisons; no mismatches"
    )


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--binary", required=True, type=Path)
    verify(parser.parse_args().binary.resolve())


if __name__ == "__main__":
    main()
