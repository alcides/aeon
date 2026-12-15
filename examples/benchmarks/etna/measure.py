"""Measure checked time to first input, including a fresh CLI startup per case."""

import argparse
import subprocess
import sys
import tempfile
from pathlib import Path
from time import monotonic


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("checkout", type=Path, nargs="+", help="Aeon checkout(s) to compare")
    parser.add_argument("--repeat", type=int, default=3)
    parser.add_argument("--timeout", type=float, default=10)
    args = parser.parse_args()
    source = Path(__file__).with_name("bst_inputs.ae").read_text().replace("@property(6)", "@property(1)")
    scalar = "@property(1)\ndef prop (x:{v:Int | v > 0}) : Bool := x > 0;"
    cases = {goal: source.replace("= 5", goal) for goal in ("= 1", "= 3", "= 5", "> 2")}
    cases["scalar"] = scalar
    with tempfile.TemporaryDirectory() as directory:
        path = Path(directory).resolve() / "case.ae"
        cmd = [sys.executable, "-m", "aeon", "--test", "--input-synthesizer", "tdsyn", str(path)]
        for trial in range(args.repeat):
            for goal, program in cases.items():
                path.write_text(program)
                for checkout in args.checkout:
                    start = monotonic()
                    try:
                        result = subprocess.run(cmd, cwd=checkout, capture_output=True, text=True, timeout=args.timeout)
                    except subprocess.TimeoutExpired:
                        status = "timeout"
                    else:
                        if result.returncode or "1 passed, 0 failed, 1 total" not in result.stdout:
                            raise RuntimeError(f"{checkout}: {result.stdout}{result.stderr}")
                        status = "passed"
                    print(trial + 1, checkout, goal, status, f"{monotonic() - start:.3f}", flush=True)


if __name__ == "__main__":
    main()
