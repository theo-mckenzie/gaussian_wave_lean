"""Build the Lean library and run the checks from the repository root."""

import argparse
import hashlib
import os
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]


def run(*args):
    print("+", *args, flush=True)
    subprocess.run(args, cwd=ROOT, check=True)


def check_files():
    lines = (ROOT / "SHA256SUMS").read_text(encoding="utf-8").splitlines()
    for line in lines:
        expected, name = line.split("  ", 1)
        actual = hashlib.sha256((ROOT / name).read_bytes()).hexdigest()
        if actual != expected:
            raise SystemExit("SHA-256 mismatch for " + name)
    print("Verified", len(lines), "files.", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cache", action="store_true",
                        help="download the mathlib cache for the imports used here")
    parser.add_argument("--manifest", action="store_true",
                        help="verify the release SHA256SUMS before running Lean")
    args = parser.parse_args()
    if args.manifest:
        check_files()
    os.environ.setdefault("LEAN_NUM_THREADS", "2")
    run("lean", "--version")
    if args.cache:
        modules = {line.split()[1]
                   for file in (ROOT / "GaussianWave").rglob("*.lean")
                   for line in file.read_text(encoding="utf-8").splitlines()
                   if line.startswith("import Mathlib.")}
        run("lake", "exe", "cache", "get", *sorted(modules))
    run("lake", "build")
    for check in ("Statements", "Audit", "ProofDependencies"):
        run("lake", "env", "lean", "checks/" + check + ".lean")
    run("lake", "env", "lean", "--run", "checks/KernelReplay.lean")
    print("Build, statement checks, axiom audit, dependency checks and kernel replay passed.")


if __name__ == "__main__":
    try:
        main()
    except subprocess.CalledProcessError as error:
        sys.exit(error.returncode or 1)
    except OSError as error:
        sys.exit(str(error))
