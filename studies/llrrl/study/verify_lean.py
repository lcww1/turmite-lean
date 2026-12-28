"""Rebuild phase-one results using both pinned public proof trees."""
from pathlib import Path
import argparse
import os
import runpy
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
WELSH = "9b4d631c229ab18913abc1131300162fc13b6da5"
MILLER = "281f753996d91165139c4d9750fe4defdf0fe660"


def execute(folder, *args, capture=False, **kw):
    return subprocess.run(args, check=True, cwd=folder, stdout=subprocess.PIPE if capture else None, **kw).stdout


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--welsh", type=Path, help="clean checkout at the specified turmite-lean revision")
    parser.add_argument("--built", type=Path, help="already replayed pinned rrrll-finite-starts checkout")
    opts = parser.parse_args()
    os.environ.pop("LEAN_PATH", None)
    os.environ.setdefault("LEAN_NUM_THREADS", "4")
    with tempfile.TemporaryDirectory() as folder:
        work = Path(folder).resolve()
        welsh = opts.welsh.resolve() if opts.welsh else work / 'welsh'
        if not opts.welsh:
            execute(work, "git", "clone", "--no-checkout", "https://github.com/lcww1/turmite-lean.git", str(welsh))
            execute(welsh, "git", "checkout", "--detach", WELSH)
        if execute(welsh, "git", "rev-parse", "HEAD", capture=True).decode().strip() != WELSH:
            raise ValueError("Unexpected turmite-lean revision")
        if execute(welsh, "git", "status", "--porcelain", capture=True):
            raise ValueError("Use a clean checkout")
        miller = opts.built.resolve() if opts.built else work / 'miller'
        parent = runpy.run_path(str(welsh / 'studies/lllrr/check.py'))
        if parent['PIN'] != MILLER:
            raise ValueError("Upstream revision mismatch")
        parent['upstream'](miller, opts.built is not None)
        lib = parent['local'](work / 'local', miller)
        parent['check'](miller, lib)
        env = dict(os.environ, LEAN_PATH=str(lib))
        modules = ['PhaseOne', 'Rings', 'Density', 'Board', 'Checks']
        for mod in modules:
            report = execute(miller, "lake", "env", "lean", "-s65536", "-R", str(HERE),
                             "-o", str(lib / (mod + ".olean")), str(HERE / (mod + ".lean")),
                             env=env, capture=True)
            print(report.decode(), end="", flush=True)
            expected = (HERE / 'axioms.txt').read_bytes() if mod == 'Checks' else b''
            if expected != report or b"sorryAx" in report:
                raise ValueError(f"Unexpected output from {mod}")
        execute(miller, "lake", "env", "leanchecker", *modules, env=env)
        print("Kernel replay passed for PhaseOne, Rings, Density, Board and Checks. 26 axiom reports matched.")


if __name__ == '__main__':
    main()
