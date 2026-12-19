"""Rebuild literal powers and all nine finite bounds from scratch."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

here = Path(__file__).resolve().parent
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--jobs", type=int, default=2)
parser.add_argument("--keep", type=Path, help="retain generated Lean source and build in a new directory")
args = parser.parse_args()
if args.jobs <= 0:
    parser.error("expected --jobs >= 1")
os.environ["LEAN_NUM_THREADS"] = str(args.jobs)


def build(root):
    def run(*cmd, **opts):
        return subprocess.run(cmd, cwd=root, check=True, **opts)
    base = here.parent / "coverage"
    shutil.copytree(base / "TurmiteLean", root / "TurmiteLean")
    shutil.copytree(here / "Memory", root / "TurmiteLean/Highways/Memory")
    shutil.copyfile(base / "lakefile.toml", root / "lakefile.toml")
    for path in [*here.glob("*.lean"), here / "lean-toolchain"]:
        shutil.copyfile(path, root / path.name)
    run("lake", "build", "TurmiteLean.Highways.Memory.Remote")
    run(sys.executable, "-B", here / "generate.py")

    def check(name):
        run("lake", "env", "lean", "-j1", "-o", ".lake/build/lib/lean/" + name + ".olean", name + ".lean")
    for module in ("PackedHex", "Power", "Suffix", "Scan", "Mirrors"):
        check(module)
    with ThreadPoolExecutor(args.jobs) as workers:
        list(workers.map(check, sorted(p.stem for p in root.glob("Check*.lean"))))
    result = run("lake", "env", "lean", "Results.lean", stdout=subprocess.PIPE)
    print(result.stdout.decode(), end="")
    if result.stdout != (here / "axioms.txt").read_bytes():
        raise ValueError("axiom report differs")


if args.keep:
    args.keep.mkdir()
    build(args.keep.resolve())
else:
    with tempfile.TemporaryDirectory() as folder:
        build(Path(folder))
