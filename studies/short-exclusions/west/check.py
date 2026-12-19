"""Build the west-strip proof and regenerate the speculative checkpoints in scratch."""
import argparse
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

here = Path(__file__).resolve().parent
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--jobs", type=int, default=2, help="simultaneous Lean processes")
parser.add_argument("--strip-only", action="store_true", help="stop before the long blank entrance")
args = parser.parse_args()
if args.jobs < 1:
    parser.error("expected --jobs >= 1")
os.environ["LEAN_NUM_THREADS"] = str(args.jobs)
with tempfile.TemporaryDirectory() as tmp:
    root = Path(tmp)
    def run(*args, **options):
        return subprocess.run(args, cwd=root, check=True, **options)
    shutil.copytree(here.parents[1] / "coverage" / "TurmiteLean", root / "TurmiteLean")
    for name in ("lakefile.toml", "lean-toolchain", "PackedHex.lean", "Fast.lean", "Move.lean",
                 "Verified.lean", "Bridge.lean", "Conclusion.lean"):
        shutil.copyfile(here / name, root / name)
    shutil.copyfile(here / "West.lean", root / "TurmiteLean/Highways/GrowingStrips/West.lean")
    run("lake", "build", "Move")
    for module in ("Verified", "Bridge"):
        run("lake", "env", "lean", "-o", ".lake/build/lib/lean/" + module + ".olean", module + ".lean")
    if args.strip_only:
        print("Conditional proof and checker built. The blank entrance was skipped.")
        sys.exit(0)
    run(os.environ.get("CXX", "c++"), "-O3", "-std=c++17", here / "make_trace.cpp", "-o", root / "trace")
    with (root / "state.log").open("w") as trace:
        run(root / "trace", "2048", stdout=trace)
    run("lake", "env", sys.executable, "-B", here / "groups.py", str(args.jobs))
    result = run("lake", "env", "lean", "Conclusion.lean", stdout=subprocess.PIPE)
    print(result.stdout.decode(), end="")
    if result.stdout != (here / "axioms.txt").read_bytes():
        raise ValueError("unexpected conclusion or axiom output")
