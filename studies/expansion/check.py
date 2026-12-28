"""Build the expansion study from this checkout with each model's own Lean."""
import argparse
import hashlib
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
from urllib.request import urlopen

HERE = Path(__file__).resolve().parent
ORIGINAL = HERE.parent / "short-exclusions"
LIB = Path(".lake/build/lib/lean")
PIN = "9f933d66bcbdf405a81095a7c95a655773cf95b4"
TREE = "experiments/archive/2026-10-rlrlll-macro-transition/lean"
URL = f"https://raw.githubusercontent.com/lcww1/turmite-autoresearch/{PIN}/{TREE}"


def require(ok, message):
    if not ok:
        raise ValueError(message)


def run(root, *cmd, **kwargs):
    return subprocess.run(cmd, cwd=root, check=True, **kwargs)


def compile_one(root, m):
    run(root, "lake", "env", "lean", "-o", LIB / (m + ".olean"), m + ".lean")


def check(root, modules, reports, replay):
    for m in modules:
        filename = m + ".lean"
        shutil.copyfile(HERE / filename, root / filename)
        compile_one(root, m)
    for name in reports:
        source = HERE / (name + ".lean")
        data = run(root, "lake", "env", "lean", source, stdout=subprocess.PIPE).stdout
        require(data == (HERE / (name + ".txt")).read_bytes(), name + " axiom mismatch")
        count = source.read_text().count("#print axioms ")
        require(data.count(b"depends on axioms:") == count, name + " incomplete report")
        print(name, count, "axiom reports matched", flush=True)
    log = run(root, "lake", "env", "leanchecker", "--verbose", *replay,
              stdout=subprocess.PIPE, text=True).stdout
    print(log, end="", flush=True)
    got = sorted(re.findall(r"^replaying (\S+)$", log, re.M))
    require(got == sorted(replay), f"Unexpected replay list {got}")
    print(root.name, len(got), "modules replayed", flush=True)


def squares(root):
    src = ORIGINAL / "squares"
    inputs = [*src.glob("*.lean"), src / "lean-toolchain", src / "lakefile.toml",
              src / "lake-manifest.json"]
    for f in inputs:
        shutil.copyfile(f, root / f.name)
    run(root, "lake", "build")
    built = sorted(p.stem for p in (root / LIB).glob("*.olean"))
    require(len(built) == 37, "Unexpected square build")
    modules = "Expansion Rates History Shell Bounds CheckCover SquareA SquareB SquareC Limits".split()
    check(root, modules, ["SquaresAudit"], built + modules)


def strip(root, options):
    src = ORIGINAL / "west"
    shutil.copytree(HERE.parent / "coverage/TurmiteLean", root / "TurmiteLean")
    shutil.copyfile(src / "West.lean", root / "TurmiteLean/Highways/GrowingStrips/West.lean")
    for f in ("lakefile.toml", "lean-toolchain", "PackedHex.lean", "Fast.lean",
              "Move.lean", "Verified.lean", "Bridge.lean", "Conclusion.lean"):
        shutil.copyfile(src / f, root / f)
    west = "TurmiteLean.Highways.GrowingStrips.West"
    run(root, "lake", "build", "Move", west)
    modules = ["Expansion", "Rates", "Strip"]
    audits = ["StripAudit"]
    replay = [west]
    if not options.skip_west_entrance:
        compile_one(root, "Verified")
        compile_one(root, "Bridge")
        run(root, os.environ.get("CXX", "c++"), "-O3", "-std=c++17",
            src / "make_trace.cpp", "-o", root / "trace")
        with (root / "state.log").open("w") as trace:
            run(root, root / "trace", "2048", stdout=trace)
        groups = ["lake", "env", sys.executable, "-B", src / "groups.py", str(options.jobs)]
        cache = options.trusted_west_cache
        if cache:
            # A zero-length build range still regenerates every group source.
            run(root, *groups, "0", "0")
            names = [f"G{i:03}" for i in range(161)]
            require(sorted(p.stem for p in root.glob("G*.lean")) == names, "Group set")
            for filename in ["lean-toolchain", "PackedHex.lean", "Fast.lean", "Move.lean",
                             "Dispatch.lean", *(n + ".lean" for n in names)]:
                require((root / filename).read_bytes() == (cache / filename).read_bytes(),
                        "Stale West cache " + filename)
            print("Using trusted local objects for 161 matching group sources", flush=True)
            for n in names:
                obj = LIB / (n + ".olean")
                shutil.copyfile(cache / obj, root / obj)
            compile_one(root, "Dispatch")
        else:
            run(root, *groups)
        compile_one(root, "Conclusion")
        modules.append("StripBlank")
        audits.append("BlankAudit")
        replay.extend(["Dispatch", "Conclusion"])
    check(root, modules, audits, replay + modules)


def sweep(root, options):
    src = ORIGINAL / "sweeper"
    for line in (src / "sweeper.sha256").read_text().splitlines():
        digest, filename = line.split()
        if options.sweeper_sources:
            data = (options.sweeper_sources / filename).read_bytes()
        else:
            with urlopen(URL + "/" + filename, timeout=90) as response:
                data = response.read()
        require(hashlib.sha256(data).hexdigest() == digest, "Bad upstream file " + filename)
        (root / filename).write_bytes(data)
    shutil.copyfile(src / "Exclusion.lean", root / "Exclusion.lean")
    run(root, "lake", "build", "PlaneForever")
    compile_one(root, "Exclusion")
    modules = ["Expansion", "Triples"]
    check(root, modules, ["SweepAudit"], ["PlaneForever", "Exclusion", *modules])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=2)
    parser.add_argument("--only", choices=("squares", "strip", "sweep"))
    parser.add_argument("--sweeper-sources", type=Path, help="offline pinned Lean source directory")
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--skip-west-entrance", action="store_true",
                       help="omit only the long entrance and StripBlank")
    group.add_argument("--trusted-west-cache", type=Path,
                       help="trust your own existing group objects after matching regenerated sources")
    args = parser.parse_args()
    require(args.jobs > 0, "Need at least one job")
    os.environ["LEAN_NUM_THREADS"] = str(args.jobs)
    with tempfile.TemporaryDirectory() as path:
        for name in ("squares", "strip", "sweep"):
            if args.only and name != args.only:
                continue
            dest = Path(path).resolve() / name
            dest.mkdir()
            if name == "squares":
                squares(dest)
            elif name == "strip":
                strip(dest, args)
            else:
                sweep(dest, args)
    print("All requested checks passed.")


if __name__ == "__main__":
    main()
