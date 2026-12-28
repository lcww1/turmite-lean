"""Stage and replay the unbounded family in an isolated Lean 4.37 project."""
import argparse
from hashlib import sha256
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

from regression import HERE, audit, generate

STANDARD = {"propext", "Classical.choice", "Quot.sound"}
SHARED = "Search Root0 Root1 Check Debit Upper Raw Reduce Visible Packed Geometry Debt Entry Stay Blocks Runs"


def require(ok, message):
    if not ok:
        raise ValueError(message)


def stage(root):
    studies = HERE.parent
    original = studies / "logarithmic"
    for src in list((HERE / "build").iterdir()) + list(HERE.glob("*.lean")):
        if not src.name.startswith("."):
            shutil.copyfile(src, root / src.name)
    shutil.copytree(HERE / "window", root / "window")
    upstream = HERE / "upstream"
    for line in (upstream / "SHA256SUMS").read_text().splitlines():
        digest, name = line.split(maxsplit=1)
        src = upstream / name
        require(sha256(src.read_bytes()).hexdigest() == digest, name)
        if src.suffix == ".lean":
            (root / name).parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(src, root / name)

    blank = root / "blank"
    blank.mkdir()
    for name in SHARED.split():
        shutil.copyfile(original / (name + ".lean"), blank / (name + ".lean"))
    # Physical clocks have no run counters here. Only the old lower
    # estimate used them. Keep the old study intact and reuse its upper proof.
    plane = (original / "Plane.lean").read_text()
    require(sha256(plane.encode()).hexdigest() ==
            "8bad98748a75513643a5988d440a4c69e66114f5ad6b7eec65e0c3189004bf0c", "Plane.lean changed")
    plane = plane[:plane.index("  a : Nat → Nat")] + plane[plane.index("variable [c : Clock]"):]
    plane = (plane[:plane.index("    The two counters")] +
             "    The lower bound uses the physical word separately. -/\n" + plane[plane.index("class Clock"):])
    (blank / "Plane.lean").write_text(plane)
    main = (original / "Main.lean").read_text()
    require(sha256(main.encode()).hexdigest() ==
            "e4442ba0e7656d31404faccfaa824202da8a594ff0396c25ccbd02a73f18b8c0", "Main.lean changed")
    upper = main[:main.index("theorem exponentialLower")].replace("public import Traffic\n", "")
    (blank / "BlankUpper.lean").write_text(upper + "end Ant\n")

    shutil.copytree(studies / "coverage/TurmiteLean", root / "TurmiteLean")
    shutil.copytree(studies / "short-powers/Memory", root / "TurmiteLean/Highways/Memory")
    for folder, names in [("short-powers", ("Power", "Mirrors")),
                          ("return-excursions", ("Fork", "Return", "Wide", "Results"))]:
        for name in names:
            shutil.copyfile(studies / folder / (name + ".lean"), root / (name + ".lean"))
    (root / "Regression.lean").write_text(generate())


def check(root, packages):
    stage(root)
    def run(*args, **kwargs):
        return subprocess.run(args, cwd=root, check=True, **kwargs)

    version = run("lean", "--version", stdout=subprocess.PIPE, text=True).stdout.strip()
    print(version, flush=True)
    require(version.startswith("Lean (version 4.37.0,"), "Expected Lean 4.37.0")
    if packages:
        # Only for an existing local cache of exactly the pinned Lake dependencies.
        import json
        deps = json.loads((root / "lake-manifest.json").read_text())["packages"]
        for dep in deps:
            d = packages / dep["name"]
            head = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=d, text=True).strip()
            require(head == dep["rev"], "Wrong dependency revision " + dep["name"])
            require(not subprocess.check_output(["git", "status", "--porcelain", "-uno"], cwd=d),
                    "Modified dependency " + dep["name"])
        (root / ".lake").mkdir(exist_ok=True)
        (root / ".lake/packages").symlink_to(packages.resolve(), target_is_directory=True)
    else:
        run("lake", "exe", "cache", "get")
    run("lake", "build", "Regression")
    lib = root / ".lake/build/lib/lean"
    modules = sorted(".".join(p.relative_to(lib).with_suffix("").parts) for p in lib.rglob("*.olean"))
    required = {"Family", "Corollaries", "Regression", "Window", "WindowLocal", "WordLower",
                "BlankUpper", "Plane", "TurmiteLean.Highways.WordWalker", "Wide"}
    require(required <= set(modules), "Missing study modules")
    names, commands = audit()
    lines = run("lake", "env", "lean", "--stdin", input=commands, text=True, stdout=subprocess.PIPE).stdout
    lines = re.sub(r",\n +", ", ", lines)
    (root / "audit.txt").write_text(lines)
    require(lines == (HERE / "axioms.txt").read_text(), "Axiom report differs")
    reports = lines.splitlines()
    require(len(reports) == len(names), "Report count")
    for name, line in zip(names, reports):
        if line == f"'{name}' does not depend on any axioms":
            continue
        start = f"'{name}' depends on axioms: ["
        require(line.startswith(start) and line.endswith("]") and
                set(line[len(start):-1].split(", ")) <= STANDARD, line)
    print(f"Matched {len(names)} axiom reports. Replaying {len(modules)} modules.", flush=True)
    run("lake", "env", "leanchecker", *modules)
    print(f"Kernel replay passed for {len(modules)} modules, including 340 literal checks.", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--keep", type=Path, help="keep the staged project in a new directory")
    parser.add_argument("--packages", type=Path, help="reuse an existing trusted .lake/packages tree")
    options = parser.parse_args()
    os.environ.pop("LEAN_PATH", None)
    os.environ.setdefault("LEAN_NUM_THREADS", "3")
    if options.keep:
        options.keep.mkdir()
        check(options.keep.resolve(), options.packages)
    else:
        with tempfile.TemporaryDirectory() as tmp:
            check(Path(tmp).resolve(), options.packages)
