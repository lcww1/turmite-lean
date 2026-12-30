"""Build and test the whole study in a fresh directory using only pinned project inputs."""
import csv
import hashlib
import itertools
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
NS = "TurmiteLean.EvenDilation."
OUTPUTS = ("axioms.txt", "returns.txt", "examples.txt", "laps.txt", "sweep.csv", "home.csv")
CHECKS = ("Entries.lean", "Trace.lean", "lakefile.toml", "lake-manifest.json", "examples.py",
          "laps.cpp", "fullscan.cpp", "home.cpp")


def require(condition, message):
    if not condition:
        raise SystemExit(message)


def modules():
    """Compute the project imports to copy. No build cache is taken from the checkout."""
    entries = {}

    def add(name):
        if name == "Std" or name in entries:
            return
        root = ROOT if name.startswith("TurmiteLean.") else HERE
        file = root / (name.replace(".", "/") + ".lean")
        entries[name] = file
        text = file.read_text(encoding="utf-8")
        require(not re.search(r"\b(sorry|admit|sorryAx|axiom|native_decide|ofReduceBool|ofReduceNat|"
                              r"trustCompiler|unsafe|extern|implemented_by|run_cmd)\b", text), file)
        for dependency in re.findall(r"^import (\S+)", text, re.M):
            add(dependency)

    add("EvenDilation")
    new = {f for mod, f in entries.items() if mod.startswith("EvenDilation.")}
    require(len(new) == 10 and new == set((HERE / "EvenDilation").glob("*.lean")), "study imports")
    require(sum(m.startswith("TurmiteLean.") for m in entries) == 27, "library imports")
    return entries


def manifest(entries):
    paths = set(entries.values()) | {ROOT / "lean-toolchain", HERE / "replay.py"}
    paths.update(HERE / "checks" / name for name in CHECKS)
    paths.update(HERE / "data" / name for name in OUTPUTS)
    paths.update(HERE / name for name in ("README.md", "THEOREM.md", "CHECKS.md"))
    return "".join(f"{hashlib.sha256(p.read_bytes()).hexdigest()}  {p.relative_to(ROOT)}\n"
                   for p in sorted(paths))


def declarations(file):
    """Read the compiled environment, including the root module and structure projections."""
    rows = [line.split() for line in file.read_text(encoding="utf-8").splitlines()]
    require(all(len(row) == 2 for row in rows), "invalid declaration row")
    names = [name for tag, name in rows]
    require(len(set(names)) == len(names) == 236, "incomplete or repeated declaration list")
    require(all(n.startswith(NS) for n in names), "unexpected namespace")
    for kind, count in (("theorem", 163), ("projection", 12), ("other", 61)):
        require(sum(tag == kind for tag, name in rows) == count, "unexpected count for " + kind)
    return names


def audit(names, output):
    reports = output.read_text(encoding="utf-8").splitlines()
    require(len(reports) == len(names), "wrong number of axiom reports")
    for name, row in zip(names, reports):
        if row == repr(name) + " does not depend on any axioms":
            continue
        match = re.fullmatch(r"'([^']+)' depends on axioms: \[([^\]]+)\]", row)
        require(match and match[1] == name and set(match[2].split(", ")) <= ALLOWED,
                f"unexpected axiom report for {name} — {row}")


def compare(path):
    require(path.read_bytes() == (HERE / "data" / path.name).read_bytes(),
            f"{path.name} differs from the published output")


def validate_survey(file):
    with file.open(newline="", encoding="utf-8") as stream:
        rows = list(csv.DictReader(stream))
    mixed = {"".join(w) for n in range(2, 9) for w in itertools.product("LR", repeat=n)
             if len(set(w)) == 2}
    require(len(rows) == len(mixed) == 494 and {r["u"] for r in rows} == mixed, "word coverage")
    weak = set()
    for row in rows:
        w = row["u"]
        changes = [i for i in range(len(w)) if w[i] != w[i-1]]
        even = all((a-b) % 2 == 0 for a, b in zip(changes, changes[1:]+[changes[0]+len(w)]))
        require(int(row["even"]) == even, f"run classification for {w}")
        require(int(row["n1"]) > 0 and int(row["n2"]) > 0, f"vacuous comparison for {w}")
        if even:
            require(row["first_bad_i"] == "0" and row["weak"] == "1", f"even control {w}")
        else:
            require(0 < int(row["base_t"]) <= 3496 and int(row["double_t"]) > 0 and
                    int(row["double_t"]) != 2*int(row["base_t"]), f"missing witness for {w}")
            if row["weak"] == "1":
                weak.add(w)
    seeds = {"LLLLR", "LLLLLR", "LLLLLLR", "LLLLLLLR", "LLLRRR", "LLLRRLRL"}
    require(weak == seeds | {w.translate(str.maketrans("LR", "RL")) for w in seeds},
            "weak comparison changed")


def run(out, filename, *args):
    print("Running", filename, flush=True)
    with (out / filename).open("wb") as log:
        subprocess.run(args, cwd=out, stdout=log, stderr=subprocess.STDOUT, check=True)


def replay(out):
    entries = modules()
    require(manifest(entries) == (HERE / "SHA256SUMS").read_text(encoding="utf-8"),
            "input hashes differ from SHA256SUMS")
    for module, source in entries.items():
        dest = out / (module.replace(".", "/") + ".lean")
        dest.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(source, dest)
    shutil.copyfile(ROOT / "lean-toolchain", out / "lean-toolchain")
    for name in CHECKS:
        shutil.copyfile(HERE / "checks" / name, out / name)
    for key in ("LEAN_PATH", "LEAN_SRC_PATH", "LEAN_SYSROOT", "ELAN_TOOLCHAIN"):
        os.environ.pop(key, None)
    (out / "tmp").mkdir()
    os.environ["TMPDIR"] = str(out / "tmp")
    run(out, "version.txt", "lean", "--version")
    require("version 4.34.1," in (out / "version.txt").read_text(), "expected Lean 4.34.1")
    run(out, "lake.log", "lake", "build")
    lib = out / ".lake/build/lib/lean"
    built = {str(p.relative_to(lib).with_suffix("")).replace(os.sep, ".") for p in lib.rglob("*.olean")}
    require(built == set(entries), "unexpected compiled modules")
    run(out, "entries.txt", "lake", "env", "lean", "Entries.lean")
    names = declarations(out / "entries.txt")
    (out / "Audit.lean").write_text("import EvenDilation\n\n" +
                                   "".join(f"#print axioms {n}\n" for n in names), encoding="utf-8")
    run(out, "axioms.txt", "lake", "env", "lean", "Audit.lean")
    audit(names, out / "axioms.txt")
    compare(out / "axioms.txt")
    run(out, "kernel.log", "lake", "env", "leanchecker", "--fresh", "-v", "EvenDilation")
    require("replaying EvenDilation with --fresh" in (out / "kernel.log").read_text(),
            "missing kernel replay marker")
    run(out, "returns.txt", "lake", "env", "lean", "Trace.lean")
    compare(out / "returns.txt")
    print(f"{len(names)} declarations including 163 theorems passed the axiom audit. Fresh kernel replay passed.", flush=True)

    run(out, "examples.txt", sys.executable, "-B", "examples.py")
    compare(out / "examples.txt")
    for name in ("laps", "fullscan", "home"):
        run(out, name + "-compile.log", os.environ.get("CXX", "c++"), "-O3", "-Wall", "-Wextra",
            "-std=c++17", name + ".cpp", "-o", name)
    # A missing/failed mode stops the release before any aggregate is accepted.
    parts = ("controls", "cert", "long")
    for mode in parts:
        run(out, mode + ".log", "./laps", mode)
    (out / "laps.txt").write_bytes(b"".join((out / (m + ".log")).read_bytes() for m in parts))
    compare(out / "laps.txt")
    run(out, "sweep.csv", "./fullscan")
    validate_survey(out / "sweep.csv")
    compare(out / "sweep.csv")
    run(out, "home.csv", "./home")
    compare(out / "home.csv")
    print("Controls, trajectories, all 494 word pairs, corner counts and reference files passed.")


if __name__ == "__main__":
    require(len(sys.argv) <= 2, "usage: python3 replay.py [NEW_DIRECTORY]")
    if len(sys.argv) == 2:
        work = Path(sys.argv[1]).resolve()
        require(work != ROOT and ROOT not in work.parents, "choose a directory outside the checkout")
        work.mkdir()
        print(f"Logs in {work}", flush=True)
        replay(work)
    else:
        with tempfile.TemporaryDirectory(prefix="even-dilation-") as directory:
            replay(Path(directory))
