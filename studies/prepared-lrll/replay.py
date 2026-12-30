"""Offline replay for an applied checkout. The output directory must be new."""
import hashlib
import os
from pathlib import Path
import re
import resource
import shutil
import subprocess
import sys
import time

HERE = Path(__file__).resolve().parent
STUDIES = HERE.parent
COVERAGE = STUDIES / "coverage"
MODULES = ("Memory/Common", "FourColourAnt", "Start05", "Symmetry", "Transfer",
           "Frames", "Cycles", "Exclusion", "SeedControl", "CheckLRLL")
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def require(ok, message):
    if not ok:
        raise SystemExit(message)


def check_sources():
    checked = set()
    for line in (HERE / "SHA256SUMS").read_text(encoding="utf-8").splitlines():
        digest, name = line.split("  ", 1)
        file = (HERE / name).resolve()
        require(STUDIES in file.parents and file not in checked, f"invalid or repeated input {name}")
        require(hashlib.sha256(file.read_bytes()).hexdigest() == digest, name)
        checked.add(file)
    require(len(checked) == 49, "incomplete input manifest")
    require(hashlib.sha256((HERE / "upstream/Start05.lean").read_bytes()).hexdigest() ==
            "c8952b53b8eb55be4089b3869126c4c64259e021bf2b7f9b0682df3529601794",
            "unexpected Start05 source")
    # Undo just the two compatibility edits in memory and check the public original.
    common = (HERE / "upstream/FourColourAnt.lean").read_bytes().splitlines(True)
    for i in (253, 775):
        require(common[i-1].count(b" using! ") == 1, f"unexpected line {i}")
        common[i-1] = common[i-1].replace(b" using! ", b" using ")
    require(hashlib.sha256(b"".join(common)).hexdigest() ==
            "87172b70c2a49b79a9b8af8b31f656c97b5795a955a265299332797c3691a140",
            "unexpected original FourColourAnt")
    original = (STUDIES / "delayed/Reflection.lean").read_bytes()
    generic = original[original.index(b"def swap"):original.index(b"theorem Code.opposite")]
    local = (HERE / "Symmetry.lean").read_bytes()
    require(local[local.index(b"def swap"):local.index(b"end TurmiteLean.")] == generic,
            "generic reflection differs from delayed")
    print("Source hashes, two proof edits and generic reflection checked.")
    return checked


def stage(out, checked):
    # Copy exactly the transitive project sources. Std comes from the toolchain.
    paths = {"Memory/Common": STUDIES / "short-powers/Memory/Common.lean"}
    for name in MODULES[1:]:
        parent = HERE / "upstream" if name in ("FourColourAnt", "Start05") else HERE
        paths[name] = parent / (name + ".lean")
    used = {HERE / f for f in ("README.md", "LICENSE", "upstream/LICENSE",
                               "axioms.txt", "walk.py", "replay.py")}
    used.add(STUDIES / "delayed/Reflection.lean")
    seen = set()
    risks = r"\b(sorry|sorryAx|admit|axiom|native_decide|ofReduceBool|ofReduceNat|unsafe|partial|extern|implemented_by|trustCompiler)\b"

    def copy(name):
        if name in seen or name == "Std":
            return
        seen.add(name)
        file = paths.get(name, COVERAGE / (name + ".lean"))
        require(file in checked, f"unlisted input {file}")
        used.add(file)
        text = file.read_text(encoding="utf-8")
        for i, line in enumerate(text.splitlines(), 1):
            if re.search(risks, line):
                require((name, i) == ("FourColourAnt", 14), f"inspect {name}:{i}")
        dest = out / (name + ".lean")
        dest.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(file, dest)
        for imp in re.findall(r"^import (\S+)", text, re.M):
            copy(imp.replace(".", "/"))

    copy("CheckLRLL")
    require(len(seen) == 39 and set(MODULES) <= seen, "unexpected module closure")
    for name in ("lakefile.toml", "lake-manifest.json", "lean-toolchain"):
        used.add(COVERAGE / name)
        shutil.copyfile(COVERAGE / name, out / name)
    require(checked == used, "manifest and replay inputs differ")
    print("Staged 29 coverage modules, Memory.Common and nine study modules.")
    print("Source scan passed. Only the upstream header at FourColourAnt:14 is exempt.")


def inspect_axioms(out):
    text = (out / "CheckLRLL.log").read_text()
    expected = re.findall(r"^#print axioms (\S+)", (out / "CheckLRLL.lean").read_text(), re.M)
    require(len(expected) == len(set(expected)) == 37, "unexpected audit list")
    reports = [line for line in text.splitlines() if line.startswith("'")]
    require(reports == (HERE / "axioms.txt").read_text().splitlines(),
            "axiom reports differ from axioms.txt")
    for name in expected:
        if "." not in name:
            name = "TurmiteLean.Highways.PreparedLRLL." + name
        lines = [s for s in text.splitlines() if s.startswith(repr(name) + " ")]
        require(len(lines) == 1, f"missing or duplicate axiom report for {name}")
        if lines[0] == repr(name) + " does not depend on any axioms":
            continue
        found = re.fullmatch(r"'.+' depends on axioms: \[([^\]]+)\]", lines[0])
        require(found and set(found[1].split(", ")) <= ALLOWED, lines[0])
    print("37 declarations passed the axiom allowlist.")


def main():
    require(len(sys.argv) == 2, "usage: python3 -B replay.py NEW_DIRECTORY")
    os.umask(0o077)
    os.nice(12)
    out = Path(sys.argv[1]).resolve()
    require(STUDIES.parent not in out.parents, "use scratch outside the checkout")
    out.mkdir()
    (out / "tmp").mkdir()
    stage(out, check_sources())
    os.chdir(out)
    for var in ("LEAN_PATH", "LEAN_SRC_PATH", "LEAN_SYSROOT", "ELAN_TOOLCHAIN"):
        os.environ.pop(var, None)
    tools = Path(os.environ.get("LEAN434_BIN", Path.home() / ".elan/toolchains/leanprover--lean4---v4.34.1/bin")).resolve()
    for binary in ("lake", "lean", "leanchecker"):
        require((tools / binary).is_file() and os.access(tools / binary, os.X_OK), f"missing cached tool {tools / binary}")
    os.environ.update(PATH=str(tools) + os.pathsep + os.environ["PATH"],
                      TMPDIR=str(out / "tmp"), LEAN_NUM_THREADS="1")
    version = subprocess.check_output(["lean", "--version"], text=True).strip()
    print(version)
    require("version 4.34.1," in version and "5045d0056413266e57c625dcd7c365b10e377c52" in version,
            "expected Lean 4.34.1")

    def run(log, *cmd):
        if sys.platform == "darwin":
            pressure = subprocess.check_output(["/usr/sbin/sysctl", "-n",
                                                "kern.memorystatus_vm_pressure_level"], text=True)
            require(pressure.strip() == "1", "memory pressure elevated, stopping")
        start = time.monotonic()
        with open(log, "w") as f:
            status = subprocess.run(cmd, stdout=f, stderr=subprocess.STDOUT)
        require(status.returncode == 0, f"failed, inspect {out / log}")
        print(f"{log} passed in {time.monotonic()-start:.1f}s", flush=True)

    run("cycles.csv", sys.executable, "-B", str(HERE / "walk.py"))
    run("lake.log", "lake", "build", "TurmiteLean.Highways.Recurrence")
    lib = out / ".lake/build/lib/lean"
    require(len(list((lib / "TurmiteLean").rglob("*.olean"))) == 29, "unexpected Lake build")
    os.environ["LEAN_PATH"] = os.pathsep.join([str(lib), str(out)])
    for name in MODULES:
        flags = [] if name == "FourColourAnt" else ["-DwarningAsError=true"]
        run(name + ".log", "lean", "-j1", "-M2900", *flags, "-o", name + ".olean", name + ".lean")
    inspect_axioms(out)
    run("fresh.log", "leanchecker", "--fresh", "-v", "CheckLRLL")
    require("replaying CheckLRLL with --fresh" in (out / "fresh.log").read_text(), "missing replay marker")
    rss = resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss
    print(f"Peak child RSS {rss / (2**20 if sys.platform == 'darwin' else 1024):.1f} MiB")
    print(f"Fresh replay passed. Logs and cycles in {out}")


if __name__ == "__main__":
    main()
