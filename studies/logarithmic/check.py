"""Build the two ledgers with the existing walker in a clean, offline Lake project."""
import csv
from hashlib import sha256
import io
import itertools
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
# Unmodified Lean files at josh150/rrrll-logarithmic-growth a113641a1e73fc54e25b547cce4722e2f3e37c6a
UPSTREAM = {
    "Check.lean": "7d51a384bbb852590067df051842878d293035dc1c8662419cdf942f18b5263d",
    "Root0.lean": "3daf9870fa00ece0b872af9dd55286c724a797195cdd55c9bcfe87492f39761f",
    "Root1.lean": "f26938ccfa6239c1d3b2124c39ed8fd0e7df5385d4ce4773d9a6495ccb6dfbd6",
    "Search.lean": "22523c1def4d8388dac48f12f46a8338272ed6632acf6eea85b57883f0dbefbd",
}
PREFIX = "TurmiteLean.Highways.PairedCrossings."
BRIDGE = ["one_step", "trajectory", "highway_iff", "consequences"]
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def require(ok, detail):
    if not ok:
        raise ValueError(detail)


def catalogue():
    words = sorted(("L" + "".join(xs) for k in range(16) for xs in itertools.product("LR", repeat=k)
                    if re.fullmatch(r"(?:L{3,}RR)+L*", "L" + "".join(xs))), key=lambda w: (len(w), w))
    require(len(words) == 167, "Enumeration changed")
    table = io.StringIO()
    csvout = csv.writer(table, lineterminator="\n")
    csvout.writerow(["word", "growth", "first_returns"])
    checks = ["import ReturnLedger", "open TurmiteLean TurmiteLean.Highways",
              "open TurmiteLean.Highways.PairedCrossings"]
    for w in words:
        growth, trips = "Audit.word_" + w, PREFIX + "returns_" + w
        csvout.writerow([w, growth, trips])
        checks.extend([f'example : Atlas.Growth "{w}" := {growth}',
                       f'example : ¬ Memory.Highway (literal "{w}" (by decide)) blank ∧',
                       f'    Excursions.DeepRead (literal "{w}" (by decide)) blank := {trips}'])
    require((HERE / "theorems.csv").read_bytes() == table.getvalue().encode(), "Theorem list mismatch")
    names = (["Audit.word_" + w for w in words] + [PREFIX + name for name in BRIDGE]
             + [PREFIX + "returns_" + w for w in words])
    checks.extend("#print axioms " + name for name in names)
    return names, "\n".join(checks) + "\n"


def stage(root):
    for src in [*HERE.glob("*.lean"), HERE / "lean-toolchain", HERE / "lakefile.toml",
                HERE / "lake-manifest.json"]:
        shutil.copyfile(src, root / src.name)
    studies = HERE.parent
    shutil.copytree(studies / "coverage/TurmiteLean", root / "TurmiteLean")
    shutil.copytree(studies / "short-powers/Memory", root / "TurmiteLean/Highways/Memory")
    for folder, names in [("short-powers", ("Power", "Mirrors")),
                          ("return-excursions", ("Fork", "Return", "Wide", "Results"))]:
        for name in names:
            shutil.copyfile(studies / folder / (name + ".lean"), root / (name + ".lean"))
    with (root / "lakefile.toml").open("a") as f:
        f.write("""
[[lean_lib]]
name = "TurmiteLean"

[[lean_lib]]
name = "Integrated"
roots = ["Power", "Mirrors", "Fork", "Return", "Wide", "Results", "Bridge", "ReturnLedger"]
""")


def check(root):
    names, audit = catalogue()
    for name, digest in UPSTREAM.items():
        require(sha256((HERE / name).read_bytes()).hexdigest() == digest, "Upstream file differs: " + name)
    stage(root)
    def run(*args, **kw):
        return subprocess.run(args, check=True, cwd=root, **kw)

    version = run("lake", "env", "lean", "--version", stdout=subprocess.PIPE, text=True).stdout.strip()
    print(version, flush=True)
    require(version.startswith("Lean (version 4.37.0,"), "Expected Lean 4.37.0")
    run("lake", "build", "ReturnLedger")
    lib = root / ".lake/build/lib/lean"
    modules = sorted(".".join(p.relative_to(lib).with_suffix("").parts) for p in lib.rglob("*.olean"))
    require({"Ledger", "ReturnLedger", "Bridge", "TurmiteLean.Highways.WordWalker", "Wide"} <= set(modules),
            "Missing proof modules")
    run("lake", "env", "leanchecker", *modules)
    lines = run("lake", "env", "lean", "--stdin", input=audit.encode(), stdout=subprocess.PIPE).stdout
    # Lean wraps long declaration names at different positions. Only join
    # continuations of a comma-separated list, preserving report boundaries.
    lines = re.sub(rb",\n +", b", ", lines)
    expected = (HERE / "axioms.txt").read_bytes() + (HERE / "return-axioms.txt").read_bytes()
    require(lines == expected, "Unexpected axiom output")
    reports = lines.decode().splitlines()
    require(len(reports) == len(names), "Wrong report count")
    for name, report in zip(names, reports):
        prefix = f"'{name}' depends on axioms: ["
        require(report.startswith(prefix) and report.endswith("]")
                and set(report[len(prefix):-1].split(", ")) <= ALLOWED, report)
    print(f"Kernel replay passed for {len(modules)} modules. Checked both statements per word "
          f"for 167 words and matched {len(names)} axiom reports.")


if __name__ == "__main__":
    os.environ.pop("LEAN_PATH", None)
    os.environ.setdefault("LEAN_NUM_THREADS", "3")
    with tempfile.TemporaryDirectory() as tmp:
        check(Path(tmp).resolve())
