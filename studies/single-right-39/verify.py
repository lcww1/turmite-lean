"""Check the length-39 inputs and optionally rebuild from source or replay archived objects."""
import argparse
import csv
import os
import re
from pathlib import Path
import shutil
import subprocess as sp
import sys
from collections import Counter

HERE = Path(__file__).resolve().parent
SEVEN = HERE.parent / "single-right-seven"
sys.path.insert(0, str(SEVEN))
import archive
import build
import check
from generate import PACKAGE, STEP, must, sources


def rows(name):
    with (HERE / name).open() as f:
        return list(csv.DictReader(f))


def inputs():
    must((check.ROOT / "lean-toolchain").read_text().strip() == check.TOOLCHAIN, "toolchain")
    case, = rows("cases.csv")
    row = {k: int(v) for k, v in case.items() if k != "tape_sha256"}
    n = row["n"]
    must(n == 39 and row["period"] == 56*n - 52 and row["segments"] == 162, "case")
    must((row["rights"] + STEP - 1) // STEP == row["segments"], "segment count")
    ledger = (check.ROOT / check.NS / "Ledger.lean").read_text()
    reading, = [s.strip().rstrip(",]") for s in ledger.splitlines() if s.strip().startswith("⟨39,")]
    direction = ("north", "east", "south", "west")[row["heading"]]
    must(reading.startswith(f"⟨39,{row['step']},⟨({row['x']},{row['y']}),.east⟩,.{direction},") and
         row["heading"] == 0 and
         reading.endswith(f",{row['period']},({row['dx']},{row['dy']})⟩"), "ledger entry")
    parts = list(sources(row, row, ledger))
    modules = rows("modules.csv")
    must(len(modules) == len(parts) == len({r["module"] for r in modules}) == 186, "module count")
    must(Counter(r["phase"] for r in modules) ==
         dict(part=162, group=21, entrance=1, join=1, case=1), "phase counts")
    for entry, (phase, short, text, _, _) in zip(modules, parts):
        name = PACKAGE + "." + short
        must(entry["module"] == name and entry["phase"] == phase, name)
        must(check.digest(text.encode()) == entry["source_sha256"], name)
        if phase == "entrance":
            must("  " + reading in text.splitlines(), "reading")
        if phase in {"entrance", "join", "case"}:
            src = HERE / "proofs" / Path(*short.split(".")).with_suffix(".lean")
            must(src.read_bytes() == text.encode(), name)
    grids = rows("grids.csv")
    must([(r["n"], r["index"]) for r in grids] ==
         [("39", str(i)) for i in range(1, 162)], "input grids")
    print("All 186 regenerated sources match, including the three displayed proofs.", flush=True)
    registers(modules)
    return row, parts, grids, case["tape_sha256"]


def registers(modules):
    reference = [(m["module"], m["source_sha256"]) for m in modules]
    objects = rows("objects.csv")
    must([(r["module"], r["source_sha256"]) for r in objects] == reference, "object list")
    must(all(re.fullmatch("[0-9a-f]{64}", r["sha256"]) and int(r["bytes"]) > 0
             for r in objects), "object hashes or sizes")
    replays = rows("replay.csv")
    must([r["module"] for r in replays] == [name for name, _ in reference], "checker targets")
    prev = 0
    for i, entry in enumerate(replays):
        expected_origin = "recovered" if i < 130 else "built"
        batch = int(entry["batch"])
        must(entry["origin"] == expected_origin and entry["exit"] == "0", entry["module"])
        must(1 <= batch and prev <= batch <= prev + 1, "batch order")
        prev = batch

    prefix = "TurmiteLean.Highways.SingleRight.Blank."
    report = audit((HERE / "axioms.txt").read_text())
    must(len(report) == 18, "axiom count")
    for src, n in [("CaseAudit.lean", 5), ("Audit.lean", 18)]:
        expected = [prefix + line.split()[-1] for line in (HERE / src).read_text().splitlines()
                    if line.startswith("#print axioms ")]
        must([name for name, _ in report[:n]] == expected, src)
    print(f"Matched the object register, {prev} recorded replay batches and 18 axiom reports.")


def prepare(work, parent, prior):
    if parent is None:
        return build.prepare(work, None)
    root = work / "objects"
    # Recompile AfterSeven from source. Exclude any partly built length-39 case.
    if prior:
        hashes = archive.inputs(prior)
    else:
        # For a fresh rebuild whose objects can be platform dependent.
        hashes = {str(f.relative_to(parent).with_suffix("")).replace(os.sep, "."): None
                  for f in (parent / "TurmiteLean").rglob("*.olean")}
    for name, expected in hashes.items():
        if name in {PACKAGE + ".Checked39", PACKAGE + ".Case39"} or name.startswith(PACKAGE + ".Finite39."):
            continue
        rel = Path(*name.split(".")).with_suffix(".olean")
        orig = (parent / rel).resolve(strict=True)
        if expected:
            must(archive.sha(orig) == expected, name)
        dst = root / rel
        dst.parent.mkdir(parents=True, exist_ok=True)
        dst.symlink_to(orig)
    env = dict(os.environ, ELAN_TOOLCHAIN=check.TOOLCHAIN, LEAN_NUM_THREADS="1", LEAN_PATH=str(root))
    build.compile_one(work, env, root, "AfterSeven", (SEVEN / "AfterSeven.lean").read_text())
    return env, root


def audit(text):
    reports = re.findall(r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)", text)
    must(not re.search(r"warning:|error:|sorryAx|ofReduceBool", text), text)
    for name, ax in reports:
        names = {x.strip() for x in ax.split(",") if x.strip()}
        must(names <= {"propext", "Classical.choice", "Quot.sound"}, name)
    return reports


def audit_case(work, env, joint):
    file = "Audit.lean" if joint else "CaseAudit.lean"
    shutil.copyfile(HERE / file, work / file)
    output = sp.check_output(["lean", "-j1", file], cwd=work, env=env, text=True)
    expected = audit((HERE / "axioms.txt").read_text())
    must(len(expected) == 18, "axiom register")
    count = 18 if joint else 5
    must(audit(output) == expected[:count], "case or classification axiom reports")
    print(f"Checked the time, least period, drift and {count} axiom reports.", flush=True)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--work", type=Path, help="new scratch directory")
    p.add_argument("--physical", action="store_true", help="regenerate grids and run the literal walk")
    p.add_argument("--parent-objects", type=Path, help="completed seven-case library root")
    p.add_argument("--prior", type=Path, help="check original parent hashes against five-case evidence")
    p.add_argument("--rebuilt-parent", action="store_true",
                   help="trust your own local build of the parent dependencies instead of using archive hashes")
    mode = p.add_mutually_exclusive_group()
    mode.add_argument("--build", action="store_true", help="build and replay all 186 case modules")
    mode.add_argument("--sample", action="store_true", help="build and replay the blank first part")
    mode.add_argument("--replay-objects", type=Path, help="replay all 186 from the recorded library")
    a = p.parse_args()
    row, parts, grids, tape = inputs()
    if bool(a.parent_objects) != bool(a.prior or a.rebuilt_parent) or (a.prior and a.rebuilt_parent):
        p.error("pair --parent-objects with exactly one of --prior and --rebuilt-parent")
    if a.parent_objects and not (a.build or a.replay_objects):
        p.error("--parent-objects requires --build or --replay-objects")
    if not (a.physical or a.sample or a.build or a.replay_objects):
        return
    if not a.work:
        p.error("pass --work with a fresh path")
    work = a.work.resolve()
    for path in (a.parent_objects, a.prior, a.replay_objects):
        if path and path.resolve(strict=True) in work.parents:
            p.error("use scratch outside inputs")
    work.mkdir()
    if a.sample or a.build or a.replay_objects:
        env, objects = prepare(work, a.parent_objects, a.prior)
    if a.build or a.physical:
        propose = check.compiler(work, "propose", check.ROOT / "scripts/single_right_classification/finite.cpp")
        check.check_grids(work, propose, row, grids)
        print("All 161 proposed grids and the compressed endpoint match.", flush=True)
    if a.physical:
        literal = check.compiler(work, "literal", SEVEN / "literal.cpp")
        check.check_literal(literal, row, tape)
        print("Literal endpoint and period tape match.", flush=True)
    if a.sample or a.build:
        for _, short, text, _, _ in parts[:1] if a.sample else parts:
            build.compile_one(work, env, objects, PACKAGE + "." + short, text)
    if a.sample:
        (work / "Sample.lean").write_text(f"import {PACKAGE}.Finite39.Part000\n#print axioms srNamed39p0\n")
        output = sp.check_output(["lean", "-j1", "Sample.lean"], cwd=work, env=env, text=True)
        must([name for name, _ in audit(output)] == ["srNamed39p0"], "sample axiom report")
        print("Checked the sample axiom report.")
    if a.replay_objects:
        recorded = rows("objects.csv")
        must([(r["module"], r["source_sha256"]) for r in recorded] ==
             [(r["module"], r["source_sha256"]) for r in rows("modules.csv")], "replay list")
        for r in recorded:
            name = r["module"]
            rel = Path(*name.split(".")).with_suffix(".olean")
            src, dst = a.replay_objects / rel, objects / rel
            must(not dst.exists() and not dst.is_symlink(), name)
            dst.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(src, dst)
            must(archive.sha(dst) == r["sha256"], name)
            replay = sp.check_output(["leanchecker", "--verbose", name], cwd=work, env=env, text=True)
            must(replay.splitlines() == ["replaying " + name], name)
            print("replay", name, "exit 0", flush=True)
    if a.parent_objects:
        build.compile_one(work, env, objects, "After39", (HERE / "After39.lean").read_text())
    if a.build or a.replay_objects:
        audit_case(work, env, a.parent_objects is not None)


if __name__ == "__main__":
    main()
