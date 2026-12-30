"""Match the published rows to the Lean terms, audit assumptions and replay proofs."""
import csv
from pathlib import Path
import re
import subprocess

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
NS = "TurmiteLean.Highways.FaceParity"
MODULE = NS + ".Witnesses"


def run(*args, **kwargs):
    return subprocess.run(args, cwd=ROOT, check=True, text=True, **kwargs)


def check():
    with (HERE / "theorems.csv").open(newline="") as f:
        rows = list(csv.DictReader(f))
    if len(rows) != 21 or len({r["word"] for r in rows}) != 21:
        raise ValueError("Expected 21 distinct words")
    tests = ["import " + MODULE, "open " + NS]
    names = []
    for i, row in enumerate(rows):
        w, v, r = row["word"], row["mirror"], int(row["rate"])
        name = NS + ".Words.check_" + w
        group, cap = ("Thirteen", 15) if i < 13 else ("Eight", 16)
        if not (re.fullmatch("L[LR]+", w) and w.translate(str.maketrans("LR", "RL")) == v
                and 0 < r <= cap and row["theorem"] == name and row["module"] == group
                and (len(w) <= 15 if i < 13 else len(w) == 16)):
            raise ValueError(row)
        names.append(name)
        tests.extend([
            f'example : Witnesses.spelling Words.{w} = "{w}" := rfl',
            f'example : Witnesses.spelling Words.{v} = "{v}" := rfl',
            f'example : Credit.Verdict Words.{w} Words.{v} {r} := {name}',
        ])
    run("lake", "build", MODULE)
    run("lake", "env", "lean", "--stdin", input="\n".join(tests) + "\n")
    audit = run("lake", "env", "lean", "scripts/FaceParityAudit.lean",
                stdout=subprocess.PIPE).stdout
    names.extend([MODULE + ".allThirteen", MODULE + ".allEight"])
    expected = "".join(f"'{name}' depends on axioms: [propext, Classical.choice, Quot.sound]\n"
                       for name in names)
    if audit.split() != expected.split() or audit != (HERE / "axioms.txt").read_text():
        raise ValueError("Axiom report mismatch")
    run("lake", "env", "leanchecker", "--fresh", MODULE)
    print("Checked 21 pairs, rates, 23 axiom reports and fresh kernel replay.")


if __name__ == "__main__":
    check()
