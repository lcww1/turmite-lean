"""dryrun_block_vi.py - Phase 3, step 2: dry run of the inserted python block (vi) BEFORE the verifier is placed.

Extracts the inserted block (vi) from A/verify_parity.sh.new, from its first line
"plateau = [*Path('TurmiteLean/Highways/Plateau')..." to its line
"print(f'Kernel dependency audit passed for {len(paudit)} plateau-reduction declarations.')", and executes exactly
that text (with `re`, `Path` and `os` provided, as the verifier's heredoc imports them before it) three times, from the
repository root:
  1. against the step-1(d) dry-run audit (expected: passes; the source scan runs over the five real plateau files);
  2. against that audit with one appended line naming a constant outside TurmiteLean.Highways.Plateau (expected:
     AssertionError from the name pattern);
  3. against that audit with one appended line naming a foundation outside the allowed three (expected:
     AssertionError from the foundation check).
Each run gets its own new folder under A/dryrun_vi/ holding one file plateau_kernel_axiom_audit.txt (refused if the
folder exists). Writes nothing else; reads the repository's plateau files only through the block's own scan.
Run (from the repository root): python3 -I dryrun_block_vi.py
"""
import os
import re
import shutil
import sys
from pathlib import Path

A = "/private/tmp/claude-501/-Users-liamwelsh-Claude-Turmites/1e20a9d8-ce9f-4d83-9e75-3cf8264527d8/scratchpad/pr"
NEW = A + "/verify_parity.sh.new"
DRY = A + "/plateau_audit_dryrun.txt"
FIRST = "plateau = [*Path('TurmiteLean/Highways/Plateau').glob('*.lean'), *Path('scripts/plateau').glob('*.lean')]"
LAST = "print(f'Kernel dependency audit passed for {len(paudit)} plateau-reduction declarations.')"

assert os.getcwd() == "/Users/liamwelsh/Claude/turmite-lean", os.getcwd()
lines = open(NEW, encoding="utf-8").read().split("\n")
assert lines.count(FIRST) == 1 and lines.count(LAST) == 1
i, j = lines.index(FIRST), lines.index(LAST)
block = "\n".join(lines[i:j + 1]) + "\n"
print("block (vi): verifier lines %d-%d (%d lines)" % (i + 1, j + 1, j - i + 1))

base = open(DRY, encoding="utf-8").read()
cases = [
    ("1 dry-run audit as produced", base, None),
    ("2 plus a foreign name", base + "'TurmiteLean.Parity.someForeignConstant' depends on axioms: [propext]\n",
     "AssertionError"),
    ("3 plus a foundation outside the allowed three",
     base + "'TurmiteLean.Highways.Plateau.fakeConstant' depends on axioms: [propext, sorryAx]\n", "AssertionError"),
]
os.makedirs(A + "/dryrun_vi", exist_ok=True)
results = []
for k, (label, audit, expected) in enumerate(cases, start=1):
    folder = A + "/dryrun_vi/case%d" % k
    os.mkdir(folder)  # refuses an existing folder
    with open(folder + "/plateau_kernel_axiom_audit.txt", "x", encoding="utf-8") as f:
        f.write(audit)
    os.environ["EVIDENCE"] = folder
    try:
        exec(compile(block, "verify_parity.sh.new block (vi)", "exec"),
             {"re": re, "Path": Path, "os": os, "__name__": "__dryrun__"})
        outcome = None
        detail = "passed"
    except AssertionError as err:
        outcome = "AssertionError"
        detail = "AssertionError: %s" % (str(err)[:160],)
    ok = outcome == expected
    results.append(ok)
    print("case %s: %s -> %s" % (label, detail, "as expected" if ok else "NOT AS EXPECTED"))
print("RESULT: " + ("all three cases as expected" if all(results) else "UNEXPECTED OUTCOME"))
