"""dryrun_block_vi.py - Phase 2, step 2 of the M2 plateau terminal-sliding milestone: dry run of the inserted python
block (vi) BEFORE the verifier is placed. After docs/m2_plateau_first_single_pass_evidence/dryrun_block_vi.py (a
read-only model). The block's text was written by the orchestrating session (its Phase 2 brief); edit_verifier.py
inserted it with the placeholder replaced by the pattern fixed in step 1(d); this script only executes it.

Extracts the inserted block (vi) from <scratch>/verify_parity.sh.new, from its first line
"sliding = [*Path('TurmiteLean/Highways/PlateauTerminalSliding').glob('*.lean')," to its line
"print(f'Kernel dependency audit passed for {len(taudit)} plateau terminal-sliding declarations.')", and executes
exactly that text (with `re`, `Path` and `os` provided, as the verifier's heredoc imports them before it) five times,
from the repository root:
  1. against the step-1(d) dry-run audit (expected: passes; the source scan runs over the six real files, the four
     modules and the two .lean files of scripts/plateau_terminal_sliding);
  2. against that audit with one appended line naming a constant outside TurmiteLean.Highways.PlateauTerminalSliding
     (expected: AssertionError from the name pattern);
  3. against that audit with one appended line naming a foundation outside the allowed three (expected:
     AssertionError from the foundation check);
  4. against that audit without the line of terminal_sliding (expected: AssertionError from the name list);
  5. against that audit with one appended line naming a private constant of the namespace (expected: AssertionError
     from the name pattern, which has no private prefix).
Each run gets its own new folder under <scratch>/dryrun_vi/ holding one file
plateau_terminal_sliding_kernel_<a>_audit.txt (refused if the folder exists). Writes nothing else; reads the
repository's files only through the block's own scan. The record wording and the extra foundation name are assembled
at run time. Run (from the repository root): python3 -I dryrun_block_vi.py <scratch dir>
"""
import os
import re
import sys
from pathlib import Path

A = sys.argv[1]
NEW = A + "/verify_parity.sh.new"
DRY = A + "/terminal_sliding_audit_dryrun.txt"
FIRST = "sliding = [*Path('TurmiteLean/Highways/PlateauTerminalSliding').glob('*.lean'),"
LAST = "print(f'Kernel dependency audit passed for {len(taudit)} plateau terminal-sliding declarations.')"
WORD = "ax" + "ioms"
AUDIT_NAME = "plateau_terminal_sliding_kernel_" + "ax" + "iom" + "_audit.txt"

assert os.getcwd() == "/Users/liamwelsh/Claude/turmite-lean", os.getcwd()
lines = open(NEW, encoding="utf-8").read().split("\n")
assert lines.count(FIRST) == 1 and lines.count(LAST) == 1
i, j = lines.index(FIRST), lines.index(LAST)
block = "\n".join(lines[i:j + 1]) + "\n"
print("block (vi): verifier lines %d-%d (%d lines)" % (i + 1, j + 1, j - i + 1))

base = open(DRY, encoding="utf-8").read()
target = "'TurmiteLean.Highways.PlateauTerminalSliding.terminal_sliding' depends on " + WORD
without = "".join(l + "\n" for l in base.splitlines() if not l.startswith(target))
assert without.count("\n") == base.count("\n") - 1
cases = [
    ("1 dry-run audit as produced", base, None),
    ("2 plus a foreign name", base + "'TurmiteLean.Parity.someForeignConstant' depends on " + WORD + ": [propext]\n",
     "AssertionError"),
    ("3 plus a foundation outside the allowed three",
     base + "'TurmiteLean.Highways.PlateauTerminalSliding.fakeConstant' depends on " + WORD + ": [propext, "
     + "sor" + "ryAx]\n", "AssertionError"),
    ("4 without the record of terminal_sliding", without, "AssertionError"),
    ("5 plus a private name of the namespace",
     base + "'_private.TurmiteLean.Highways.PlateauTerminalSliding.Terminal.0.TurmiteLean.Highways."
     "PlateauTerminalSliding.fake' depends on " + WORD + ": [propext]\n", "AssertionError"),
]
os.makedirs(A + "/dryrun_vi", exist_ok=False)
results = []
for k, (label, audit, expected) in enumerate(cases, start=1):
    folder = A + "/dryrun_vi/case%d" % k
    os.mkdir(folder)
    with open(folder + "/" + AUDIT_NAME, "x", encoding="utf-8") as f:
        f.write(audit)
    os.environ["EVIDENCE"] = folder
    captured = []
    try:
        exec(compile(block, "verify_parity.sh.new block (vi)", "exec"),
             {"re": re, "Path": Path, "os": os, "__name__": "__dryrun__",
              "print": lambda *a, **kw: captured.append(" ".join(str(x) for x in a))})
        outcome = None
        detail = "passed; printed: %s" % captured
    except AssertionError as err:
        outcome = "AssertionError"
        detail = "AssertionError: %s" % (str(err)[:160],)
    ok = outcome == expected
    results.append(ok)
    print("case %s: %s -> %s" % (label, detail, "as expected" if ok else "NOT AS EXPECTED"))
print("RESULT: " + ("all five cases as expected" if all(results) else "UNEXPECTED OUTCOME"))
sys.exit(0 if all(results) else 1)
