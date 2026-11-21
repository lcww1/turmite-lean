#!/usr/bin/env python3
"""Check that every passage the appended correction section quotes from the committed audit report occurs there,
at the lines the section names. Reads the committed blob through git (one command, printed) only.
Phase A2 refresh (2026-11-21): this text checks the REVISED correction section, re-placed by the orchestrating session
on 2026-11-21 at 01:39:44 GMT (367 lines, 30,446 bytes). That section names BOTH places of the phrase "a genuinely
additional necessary condition" (the status paragraph, lines 3-4, and the verdict, line 204); this script now finds the
phrase at lines 3-4 AND at line 204 and requires exactly these two occurrences in the committed text. The first version
of the section (2026-11-20; 354 lines, 29,177 bytes) was checked by the earlier text of this script; its output is kept
as correction_quote_check_first_version_output.txt."""
import subprocess
import sys

REPO = "/Users/liamwelsh/Claude/turmite-lean"
REL = "docs/m6_stage13_reachability_audit_report.md"
BASE = "4e2dbd47e4f64951b95b35c5eab717982c34f1d5"
print("# correction_quote_check — the REVISED correction section (re-placed 2026-11-21 01:39:44 GMT): its quotations "
      "from the committed report")
cmd = ["git", "-C", REPO, "cat-file", "blob", BASE + ":" + REL]
print("blob read by:", " ".join(cmd))
lines = subprocess.run(cmd, check=True, capture_output=True).stdout.decode("utf-8").split("\n")
print("committed lines:", len(lines) - 1)

PHRASE = "a genuinely additional necessary condition"
QUOTES = [
    ("row (line 194)", (194, 194),
     "| first occurrence at 13 | `blankResidualOccurrence_lower_bound_thirteen`; none | an occurrence for (σ′, V₁₃) | already satisfied | NoOcc |"),
    ("sentence (lines 88-89)", (88, 89),
     "The certificate, the run families and the record see only parities, for which −1 and +1 agree: this information is absent from C13, Z13, HC13 and Cor13."),
    ("verdict clause (lines 204-205)", (204, 205),
     "C13, Z13, HC13 and Cor13 see neither the direction of a symbol change nor any stage but 13"),
    ("status phrase (lines 3-4)", (3, 4), PHRASE),
    ("verdict phrase (line 204)", (204, 204), PHRASE),
]
ok = True
joined = " ".join(lines)
for label, (a, b), q in QUOTES:
    span = " ".join(lines[a - 1:b])
    found = q in span
    ok &= found
    print("%-32s lines %d-%d contain the quoted text: %s" % (label, a, b, found))
    # also: the occurrences in the whole committed text (lines joined by one space)
    print("%-32s occurrences in the whole committed text (lines joined by one space): %d" % (label, joined.count(q)))
n = joined.count(PHRASE)
good = n == 2
ok &= good
print("the phrase %r occurs exactly twice in the committed text (lines 3-4 and line 204): %s (%d)" % (PHRASE, good, n))
print("RESULT:", "PASS" if ok else "FAIL")
sys.exit(0 if ok else 1)
