"""append_section.py - Phase 2, step 1: append the pinned review-correction section to the report, once.

Checks before: the report's size and sha256, the section's size and sha256 (aborts, writing nothing, on any mismatch).
Then opens the report in append mode and writes the section's bytes once. Checks after: the new size, the sha256 of
the first 47,242 bytes, the sha256 of the remaining bytes, and that the file is exactly the old bytes followed by the
section. Prints the new sha256. Starts no process; reads only the two files named below; writes only the report, and
only by that one append; renames, copies, moves or chmods nothing.
Run: python3 -I append_section.py
"""
import hashlib
import sys

REPORT = "/Users/liamwelsh/Claude/turmite-lean/docs/m2_growth_clock_integration_report.md"
SECTION = ("/private/tmp/claude-501/-Users-liamwelsh-Claude-Turmites/1e20a9d8-ce9f-4d83-9e75-3cf8264527d8/"
           "scratchpad/pr_inputs_phase2/correction_section_v3.md")
OLD_SHA = "2332055623cb97806fa2887d6a681be21262f26c063651b5bc8df50be0266bf7"
OLD_SIZE = 47242
SEC_SHA = "fed958dc3113ed9a916ce0d7fcd65b445b680389a0b07fb632dfe37cf63b9f87"
SEC_SIZE = 10419
NEW_SIZE = 57661


def sha(b):
    return hashlib.sha256(b).hexdigest()


with open(REPORT, "rb") as f:
    before = f.read()
if len(before) != OLD_SIZE or sha(before) != OLD_SHA:
    sys.exit("ABORT, nothing written: the report is %d bytes, sha256 %s" % (len(before), sha(before)))
with open(SECTION, "rb") as f:
    section = f.read()
if len(section) != SEC_SIZE or sha(section) != SEC_SHA:
    sys.exit("ABORT, nothing written: the section is %d bytes, sha256 %s" % (len(section), sha(section)))
print("before:  report  %d bytes, sha256 %s" % (len(before), sha(before)))
print("section: %d bytes, sha256 %s" % (len(section), sha(section)))

with open(REPORT, "ab") as f:
    written = f.write(section)
print("append: %d bytes written in one write, report opened in append mode" % written)

with open(REPORT, "rb") as f:
    after = f.read()
checks = [
    ("size is %d" % NEW_SIZE, len(after) == NEW_SIZE),
    ("first %d bytes keep sha256 %s" % (OLD_SIZE, OLD_SHA), sha(after[:OLD_SIZE]) == OLD_SHA),
    ("remaining %d bytes have the section's sha256 %s" % (SEC_SIZE, SEC_SHA), sha(after[OLD_SIZE:]) == SEC_SHA),
    ("file equals the old bytes followed by the section", after == before + section),
]
for label, ok in checks:
    print(("PASS  " if ok else "FAIL  ") + label)
print("after:   report  %d bytes, sha256 %s" % (len(after), sha(after)))
print("RESULT: " + ("APPEND OK" if all(ok for _, ok in checks) else "APPEND CHECK FAILED"))
