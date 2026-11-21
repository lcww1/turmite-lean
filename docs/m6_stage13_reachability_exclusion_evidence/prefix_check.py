#!/usr/bin/env python3
"""Byte-prefix check of docs/m6_stage13_reachability_audit_report.md against its committed blob at the baseline.

Opens exactly one repository file (printed below) and reads one blob through `git -C <repo> cat-file blob`.
Exit 0 iff the committed blob is an exact byte prefix of the working file and all expected numbers hold.
Phase A2 refresh (2026-11-21): the expected numbers are those of the REVISED correction section, re-placed by the
orchestrating session on 2026-11-21 at 01:39:44 GMT (367 lines, 30,446 bytes; 4,621 bytes and 50 lines appended; line
318 empty, the heading at line 319). The first version (2026-11-20; 354 lines, 29,177 bytes, sha256 b1d73605...) was
checked by the earlier text of this script; its output is kept as audit_report_prefix_check_first_version.txt.
"""
import hashlib
import subprocess
import sys
import datetime

REPO = "/Users/liamwelsh/Claude/turmite-lean"
REL = "docs/m6_stage13_reachability_audit_report.md"
BASE = "4e2dbd47e4f64951b95b35c5eab717982c34f1d5"
EXPECT = {
    "work_lines": 367, "work_bytes": 30446,
    "work_sha": "38a05b6d22c9c2e5d33e1da4025cc731cd0c16a40aa48e04a88cd8d95e408b17",
    "blob_lines": 317, "blob_bytes": 25825,
    "blob_sha": "bb512f45bd73ba0b383bb7f3fee581fa1a213e34f4e2a826b0b8fabc583eed31",
    "tail_bytes": 4621, "tail_lines": 50, "heading_line": 319,
}
HEADING = "## Corrections (2026-11-20, appended by the m6-stage13-reachability-exclusion milestone)"

def sha(b):
    return hashlib.sha256(b).hexdigest()

def main():
    ok = True
    print("# audit_report_prefix_check — the REVISED correction section (re-placed 2026-11-21 01:39:44 GMT): "
          "byte-prefix check of the appended audit report")
    print("time (UTC):", datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%d %H:%M:%S"))
    path = REPO + "/" + REL
    print("file opened:", path)
    with open(path, "rb") as fh:
        work = fh.read()
    cmd = ["git", "-C", REPO, "cat-file", "blob", BASE + ":" + REL]
    print("blob read by:", " ".join(cmd))
    blob = subprocess.run(cmd, check=True, capture_output=True).stdout
    facts = {
        "work_lines": work.count(b"\n"), "work_bytes": len(work), "work_sha": sha(work),
        "blob_lines": blob.count(b"\n"), "blob_bytes": len(blob), "blob_sha": sha(blob),
    }
    for k in ["work_lines", "work_bytes", "work_sha", "blob_lines", "blob_bytes", "blob_sha"]:
        good = facts[k] == EXPECT[k]
        ok &= good
        print(f"{k:11s} = {facts[k]}   expected {EXPECT[k]}   {'OK' if good else 'MISMATCH'}")
    prefix = work[: len(blob)]
    is_prefix = prefix == blob
    ok &= is_prefix
    print(f"first {len(blob)} bytes of the working file == committed blob: {is_prefix}")
    print(f"sha256 of the working file's first {len(blob)} bytes: {sha(prefix)}")
    tail = work[len(blob):]
    nl = b"\n"
    print("appended bytes: %d; appended lines: %d" % (len(tail), tail.count(nl)))
    good = len(tail) == EXPECT["tail_bytes"] and tail.count(nl) == EXPECT["tail_lines"]
    ok &= good
    print("appended bytes and lines as expected (%d, %d): %s" % (EXPECT["tail_bytes"], EXPECT["tail_lines"], good))
    lines = work.decode("utf-8").split("\n")
    # run 1 (23:57:12 UTC) wrongly expected the heading AT line 318; line 318 is empty.
    first_idx = blob.count(nl)            # 0-based index of line 318 (1-based)
    print("line %d (first appended line): %r" % (first_idx + 1, lines[first_idx]))
    good = lines[first_idx] == ""
    ok &= good
    print("line %d is empty: %s" % (first_idx + 1, good))
    k = first_idx
    while k < len(lines) and lines[k] == "":
        k += 1
    print("first non-empty appended line is line %d: %r" % (k + 1, lines[k]))
    good = lines[k] == HEADING
    ok &= good
    print("first non-empty appended line is the expected heading:", good)
    good = k + 1 == EXPECT["heading_line"]
    ok &= good
    print("the heading is at line %d: %s" % (EXPECT["heading_line"], good))
    good = sum(1 for t in lines if t == HEADING) == 1
    ok &= good
    print("no appended line repeats the heading elsewhere:", good)
    print("blob ends with a newline:", blob.endswith(b"\n"))
    print("RESULT:", "PASS" if ok else "FAIL")
    return 0 if ok else 1

if __name__ == "__main__":
    sys.exit(main())
