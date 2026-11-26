"""place_evidence_batch2.py - Phase 3, steps 6 and 7 of the M2 plateau end-strip milestone: places the second batch of
files into docs/m2_plateau_end_strip_evidence. It replaces the batch2 branch of place_evidence.py (placed with batch 1),
which was never run: that branch named the first, superseded outputs of the table and of the failures file. Each file
is placed ONCE (destination opened with mode 'x'), written from the source bytes, given mode 644, and its sha256 is
compared with the source's; no destination ends in .lean, .olean, .ilean or .ndjson; no link is made. Reads and writes
files only; starts no process. Run alone in its command: python3 -I place_evidence_batch2.py <scratch dir>"""
import hashlib
import os
import sys

S = sys.argv[1]
EV = "/Users/liamwelsh/Claude/turmite-lean/docs/m2_plateau_end_strip_evidence"
assert os.path.isdir(EV) and not os.path.islink(EV), EV
plan = [
    (os.path.join(S, "ev", "theorem_correspondence_v3.md"), "theorem_correspondence.md"),
    (os.path.join(S, "scripts", "make_theorem_correspondence_v3.py"), "make_theorem_correspondence.py"),
    (os.path.join(S, "scripts", "make_theorem_correspondence.py"), "make_theorem_correspondence_superseded_v1.py"),
    (os.path.join(S, "scripts", "make_theorem_correspondence_v2.py"), "make_theorem_correspondence_superseded_v2.py"),
    (os.path.join(S, "scripts", "make_correspondence_v2.py"), "make_correspondence_v2.py"),
    (os.path.join(S, "scripts", "make_correspondence_v3.py"), "make_correspondence_v3.py"),
    (os.path.join(S, "ev", "failures_and_reruns_v3.txt"), "failures_and_reruns.txt"),
    (os.path.join(S, "scripts", "make_failures_and_reruns_v3.py"), "make_failures_and_reruns.py"),
    (os.path.join(S, "scripts", "place_evidence_batch2.py"), "place_evidence_batch2.py"),
]
for src, dst in plan:
    assert not dst.endswith((".lean", ".olean", ".ilean", ".ndjson")), dst
    assert os.path.isfile(src) and not os.path.islink(src), src
    assert not os.path.lexists(os.path.join(EV, dst)), dst
for src, dst in plan:
    data = open(src, "rb").read()
    path = os.path.join(EV, dst)
    with open(path, "xb") as f:
        f.write(data)
    os.chmod(path, 0o644)
    back = open(path, "rb").read()
    assert hashlib.sha256(data).hexdigest() == hashlib.sha256(back).hexdigest(), (src, dst)
    print("%s  %8d  %s  <- %s" % (hashlib.sha256(back).hexdigest(), len(back), dst, src))
print("placed %d files (batch 2); every destination's sha256 equals its source's" % len(plan))
