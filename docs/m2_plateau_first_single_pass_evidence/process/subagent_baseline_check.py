# Phase 2, step 8: compare every tracked NON-Lean file with the orchestrator's baseline hash list B/tracked.sha256
# (and the archive entries of B/archives_tracked.sha256, a subset of it); Lean files are not read here (the brief:
# "for Lean files rely on git diff"; the closed modules stay unread). Reads the two lists and the non-Lean files they
# name; writes one new file (refused if it exists); starts no process.
# Run: python3 -I baseline_check.py <B dir> <output path>
import hashlib
import os
import sys

BDIR, OUT = sys.argv[1], sys.argv[2]
if os.path.exists(OUT):
    sys.exit("REFUSED: " + OUT + " exists")
REPO = "/Users/liamwelsh/Claude/turmite-lean"


def load(name):
    rows = []
    for line in open(os.path.join(BDIR, name), encoding="utf-8").read().split("\n"):
        if not line:
            continue
        h, p = line.split("  ", 1)
        rows.append((h, p))
    return rows


tracked = load("tracked.sha256")
archives = load("archives_tracked.sha256")
tmap = dict((p, h) for h, p in tracked)
lean = [p for h, p in tracked if p.endswith(".lean")]
other = [(h, p) for h, p in tracked if not p.endswith(".lean")]
diff, missing = [], []
for h, p in other:
    path = os.path.join(REPO, p)
    if not os.path.exists(path):
        missing.append(p)
        continue
    with open(path, "rb") as f:
        if hashlib.sha256(f.read()).hexdigest() != h:
            diff.append(p)
arch_in_tracked = all(tmap.get(p) == h for h, p in archives)
arch_diff = [p for h, p in archives if p in set(diff)]
lines = []
lines.append("B/tracked.sha256: %d entries (%d Lean files, not read here; %d other files hashed)\n"
             % (len(tracked), len(lean), len(other)))
lines.append("other files differing from the baseline: %d %s\n" % (len(diff), diff))
lines.append("other files missing: %d %s\n" % (len(missing), missing))
lines.append("B/archives_tracked.sha256: %d entries; every entry equals its tracked.sha256 entry: %s; archive files "
             "differing: %d\n" % (len(archives), arch_in_tracked, len(arch_diff)))
lines.append("RESULT: %s\n" % ("only the authorised modification differs (scripts/verify_parity.sh)"
                               if diff == ["scripts/verify_parity.sh"] and not missing and arch_in_tracked
                               and not arch_diff else "UNEXPECTED DIFFERENCE"))
with open(OUT, "x", encoding="utf-8") as f:
    f.write("".join(lines))
print("".join(lines))
