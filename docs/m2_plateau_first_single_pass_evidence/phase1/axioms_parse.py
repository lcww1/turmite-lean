# Parse "#print axioms" results from a Lean output file: one record per declaration, axiom lists joined across lines.
# Usage: python3 -I axioms_parse.py <lean output file>
import re
import sys

text = open(sys.argv[1], encoding="utf-8").read()
allowed = {"propext", "Classical.choice", "Quot.sound"}
recs = []
for m in re.finditer(r"'([^']+)' depends on axioms: \[([^\]]*)\]", text):
    axs = [a.strip() for a in m.group(2).replace("\n", " ").split(",") if a.strip()]
    recs.append((m.group(1), axs))
for m in re.finditer(r"'([^']+)' does not depend on any axioms", text):
    recs.append((m.group(1), []))
bad = 0
for name, axs in recs:
    extra = [a for a in axs if a not in allowed]
    if extra:
        bad += 1
    print(f"{name}\t[{', '.join(axs)}]" + (f"\tNOT ALLOWED: {extra}" if extra else ""))
print(f"records: {len(recs)}; with a disallowed entry: {bad}")
sets = {}
for name, axs in recs:
    sets.setdefault(tuple(axs), []).append(name)
for k, v in sets.items():
    print(f"axiom set [{', '.join(k)}]: {len(v)} declarations")
