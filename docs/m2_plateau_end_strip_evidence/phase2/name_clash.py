# Look for existing whole-word uses of the 34 names fixed by D2 (2 definitions, 32 theorems) in the tracked Lean
# files named one by one in lean_files_noreplay.txt (git ls-files | grep -v Replay). Prints file:line and the name only
# (not the line's text). Reads named files only; writes one output file under A. Starts no process.
import os, re
ROOT = "/Users/liamwelsh/Claude/turmite-lean"
A = "/private/tmp/claude-501/-Users-liamwelsh-Claude-Turmites/1e20a9d8-ce9f-4d83-9e75-3cf8264527d8/scratchpad/pes"
NAMES = ["labelDifference", "returnMask", "labelDifference_admissible", "field_eq_toggle",
         "returnMask_visitCount_zero", "returnMask_visitCount_one_zero", "returnMask_not_companion",
         "returnMask_visitCount_two_zero", "returnMask_off_origin_curves", "field_shadow", "visitCount_shadow",
         "visited_shadow", "same_plateau_visited_eq", "firstReturn_odd", "lastReturn_even",
         "firstReturn_ne_lastReturn", "nonempty_proper", "end_strip_records_ne", "collision_margin",
         "collision_margin_odd", "collision_margin_exists", "equal_visited_mem_plateau", "end_strip_isolated",
         "last_odd_return_mem", "last_odd_return_isolated", "third_last_odd_return_mem",
         "third_last_odd_return_isolated", "H4_lower", "H4_unbounded", "tour_H4_mono", "tour_H4_unbounded",
         "tour_H4_strict_increase", "late_nonempty_plateau", "infinitely_many_isolated_odd_returns"]
assert len(NAMES) == 34 and len(set(NAMES)) == 34
names = [l.strip() for l in open(os.path.join(A, "lean_files_noreplay.txt"), encoding="utf-8") if l.strip()]
for n in names:
    if "Replay" in n or not n.endswith(".lean"):
        raise SystemExit("unexpected name: %r" % n)
pats = {nm: re.compile(r"(?<![A-Za-z0-9_'.])" + re.escape(nm) + r"(?![A-Za-z0-9_'])") for nm in NAMES}
qual = {nm: re.compile(r"\." + re.escape(nm) + r"(?![A-Za-z0-9_'])") for nm in NAMES}
res = ["files searched: %d" % len(names)]
found = 0
for rel in names:
    with open(os.path.join(ROOT, rel), "rb") as f:
        lines = f.read().decode("utf-8", errors="replace").split("\n")
    for k, line in enumerate(lines, start=1):
        for nm in NAMES:
            if pats[nm].search(line) or qual[nm].search(line):
                found += 1
                res.append("%s:%d: %s" % (rel, k, nm))
res.append("whole-word occurrences found: %d" % found)
with open(os.path.join(A, "name_clash_out.txt"), "x", encoding="utf-8") as g:
    g.write("\n".join(res) + "\n")
print("\n".join(res))
