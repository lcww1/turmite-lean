# Phase 2 step 4: generate A/conform.lean from OPEN/targets_fixed.lean, copying every fixed proposition verbatim.
# Reads one named file; writes one new file under A (refuses an existing one). Starts no process.
import re
OPEN = "/private/tmp/claude-501/-Users-liamwelsh-Claude-Turmites/1e20a9d8-ce9f-4d83-9e75-3cf8264527d8/scratchpad/pes_inputs_open"
A = "/private/tmp/claude-501/-Users-liamwelsh-Claude-Turmites/1e20a9d8-ce9f-4d83-9e75-3cf8264527d8/scratchpad/pes"
src = open(OPEN + "/targets_fixed.lean", encoding="utf-8").read()
lines = src.split("\n")

rows = []  # (row, name, prop)
k = 0
while k < len(lines):
    m = re.match(r"^-- ([SEIN]\d+) ([A-Za-z_0-9']+)\b", lines[k])
    if m:
        row, name = m.group(1), m.group(2)
        assert lines[k + 1].startswith("#check ("), (k, lines[k + 1])
        block = [lines[k + 1][len("#check ("):]]
        j = k + 1
        while not block[-1].endswith(" : Prop)"):
            j += 1
            block.append(lines[j])
        block[-1] = block[-1][: -len(" : Prop)")]
        rows.append((row, name, "\n".join(block)))
        k = j + 1
    else:
        k += 1

order = ["S%d" % n for n in range(1, 11)] + ["E%d" % n for n in range(0, 9)] + \
        ["I%d" % n for n in range(0, 6)] + ["N%d" % n for n in range(1, 8)]
assert [r[0] for r in rows] == order, [r[0] for r in rows]
assert len(rows) == 32

DEF1 = ("noncomputable def labelDifference (i j : Nat) : Labels :=\n"
        "  fun q => historyParity Parity.blank blank_blockAligned i q + historyParity Parity.blank blank_blockAligned j q")
DEF2 = "def returnMask (i j : Nat) : Cell → Prop := changeMask (labelDifference i j)"
assert DEF1 in src and DEF2 in src

public = {
    "Shadow": ["labelDifference", "returnMask", "labelDifference_admissible", "field_eq_toggle",
               "returnMask_visitCount_zero", "returnMask_visitCount_one_zero", "returnMask_not_companion",
               "returnMask_visitCount_two_zero", "returnMask_off_origin_curves", "field_shadow_step", "field_shadow",
               "visitCount_shadow", "visited_shadow_step", "visited_shadow"],
    "EndStrip": ["same_plateau_visited_eq", "firstReturn_odd", "lastReturn_even", "firstReturn_ne_lastReturn",
                 "nonempty_proper", "end_strip_records_ne", "collision_margin", "collision_margin_odd",
                 "collision_margin_exists", "equal_visited_mem_plateau", "end_strip_isolated", "last_odd_return_mem",
                 "last_odd_return_isolated", "third_last_odd_return_mem", "third_last_odd_return_isolated"],
    "Infinitude": ["H4_lower", "H4_unbounded", "tour_H4_mono", "tour_H4_unbounded", "tour_H4_flat_of_no_increase",
                   "tour_H4_strict_increase", "late_nonempty_plateau", "infinitely_many_isolated_odd_returns"],
}
names_all = [n for v in public.values() for n in v]
assert len(names_all) == 37 and len(set(names_all)) == 37
for _, name, _ in rows:
    assert name in names_all, name

out = []
out.append("import TurmiteLean.Highways.PlateauSeparation.Infinitude")
out.append("")
out.append("/-! Conformance check of the M2 plateau end-strip modules (scratch; not a repository file). Every fixed")
out.append("proposition of `targets_fixed.lean` is copied verbatim by script and checked against the declared theorem;")
out.append("two `rfl` examples check the two definitions against their reference forms. -/")
out.append("")
out.append("namespace TurmiteLean.Highways.PlateauSeparation")
out.append("open TurmiteLean.Parity GrowthClock AreaClock ZeroTours Plateau")
out.append("")
out.append("-- Def1 and Def2: the reference forms")
out.append("example (i j : Nat) : labelDifference i j =")
out.append("    (fun q => historyParity Parity.blank blank_blockAligned i q + historyParity Parity.blank blank_blockAligned j q :")
out.append("      Labels) := rfl")
out.append("example (i j : Nat) : returnMask i j = changeMask (labelDifference i j) := rfl")
out.append("")
for row, name, prop in rows:
    out.append("-- %s %s" % (row, name))
    out.append("example : (%s : Prop) := @%s" % (prop, name))
out.append("")
for mod, names in public.items():
    out.append("-- public declarations of %s" % mod)
    for n in names:
        out.append("#check @%s" % n)
for mod, names in public.items():
    for n in names:
        out.append("#print axioms %s" % n)
out.append("")
out.append("end TurmiteLean.Highways.PlateauSeparation")
text = "\n".join(out) + "\n"
with open(A + "/conform.lean", "x", encoding="utf-8") as g:
    g.write(text)
print("conform.lean written: %d fixed propositions as examples, 2 rfl examples, %d #check, %d #print axioms lines" % (
    len(rows), len(names_all), len(names_all)))
