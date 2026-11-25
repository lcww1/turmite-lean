"""make_conform_v2.py - Phase 2, step 4: write A/conform.lean (refuses an existing file).

Version 2 of make_conform.py (kept): the line printing each row type is built by concatenation, because the literal
'%' of `type_of%` broke a %-format string in version 1.
Reads OPEN/targets_fixed.lean (the 35 fixed propositions, in file order) and the three new modules (named files) for
their public declarations; writes one new file under A. Starts no process.
Run: python3 -I make_conform_v2.py
"""
import os
import re
import sys

OPEN = "/private/tmp/claude-501/-Users-liamwelsh-Claude-Turmites/1e20a9d8-ce9f-4d83-9e75-3cf8264527d8/scratchpad/pr_inputs_open"
A = "/private/tmp/claude-501/-Users-liamwelsh-Claude-Turmites/1e20a9d8-ce9f-4d83-9e75-3cf8264527d8/scratchpad/pr"
PLATEAU = "/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Highways/Plateau"
OUT = A + "/conform.lean"

ROWS = [  # D2 of the brief, in the order of targets_fixed.lean
    ("G1", "finish_eq_T_firstReturn"), ("G2", "start_eq_T_lastReturn"), ("G3", "zeroGap_eq"),
    ("A1", "footprint_nodup"), ("A2", "footprint_length"), ("A3", "mem_footprint"),
    ("B1", "area_of_mem_interval"), ("B2", "area_eq_iff_mem_interval"), ("B3", "area_eq_iff_presented"),
    ("B4", "plateau_correspondence"),
    ("K1", "firstReturn_le_lastReturn_succ"), ("K2", "empty_iff_same_tour"), ("K3", "empty_no_return"),
    ("K4", "singleton_return"), ("K5", "proper_interval"), ("K6", "zeroGap_eq_zero_iff"),
    ("C1", "presenting_length"), ("C2", "equal_visited_same_plateau"), ("C3", "odd_collision_same_plateau"),
    ("E1", "zeroGap_lt"), ("E2", "Z_zero"), ("E3", "three_Z_lt"), ("E4", "first_hits_le"),
    ("E5", "time_lt_area_exp"),
    ("P1", "gap_of_equalVisited"), ("P2", "equalVisited_of_gap"), ("P3", "zeroWork_of_gap"),
    ("P4", "gap_of_zeroWork"), ("P5", "timeArea_of_zeroWork"), ("P6", "zeroWork_of_timeArea"),
    ("Q1", "equalVisitedBound_iff_gapBound"), ("Q2", "gapBound_imp_zeroWorkBound"),
    ("Q3", "zeroWorkBound_imp_gapBound"), ("Q4", "zeroWorkBound_iff_timeAreaBound"),
    ("Q5", "polynomial_bounds_equivalent"),
]

if os.path.exists(OUT):
    sys.exit("REFUSED: " + OUT + " exists")

src = open(OPEN + "/targets_fixed.lean", encoding="utf-8").read()
props = re.findall(r"#check \((.*?) : Prop\)\n", src, re.S)
if len(props) != len(ROWS):
    sys.exit("expected %d propositions, found %d" % (len(ROWS), len(props)))

decls = []
for mod in ["Geometry", "Exponential", "Polynomial"]:
    text = open(PLATEAU + "/" + mod + ".lean", encoding="utf-8").read()
    for m in re.finditer(r"^(?:noncomputable )?(def|theorem) (\S+)", text, re.M):
        decls.append((mod, m.group(1), m.group(2)))
names = [d[2] for d in decls]
if len(set(names)) != len(names):
    sys.exit("duplicate public names")
for _, n in ROWS:
    if n not in names:
        sys.exit("row name not found among the public declarations: " + n)

lines = [
    "import TurmiteLean.Highways.Plateau.Exponential",
    "import TurmiteLean.Highways.Plateau.Polynomial",
    "",
    "/-! Conformance of the M2 plateau-reduction modules with OPEN/targets_fixed.lean (scratch, Phase 2 step 4).",
    "Part 1 prints the type of each fixed-row theorem in the format of targets_fixed_out.txt; part 2 checks each",
    "fixed proposition, copied verbatim from targets_fixed.lean, against the theorem; part 3 lists every public",
    "declaration of the three modules with its type and the foundations it depends on. Nothing is evaluated. -/",
    "namespace TurmiteLean.Highways.Plateau",
    "open TurmiteLean.Parity GrowthClock AreaClock ZeroTours Footprint PrefixClock",
    "",
    "-- part 1: the 35 row types, printed",
]
for (row, name) in ROWS:
    lines.append("#check (type_of" + "% @" + name + " : Prop)")
lines.append("")
lines.append("-- part 2: each fixed proposition, verbatim, against its theorem")
for (row, name), prop in zip(ROWS, props):
    lines.append("-- " + row + " " + name)
    lines.append("example : (" + prop + " : Prop) := @" + name)
lines.append("")
lines.append("-- part 3: every public declaration (" + str(len(decls)) + ")")
for mod, kind, name in decls:
    lines.append("#check @" + name)
    lines.append("#print axioms " + name)
lines.append("")
lines.append("end TurmiteLean.Highways.Plateau")

with open(OUT, "x", encoding="utf-8") as f:
    f.write("\n".join(lines) + "\n")
print("wrote %s: %d rows, %d public declarations (%s)" % (
    OUT, len(ROWS), len(decls),
    ", ".join("%s %d" % (m, sum(1 for d in decls if d[0] == m)) for m in ["Geometry", "Exponential", "Polynomial"])))
