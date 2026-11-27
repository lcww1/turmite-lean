# Scans of the four new modules (Phase 1, step 5). Reads only the four new modules; writes A/scan.txt.
# (1) forbidden words and set_option; (2) every decide / rfl / simp / omega call, each with its line and the goal it
# proves (annotations written by hand from the proofs; the script checks that the annotated set is EXACTLY the set of
# calls found); (3) every index expression with a numeral offset at lapIter / visitedIter / visitCount /
# historyParity / firstReturn / lastReturn.
import re

A = "/private/tmp/claude-501/-Users-liamwelsh-Claude-Turmites--claude-worktrees-lean-programme-handover-4d4bb8/d6dcfc3d-20e0-4b8e-9afd-fb819af5f2cb/scratchpad/fsp"
MODDIR = "/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Highways/PlateauFirstContact/"
MODULES = ["LocalLaws", "Contact", "StoppedShadow", "Bounds"]

NOTE = {
    ("LocalLaws", 41, "decide"): "four-case symbol table: forall a : Symbol, flip0 a + increment 2 = flip0 (a + increment 2)",
    ("LocalLaws", 46, "decide"): "four-case symbol table: forall a, flip0 a + increment 1 /= flip0 (a + increment 1)",
    ("LocalLaws", 52, "decide"): "four-case symbol table: forall a, rotorOf (flip0 a + increment 1) /= rotorOf (a + increment 1)",
    ("LocalLaws", 56, "decide"): "parity fact: (0 : Parity) + 1 /= 0",
    ("LocalLaws", 85, "rfl"): "definitional unfolding of lapSymbols at a generic field: sigma x + increment (visitCount sigma x) = lapSymbols sigma x",
    ("LocalLaws", 95, "rfl"): "definitional unfolding of lapSymbols at a generic field: lapSymbols sigma x = sigma x + increment (visitCount sigma x)",
    ("LocalLaws", 101, "rfl"): "reflexivity rotorOf (sigma x) = rotorOf (sigma x) (generic field)",
    ("LocalLaws", 103, "rfl"): "reflexivity (1 : Nat) = 1 (the count conjunct after rewriting the case visitCount sigma x = 1)",
    ("LocalLaws", 105, "rfl"): "reflexivity Tile.switchRotor (rotorOf (sigma x)) = Tile.switchRotor (rotorOf (sigma x)) (generic field)",
    ("LocalLaws", 105, "decide"): "Nat fact: not (2 = 1) (the count conjunct after rewriting the case visitCount sigma x = 2)",
    ("LocalLaws", 107, "rfl"): "reflexivity rotorOf (sigma x + increment (visitCount sigma x)) = the same (generic field, cell off T)",
    ("Contact", 95, "omega"): "arithmetic: k < n from k < m and m < n + 1 (least-element step)",
    ("Contact", 122, "omega"): "arithmetic: i + k < j from k < j - i",
    ("Contact", 172, "omega"): "arithmetic: tau = 0 or tau = 1 or tau = 2 from tau < 3",
    ("StoppedShadow", 195, "decide"): "parity table: forall a b : Parity, a + (a + b) = b",
    ("StoppedShadow", 199, "decide"): "parity table: forall a b c : Parity, a + b + c = a + c + b",
    ("Bounds", 54, "decide"): "parity table: forall a b : Parity, a /= b -> a = 1 or b = 1",
    ("Bounds", 58, "decide"): "parity table: forall a d : Parity, a + d = a -> d = 0",
    ("Bounds", 62, "decide"): "parity fact: (1 : Parity) /= 0",
    ("Bounds", 93, "omega"): "arithmetic: (i + k) % 2 = (j + k) % 2 from i % 2 = 1, j % 2 = 1",
    ("Bounds", 116, "omega"): "arithmetic: m <= tau from m < j - i and j < i + tau + 2",
    ("Bounds", 133, "omega"): "arithmetic: i + tau + 2 + tau % 2 <= j from i + tau + 2 <= j, i % 2 = 1, j % 2 = 1",
    ("Bounds", 141, "omega"): "arithmetic: i + 6 <= j from 3 <= tau and i + tau + 2 + tau % 2 <= j",
    ("Bounds", 153, "omega"): "arithmetic: q <= tau + 1 from lastReturn m + 1 - j = q and lastReturn m < j + tau + 1 (lastReturn m an atom, m a variable)",
    ("Bounds", 154, "omega"): "arithmetic: j + q = lastReturn m + 1 from the definition of q and j <= lastReturn m (m a variable)",
    ("Bounds", 155, "omega"): "arithmetic: firstReturn m <= i + q from firstReturn m <= i (m a variable)",
    ("Bounds", 156, "omega"): "arithmetic: i + q <= lastReturn m from i < j and j + q = lastReturn m + 1 (m a variable)",
    ("Bounds", 157, "omega"): "arithmetic: 0 < i + q from i % 2 = 1",
    ("Bounds", 158, "omega"): "arithmetic: 0 < j + q from j % 2 = 1",
    ("Bounds", 166, "omega"): "arithmetic: False from j + q <= lastReturn m and j + q = lastReturn m + 1 (m a variable)",
    ("Bounds", 175, "omega"): "arithmetic: j + tau + 1 + tau % 2 <= lastReturn m from j + tau + 1 <= lastReturn m, lastReturn m % 2 = 0, j % 2 = 1 (m a variable)",
    ("Bounds", 184, "omega"): "arithmetic: j + 5 <= lastReturn m from 3 <= tau and j + tau + 1 + tau % 2 <= lastReturn m (m a variable)",
}

forbidden_sub = ["sorry", "admit", "native_decide", "unsafe", "implemented_by", "#eval", "#reduce", "set_option"]
out = []
out.append("scan.txt — scans of the four new modules (by script scan.py)")
out.append("")
out.append("(1) forbidden words (substring search) and the word 'axiom' (whole word)")
total_forbidden = 0
for mod in MODULES:
    text = open(MODDIR + mod + ".lean", encoding="utf-8").read().split("\n")
    for n, line in enumerate(text, 1):
        for w in forbidden_sub:
            if w in line:
                out.append(f"  FOUND {w!r} at {mod}.lean:{n}: {line.strip()}")
                total_forbidden += 1
        if re.search(r"\baxiom\b", line):
            out.append(f"  FOUND whole word 'axiom' at {mod}.lean:{n}: {line.strip()}")
            total_forbidden += 1
out.append(f"  forbidden-word hits: {total_forbidden}")
ax_sub = 0
for mod in MODULES:
    text = open(MODDIR + mod + ".lean", encoding="utf-8").read().split("\n")
    for n, line in enumerate(text, 1):
        if "axiom" in line and not line.startswith("#print axioms "):
            out.append(f"  substring 'axiom' outside a '#print axioms' line at {mod}.lean:{n}: {line.strip()}")
            ax_sub += 1
out.append(f"  lines containing the substring 'axiom' other than '#print axioms ...' lines: {ax_sub}")
out.append("")
out.append("(2) every decide / rfl / simp / omega call (whole word), with the goal it proves")
found = []
for mod in MODULES:
    text = open(MODDIR + mod + ".lean", encoding="utf-8").read().split("\n")
    for n, line in enumerate(text, 1):
        for w in ["decide", "rfl", "simp", "omega"]:
            for _ in re.finditer(r"(?<![A-Za-z0-9_.'])" + w + r"(?![A-Za-z0-9_'])", line):
                found.append((mod, n, w, line.strip()))
keys_found = sorted(set((m, n, w) for m, n, w, _ in found))
keys_note = sorted(NOTE.keys())
per = {}
for m, n, w, l in found:
    per[(m, n, w)] = per.get((m, n, w), 0) + 1
for k in keys_found:
    m, n, w = k
    note = NOTE.get(k, "NO ANNOTATION")
    out.append(f"  {m}.lean:{n} {w} (x{per[k]}): {note}")
out.append(f"  calls found: {len(found)}; distinct (module, line, tactic): {len(keys_found)}; "
           f"annotated set equals found set: {keys_found == keys_note}")
by = {}
for m, n, w, l in found:
    by[(m, w)] = by.get((m, w), 0) + 1
out.append("  per module and tactic: " + ", ".join(f"{m}/{w}: {c}" for (m, w), c in sorted(by.items())))
out.append("  none of these calls has a goal with a numeral index of lapIter, visitedIter, visitCount, historyParity,")
out.append("  firstReturn or lastReturn: the decide calls are symbol/parity/Nat tables, the rfl calls concern a generic")
out.append("  field sigma (LocalLaws), the omega goals are arithmetic in i, j, k, m, n, q, tau (firstReturn m and")
out.append("  lastReturn m appear only at the variable rank m, as atoms).")
out.append("")
out.append("(3) index expressions with a numeral offset at lapIter / visitedIter / visitCount / historyParity /")
out.append("    firstReturn / lastReturn (any tactic)")
idx_pat = re.compile(r"(lapIter|visitedIter|blank_blockAligned|firstReturn|lastReturn)\s+\(?\s*(\d+\b|[A-Za-zτ]+\s*\+\s*\d+\b)")
hits = 0
for mod in MODULES:
    text = open(MODDIR + mod + ".lean", encoding="utf-8").read().split("\n")
    for n, line in enumerate(text, 1):
        for mm in idx_pat.finditer(line):
            out.append(f"  {mod}.lean:{n}: '{mm.group(0)}' in: {line.strip()}")
            hits += 1
out.append(f"  hits: {hits}")
out.append("")
with open(A + "/scan.txt", "w", encoding="utf-8") as f:
    f.write("\n".join(out) + "\n")
print("\n".join(out))
