# Phase 2 step 5: scans of the three new modules (named one by one). Second version of scan_modules.py (never run):
# the count of annotated goals at a bare numeral index now parses the index list instead of a loose pattern.
# (1) none of the words the verifier rejects (\b(sorry|admit|axiom|native_decide|unsafe|implemented_by)\b, "#eval",
# "#reduce") and no set_option; (2) every decide / rfl / simp / omega / norm_num occurrence, each matched against an
# annotation written from reading the proof (what it proves; which indices of lapIter, visitedIter, visitCount, T,
# tour, H4, firstReturn, lastReturn or area its goal mentions); the script fails if an occurrence is unannotated or an
# annotation has no occurrence; (3) every textual application of those functions to a numeral; (4) the goals at a
# numeral index closed by a term. Reads three named files; writes one new file under A. Starts no process.
import re
D = "/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Highways/PlateauSeparation/"
A = "/private/tmp/claude-501/-Users-liamwelsh-Claude-Turmites/1e20a9d8-ce9f-4d83-9e75-3cf8264527d8/scratchpad/pes"
MODS = ["Shadow.lean", "EndStrip.lean", "Infinitude.lean"]

ANN = {
 ("Shadow.lean", 99): ["omega: i + 2 = i + 1 + 1 (arithmetic; no key function)"],
 ("Shadow.lean", 103): ["omega: False from 0 < visitCount (lapIter (i + 1) blank) x and its value 0 (index i + 1)"],
 ("Shadow.lean", 119): ["omega: ¬ 0 < visitCount (lapIter i blank) x, from S3 (index i)"],
 ("Shadow.lean", 121): ["omega: ¬ 0 < visitCount (lapIter (i + 1) blank) x, from S4 (index i + 1)"],
 ("Shadow.lean", 123): ["omega: ¬ 0 < visitCount (lapIter (i + 2) blank) x, from S6 (index i + 2)"],
 ("Shadow.lean", 132): ["omega: j + (k + 1) = j + k + 1 (arithmetic)"],
 ("Shadow.lean", 133): ["omega: i + (k + 1) = i + k + 1 (arithmetic)"],
 ("Shadow.lean", 151): ["omega: k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 from k ≤ 3 (arithmetic on the offset)",
                        "rfl pattern: substitutes the offset k := 0 (goal at j + 0, i + 0)",
                        "rfl pattern: k := 1 (goal at j + 1, i + 1)", "rfl pattern: k := 2 (goal at j + 2, i + 2)",
                        "rfl pattern: k := 3 (goal at j + 3, i + 3)"],
 ("Shadow.lean", 172): ["omega: j + (k + 1) = j + k + 1 (arithmetic)"],
 ("Shadow.lean", 173): ["omega: i + (k + 1) = i + k + 1 (arithmetic)"],
 ("Shadow.lean", 188): ["omega: 0 ≤ 3 (offset bound; no key function)"],
 ("Shadow.lean", 190): ["omega: 1 ≤ 3 (offset bound)"],
 ("Shadow.lean", 192): ["omega: 2 ≤ 3 (offset bound)"],
 ("Shadow.lean", 194): ["omega: 3 ≤ 3 (offset bound)"],
 ("Shadow.lean", 196): ["omega: k = 0 ∨ … ∨ k = 4 from k ≤ 4 (arithmetic on the offset)",
                        "rfl pattern: k := 0 (goal at j + 0, i + 0)", "rfl pattern: k := 1", "rfl pattern: k := 2",
                        "rfl pattern: k := 3", "rfl pattern: k := 4 (goal at j + 4, i + 4)"],
 ("EndStrip.lean", 51): ["omega: 0 < tour (H4 m) + 1 (index m)"],
 ("EndStrip.lean", 52): ["omega: 0 < i from 0 < firstReturn m ≤ i (index m)"],
 ("EndStrip.lean", 53): ["omega: 0 < j from 0 < firstReturn m ≤ j (index m)"],
 ("EndStrip.lean", 62): ["omega: (tour (H4 m) + 1) % 2 = 1 from tour (H4 m) % 2 = 0 (index m)"],
 ("EndStrip.lean", 76): ["omega: False from lastReturn m % 2 = 1 and lastReturn m % 2 = 0 (index m)"],
 ("EndStrip.lean", 96): ["omega: 0 < tour (H4 m) + 1 (index m)"],
 ("EndStrip.lean", 98): ["omega: i ≤ lastReturn m from i < j ≤ lastReturn m (index m)",
                         "omega: firstReturn m ≤ j from firstReturn m ≤ i < j (index m)"],
 ("EndStrip.lean", 101): ["rfl: lastReturn m + 1 - j = lastReturn m + 1 - j (reflexivity of a term; index m)"],
 ("EndStrip.lean", 102): ["omega: 1 ≤ q from q = lastReturn m + 1 - j and j ≤ lastReturn m (index m)"],
 ("EndStrip.lean", 103): ["omega: q ≤ 4 from q = lastReturn m + 1 - j and lastReturn m < j + 4 (index m)"],
 ("EndStrip.lean", 104): ["omega: j + q = lastReturn m + 1 (index m)"],
 ("EndStrip.lean", 106): ["omega: firstReturn m ≤ i + q (index m)"],
 ("EndStrip.lean", 107): ["omega: i + q ≤ lastReturn m from i < j and j + q = lastReturn m + 1 (index m)"],
 ("EndStrip.lean", 110): ["omega: 0 < i + q (index m)"],
 ("EndStrip.lean", 116): ["omega: 0 < j + q (index m)"],
 ("EndStrip.lean", 117): ["omega: False from j + q ≤ lastReturn m and j + q = lastReturn m + 1 (index m)"],
 ("EndStrip.lean", 135): ["omega: j + 5 ≤ lastReturn m (index m)", "omega: 5 ≤ lastReturn m (index m)",
                          "omega: j ≤ lastReturn m - 5 (index m)"],
 ("EndStrip.lean", 153): ["omega: 0 < tour (H4 m) + 1 (index m)"],
 ("EndStrip.lean", 154): ["omega: 0 < k from 0 < firstReturn m ≤ k (index m)"],
 ("EndStrip.lean", 168): ["omega: 0 < l from l % 2 = 1 (no key function)"],
 ("EndStrip.lean", 173): ["omega: False from k + 4 ≤ lastReturn m and lastReturn m < k + 4 (index m)"],
 ("EndStrip.lean", 178): ["omega: False from l + 4 ≤ lastReturn m, lastReturn m < k + 4, k < l (index m)"],
 ("EndStrip.lean", 179): ["omega: l = k from k ≤ l and l ≤ k (no key function)"],
 ("EndStrip.lean", 188): ["omega: firstReturn m ≤ lastReturn m - 1 (index m)",
                          "omega: lastReturn m - 1 ≤ lastReturn m (index m)",
                          "omega: (lastReturn m - 1) % 2 = 1 (index m)",
                          "omega: lastReturn m < lastReturn m - 1 + 4 (index m)"],
 ("EndStrip.lean", 204): ["omega: firstReturn m ≤ lastReturn m - 3 (index m)",
                          "omega: lastReturn m - 3 ≤ lastReturn m (index m)",
                          "omega: (lastReturn m - 3) % 2 = 1 (index m)",
                          "omega: lastReturn m < lastReturn m - 3 + 4 (index m)"],
 ("Infinitude.lean", 46): ["omega: n + 1 ≤ H4 (n + 1) + 1 from H4 n < H4 (n + 1), n ≤ H4 n + 1 (indices n, n + 1)"],
 ("Infinitude.lean", 50): ["omega: 0 < N + 2 (no key function)"],
 ("Infinitude.lean", 51): ["omega: 0 < N + 2 (no key function)",
                           "omega: N < H4 (N + 2) from N + 2 ≤ H4 (N + 2) + 1 (index N + 2)"],
 ("Infinitude.lean", 57): ["omega: ¬ 0 < m from m ≤ 0 (no key function)"],
 ("Infinitude.lean", 60): ["omega: m ≤ n from m < n + 1 (no key function)"],
 ("Infinitude.lean", 61): ["omega: 0 < n from 0 < m ≤ n (no key function)"],
 ("Infinitude.lean", 63): ["omega: m = n + 1 from n + 1 ≤ m ≤ n + 1 (no key function)"],
 ("Infinitude.lean", 72): ["omega: N < tour (H4 m) from N + 1 ≤ tour (H4 m) (index m)"],
 ("Infinitude.lean", 84): ["omega: m₀ + (d + 1) = m₀ + d + 1 (arithmetic)"],
 ("Infinitude.lean", 86): ["omega: tour (H4 (m₀ + d + 1)) ≤ tour (H4 m₀) from the hypotheses at m₀ + d (indices m₀, m₀ + d, m₀ + d + 1)"],
 ("Infinitude.lean", 99): ["omega: 0 < k from 0 < m₀ ≤ k (no key function)"],
 ("Infinitude.lean", 102): ["omega: m₀ + (m₁ - m₀) = m₁ from m₀ < m₁ (arithmetic)"],
 ("Infinitude.lean", 104): ["omega: False from tour (H4 m₁) ≤ tour (H4 m₀) < tour (H4 m₁) (indices m₀, m₁)"],
 ("Infinitude.lean", 106): ["omega: False from tour (H4 m₁) ≤ tour (H4 m₀) < tour (H4 m₁) (indices m₀, m₁)"],
 ("Infinitude.lean", 116): ["omega: tour (H4 m) + 1 ≤ tour (H4 (m + 1)) from tour (H4 m) < tour (H4 (m + 1)) (indices m, m + 1)"],
 ("Infinitude.lean", 119): ["omega: N < tour (H4 m) + 1 from N < tour (H4 m) (index m)"],
 ("Infinitude.lean", 129): ["omega: N < lastReturn m - 1 from N < firstReturn m ≤ lastReturn m - 1 (index m)"],
}
TERM_CLOSED = [
 ("Infinitude.lean", "| zero => exact absurd pos (Nat.lt_irrefl 0)",
  "H4_lower, case m = 0: goal 0 ≤ H4 0 + 1 (numeral index 0) closed by absurd from 0 < 0; nothing evaluated"),
 ("Infinitude.lean", "exact Nat.succ_le_succ (Nat.zero_le _)",
  "H4_lower, case m = 1: goal 0 + 1 ≤ H4 (0 + 1) + 1 closed by Nat.succ_le_succ (Nat.zero_le _), i.e. by 0 ≤ H4 1 only"),
 ("Infinitude.lean", "| zero => exact absurd pos (by omega)",
  "tour_H4_mono, case n = 0: goal tour (H4 m) ≤ tour (H4 0) (numeral index 0) closed by absurd from 0 < m, m ≤ 0 (the omega goal is ¬ 0 < m); nothing evaluated"),
]

res = []
fails = []
def ok(c, m):
    res.append(("PASS  " if c else "FAIL  ") + m)
    if not c:
        fails.append(m)

def bare_numeral(a):
    mm = re.search(r"\((?:indices|index) ([^)]*)\)", a)
    return bool(mm) and any(re.fullmatch(r"\d+", part.strip()) for part in mm.group(1).split(","))

texts = {m: open(D + m, encoding="utf-8").read() for m in MODS}
res.append("== (1) words rejected by the verifier's scan, and set_option")
for m in MODS:
    t = texts[m]
    w = re.findall(r"\b(sorry|admit|axiom|native_decide|unsafe|implemented_by)\b", t)
    ok(not w, "%s: no \\b(sorry|admit|axiom|native_decide|unsafe|implemented_by)\\b %s" % (m, w))
    ok("#eval" not in t and "#reduce" not in t, "%s: no #eval, no #reduce" % m)
    ok("set_option" not in t, "%s: no set_option" % m)
    ax = [ln for ln in t.split("\n") if "axioms" in ln]
    ok(all(ln.startswith("#print axioms ") for ln in ax), "%s: 'axioms' only in #print axioms lines (%d)" % (m, len(ax)))
res.append("")
res.append("== (2) every decide / rfl / simp / omega / norm_num occurrence, with what it proves")
found = {}
for m in MODS:
    for n, line in enumerate(texts[m].split("\n"), start=1):
        occ = re.findall(r"\b(decide|rfl|simp|omega|norm_num)\b", line)
        if occ:
            found[(m, n)] = occ
ok(set(found) == set(ANN), "every occurrence line is annotated and every annotation has an occurrence")
total = 0
for key in sorted(found, key=lambda k: (MODS.index(k[0]), k[1])):
    occ = found[key]
    ann = ANN.get(key, [])
    ok(len(occ) == len(ann) and all(a.split(":")[0].split(" ")[0] == o for a, o in zip(ann, occ)),
       "%s:%d: %d occurrence(s) %s match the annotation" % (key[0], key[1], len(occ), occ))
    for a in ann:
        res.append("      %s:%d  %s" % (key[0], key[1], a))
    total += len(occ)
counts = [sum(o.count(w) for o in found.values()) for w in ("decide", "rfl", "simp", "omega", "norm_num")]
res.append("INFO  occurrences: %d (decide %d, rfl %d, simp %d, omega %d, norm_num %d)" % (total, *counts))
numeral_goal = [a for v in ANN.values() for a in v if bare_numeral(a)]
res.append("INFO  annotated goals naming a key function at a bare numeral index: %d %s" % (len(numeral_goal), numeral_goal))
res.append("")
res.append("== (3) textual applications of a key function to a numeral (code and docstrings)")
pat = re.compile(r"\b(lapIter|visitedIter|visitCount|H4|tour|firstReturn|lastReturn|area|T)\s+\(?\s*\d")
for m in MODS:
    for n, line in enumerate(texts[m].split("\n"), start=1):
        for mm in pat.finditer(line):
            res.append("      %s:%d: %r in: %s" % (m, n, mm.group(0), line.strip()[:110]))
res.append("")
res.append("== (4) goals at a numeral index closed by a term (no decide, rfl, simp, omega or norm_num)")
for m, needle, what in TERM_CLOSED:
    lines = [n for n, line in enumerate(texts[m].split("\n"), start=1) if needle in line]
    ok(len(lines) == 1, "%s: %r occurs once (line %s)" % (m, needle, lines))
    res.append("      %s:%s  %s" % (m, lines, what))
res.append("")
res.append("RESULT: %d failure(s)" % len(fails))
with open(A + "/scan.txt", "x", encoding="utf-8") as g:
    g.write("\n".join(res) + "\n")
print("\n".join(res))
