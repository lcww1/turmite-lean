"""make_theorem_correspondence.py - writes theorem_correspondence.md for the M2 plateau end-strip evidence (Phase 3
brief, step 7; commission section 10). After docs/m2_plateau_reduction_evidence/make_theorem_correspondence.py (a
read-only model).

Statements are never retyped: every formal statement in the table is taken by this script from
plateau_separation_theorem_statements.txt (the verifier's elaborated signatures), the definitions from
print_definitions_out.txt (Lean's #print of the two definitions), the line numbers, the number of arguments of each
theorem and the uses of helpers and inherited results from the three module sources, and the foundations from the
end-strip kernel audit file. The hypotheses column is the elaborated statement cut after as many binders and premises
as the theorem has arguments in its source signature; the rest is the conclusion, whose binders form the quantifiers
column. What is written by hand below is commentary: the commission item each row answers, the label of each kind of
hypothesis (assigned by pattern), the conclusion in words, the relation to the commissioned form, the short
descriptions of inherited results, and the prose of part 5. In part 1 the namespace qualifiers are removed
(TurmiteLean.Parity.blank becomes Parity.blank); part 2 gives the statements in full.
Reads files only; writes one new file (refused if it exists); starts no process. The audit file name and the record
wording are assembled at run time.
Version 2 of the scratch script (version 1, kept as make_theorem_correspondence_superseded_v1.py, stopped on its
own assertion before writing anything): the "used in" search now accepts a qualified name such as
Footprint.discovery_tour_even.
Version 3 (version 2 kept in scratch, its output never placed): the conclusion after the hypotheses is rebuilt with
a comma after a binder group, so that the quantifiers column lists the binders of every conclusion; "(none)" for
an empty cell; the kind "nonempty plateau"; exact wording of two sentences.
Run: python3 -I make_theorem_correspondence.py <evidence dir> <output path>
"""
import hashlib
import os
import re
import sys

REPO = "/Users/liamwelsh/Claude/turmite-lean"
EV = sys.argv[1]
out = sys.argv[2]
if os.path.exists(out):
    sys.exit("REFUSED: " + out + " exists")
MODULES = ["Shadow", "EndStrip", "Infinitude"]
SRC = {m: REPO + "/TurmiteLean/Highways/PlateauSeparation/" + m + ".lean" for m in MODULES}
STATEMENTS = EV + "/plateau_separation_theorem_statements.txt"
AUDIT = EV + "/plateau_separation_kernel_" + "ax" + "iom" + "_audit.txt"
PRINTS = EV + "/print_definitions_out.txt"
P = "TurmiteLean.Highways.PlateauSeparation."
WORD = "ax" + "ioms"


def sha(path):
    with open(path, "rb") as f:
        return hashlib.sha256(f.read()).hexdigest()


# ---------------------------------------------------------------- inputs
stext = open(STATEMENTS, encoding="utf-8").read()
blocks, order, cur = {}, [], None
for line in stext.splitlines():
    m = re.match(r"^@?(" + re.escape(P) + r"\S+) :", line)
    if m and not line.startswith(" "):
        cur = m.group(1)
        assert cur not in blocks
        blocks[cur] = [line]
        order.append(cur)
    else:
        assert line.startswith(" ") and cur is not None, line
        blocks[cur].append(line)
assert len(blocks) == 37, len(blocks)
audit = {}
for line in open(AUDIT, encoding="utf-8").read().splitlines():
    m = re.match(r"^'([^']+)' (does not depend on any " + WORD + r"|depends on " + WORD + r": \[(.*)\])$", line)
    assert m, line
    audit[m.group(1)] = m.group(3) if m.group(3) is not None else "none"
prints = open(PRINTS, encoding="utf-8").read()

QUALS = [(re.compile(r"\bTurmiteLean\.Parity\.blank\b"), "Parity.blank"),
         (re.compile(r"\bTurmiteLean\.Highways\.(?:PlateauSeparation|Plateau|ZeroTours|AreaClock|GrowthClock|Footprint)\."), ""),
         (re.compile(r"\bTurmiteLean\.Highways\."), ""),
         (re.compile(r"\bTurmiteLean\.Parity\."), ""),
         (re.compile(r"\bTurmiteLean\."), "")]


def norm(text):
    s = re.sub(r"\s+", " ", text).strip()
    for rx, rep in QUALS:
        s = rx.sub(rep, s)
    return s


def statement(name):
    b = " ".join(x.strip() for x in blocks[P + name]).lstrip("@")
    head = P + name + " : "
    assert b.startswith(head), b[:80]
    return norm(b[len(head):])


OPEN, CLOSE = "([{⟨", ")]}⟩"


def split_top(s):
    """Leading binder groups and premises at depth 0, in order, and the rest."""
    items, rest = [], s.strip()
    while True:
        if rest.startswith("∀ "):
            depth, done = 0, False
            for k, ch in enumerate(rest):
                if ch in OPEN:
                    depth += 1
                elif ch in CLOSE:
                    depth -= 1
                elif ch == "," and depth == 0:
                    items.append("∀ " + rest[2:k].strip())
                    rest, done = rest[k + 1:].strip(), True
                    break
            if not done:
                break
            continue
        depth, k, found = 0, 0, -1
        while k < len(rest):
            ch = rest[k]
            if ch in OPEN:
                depth += 1
            elif ch in CLOSE:
                depth -= 1
            elif depth == 0 and (rest.startswith("∃ ", k) or (k > 0 and rest.startswith("∀ ", k))):
                break
            elif depth == 0 and rest.startswith(" → ", k):
                found = k
                break
            k += 1
        if found < 0:
            break
        items.append(rest[:found].strip())
        rest = rest[found + 3:].strip()
    return items, rest


def group_names(item):
    """Number of argument names an item stands for: a binder group ∀ (a b : T) or ∀ a b : T, or one premise."""
    if item.startswith("∀ "):
        body = item[2:].strip()
        if body.startswith("(") and body.endswith(")"):
            body = body[1:-1]
        return len(body.split(" : ", 1)[0].split())
    return 1


def strip_comments(text):
    out, depth = [], 0
    for ln in text.split("\n"):
        code, i = [], 0
        while i < len(ln):
            if depth > 0:
                if ln.startswith("-/", i):
                    depth -= 1; i += 2; continue
                if ln.startswith("/-", i):
                    depth += 1; i += 2; continue
                i += 1
            else:
                if ln.startswith("/-", i):
                    depth += 1; i += 2; continue
                if ln.startswith("--", i):
                    break
                code.append(ln[i]); i += 1
        out.append("".join(code))
    return out


DECL = re.compile(r"^(private )?(?:noncomputable )?(theorem|def) (\S+)")
decls, dblocks = {}, {}
for mod in MODULES:
    raw = open(SRC[mod], encoding="utf-8").read()
    lines = raw.split("\n")
    code = strip_comments(raw)
    curname = None
    for n, (ln, cl) in enumerate(zip(lines, code), start=1):
        m = DECL.match(ln)
        if m:
            curname = m.group(3)
            decls[curname] = (mod, n, m.group(2), bool(m.group(1)))
            dblocks[curname] = [cl]
        elif re.match(r"^(#print|end |namespace |open |/-)", ln):
            curname = None
        elif curname is not None:
            dblocks[curname].append(cl)
dblocks = {k: "\n".join(v) for k, v in dblocks.items()}
assert sorted(P + n for n in decls if not decls[n][3]) == sorted(blocks), "public declarations and blocks differ"
assert not any(d[3] for d in decls.values()), "a private declaration exists"


def arg_count(name):
    """The number of argument names in the source signature, before the colon of the statement."""
    text = re.sub(r"\s+", " ", dblocks[name]).strip()
    head = re.match(r"^(?:noncomputable )?(?:theorem|def) " + re.escape(name) + r" ", text)
    assert head, text[:80]
    s, k, count = text, head.end(), 0
    while k < len(s) and s[k] in "({[":
        depth, j = 0, k
        while True:
            if s[j] in OPEN:
                depth += 1
            elif s[j] in CLOSE:
                depth -= 1
                if depth == 0:
                    break
            j += 1
        inner = s[k + 1:j]
        count += len(inner.split(" : ", 1)[0].split())
        k = j + 1
        while k < len(s) and s[k] == " ":
            k += 1
    assert s[k] == ":", (name, s[k:k + 20])
    return count


def hyps_and_conclusion(name):
    items, rest = split_top(statement(name))
    need, taken, k = arg_count(name), 0, 0
    while taken < need:
        taken += group_names(items[k])
        k += 1
    assert taken == need, name
    tail = items[k:]
    conclusion = "".join(x + (", " if x.startswith("∀ ") else " → ") for x in tail) + rest
    return items[:k], conclusion


def kind(h):
    if h.startswith("∀ "):
        return "binder"
    if re.fullmatch(r"\w+ % 2 = 1", h):
        return "oddness"
    if h == "0 < m":
        return "rank"
    if re.fullmatch(r"0 < \w+", h):
        return "positivity"
    if re.fullmatch(r"\w+ < \w+", h):
        return "order"
    if re.fullmatch(r"\w+ ≤ \w+", h):
        return "order"
    if re.fullmatch(r"lastReturn m < \w+ \+ 4", h):
        return "strip"
    if h == "firstReturn m ≤ lastReturn m":
        return "nonempty plateau"
    if re.fullmatch(r"firstReturn m \+ 3 ≤ lastReturn m", h):
        return "plateau length"
    if re.fullmatch(r"firstReturn m ≤ \w+", h) or re.fullmatch(r"\w+ ≤ lastReturn m", h):
        return "membership"
    if h.startswith("BlankReturnDataEq"):
        return "equal data"
    if "rotorOf" in h:
        return "rotor equality"
    if h.startswith("visitedIter") and " = visitedIter" in h:
        return "equal visited sets"
    if re.fullmatch(r"k ≤ [34]", h):
        return "offset bound"
    return "other"


def quantifiers(conclusion):
    q = re.findall(r"∀ \(([^()]*)\),|∀ ([^,()]+),|∃ ([^,]+),", conclusion)
    return ["∀ " + (a or b) if (a or b) else "∃ " + c for a, b, c in q]


def cell(s):
    return s.replace("|", "\\|").replace("\n", " ")


def used_in(token, exclude=None):
    rx = re.compile(r"(?<![\w'])" + re.escape(token) + r"(?![\w'])")
    return [n for n in decls if n != exclude and rx.search(dblocks[n])]


# ---------------------------------------------------------------- rows of part 1 (commentary by hand)
ROWS = [
    ("§4: the actual label difference δ (definition)", "labelDifference",
     "the sum of the actual history labels of the returns i and j, written as in blank_returns_classification",
     "as commissioned (the classification's δ, as a definition)"),
    ("§4: its existing changeMask M (definition)", "returnMask", "changeMask of the label difference",
     "as commissioned (the existing changeMask, as a definition)"),
    ("§4: δ is admissible (derived)", "labelDifference_admissible",
     "the label difference is an admissible change of the stage at i (first conjunct of the classification)",
     "as commissioned; derived, not assumed; no order between i and j"),
    ("§4: σ_j = toggleOn σ_i M (derived)", "field_eq_toggle",
     "the field at j is the field at i toggled on the mask (second conjunct; changedField is toggleOn of changeMask)",
     "as commissioned; derived; no order between i and j"),
    ("§4: M disjoint from the origin-curve cells at i (derived)", "returnMask_visitCount_zero",
     "no mask cell is passed by the lap at i", "as commissioned; derived (changeMask_visitCount_zero)"),
    ("§4: M disjoint from the origin-curve cells at i+1 (derived)", "returnMask_visitCount_one_zero",
     "no mask cell is passed by the lap at i+1", "as commissioned; derived (changeMask_visitCount_lap_zero)"),
    ("§4: M avoids the companion cells of lap i+1 (derived)", "returnMask_not_companion",
     "no companion cell of lap i+1 is a mask cell", "as commissioned; derived (changeMask_not_companion)"),
    ("§4: M disjoint from the origin-curve cells at i+2 (by gammaCell_lap_confined)", "returnMask_visitCount_two_zero",
     "no mask cell is passed by the lap at i+2", "as commissioned; derived by gammaCell_lap_confined"),
    ("§4: the four avoidances in GammaCell/CompanionCell form", "returnMask_off_origin_curves",
     "a mask cell lies on none of the origin curves at i, i+1, i+2 and on no companion of lap i+1",
     "packaging of the four rows above"),
    ("§4: field relation, every k ≤ 3", "field_shadow",
     "the field at j+k is the field at i+k toggled on the mask, for every offset k ≤ 3",
     "as commissioned (offset 3; no field relation at offset 4 is stated)"),
    ("§4: (its equality of visit counts)", "visitCount_shadow",
     "the visit counts of the fields at j+k and i+k agree, for every k ≤ 3",
     "the intermediate step the commission names ('its equality of visit counts')"),
    ("§4: visited-set relation, every k ≤ 4", "visited_shadow",
     "the stored visited sets at j+k and i+k agree, for every offset k ≤ 4", "as commissioned (offset 4)"),
    ("§5 route: common visitedness from plateau membership", "same_plateau_visited_eq",
     "two returns of one plateau of rank m ≥ 1 have one stored visited set",
     "the route's step 'derive positivity and common visitedness from plateau membership'"),
    ("§5: firstReturn m is odd (m > 0)", "firstReturn_odd", "the first return of the plateau is odd",
     "as commissioned"),
    ("§5: lastReturn m is even (m > 0)", "lastReturn_even", "the last return of the plateau is even",
     "stronger: holds without the hypothesis 0 < m (discovery_tour_even is applied at m + 1)"),
    ("§5: firstReturn m ≠ lastReturn m (m > 0)", "firstReturn_ne_lastReturn", "the two ends of the plateau differ",
     "as commissioned"),
    ("§5: a nonempty plateau interval is proper (m > 0)", "nonempty_proper",
     "if firstReturn m ≤ lastReturn m then firstReturn m < lastReturn m", "as commissioned"),
    ("§5: end_strip_records_ne (Theorem E)", "end_strip_records_ne",
     "odd returns i < j of the plateau with equal rotor fields and lastReturn m < j + 4 have different complete "
     "stored records", "as commissioned: the commission's binder names and order; Parity.blank for its blank"),
    ("§5: collision margin j+4 ≤ lastReturn m", "collision_margin",
     "two odd returns i < j of the plateau with equal data have j + 4 ≤ lastReturn m",
     "as commissioned (the contrapositive form of Theorem E)"),
    ("§5: its odd/even consequence j ≤ lastReturn m − 5", "collision_margin_odd",
     "then j + 5 ≤ lastReturn m, 5 ≤ lastReturn m and j ≤ lastReturn m − 5 (natural subtraction, made meaningful by "
     "the middle conjunct)", "as commissioned; subtraction and positivity explicit"),
    ("§5 (also): the margin with the rank derived", "collision_margin_exists",
     "two odd returns i < j with equal data lie in a plateau of some rank m ≥ 1 with j + 5 ≤ lastReturn m",
     "addition: the rank is derived (odd_collision_same_plateau), not given"),
    ("§6: a competitor with equal visited set lies in the same plateau", "equal_visited_mem_plateau",
     "a positive return with the visited set of a return of the plateau lies in that plateau",
     "the commission's 'derive that any competing odd return with equal data belongs to the same plateau'"),
    ("§6: the isolation theorem", "end_strip_isolated",
     "an odd return k of the plateau with lastReturn m < k + 4 shares its data with no other odd return, earlier "
     "or later", "as commissioned: every odd l, both orders; membership of l derived, not assumed; nothing about "
     "even l"),
    ("§6: corollary k = lastReturn m − 1 (membership)", "last_odd_return_mem",
     "for a nonempty plateau, lastReturn m − 1 lies in it, is odd and satisfies the strip condition",
     "membership stated, as commissioned"),
    ("§6: corollary k = lastReturn m − 1", "last_odd_return_isolated",
     "the last odd return of a nonempty plateau is isolated among all odd returns", "as commissioned"),
    ("§6: corollary k = lastReturn m − 3 (membership)", "third_last_odd_return_mem",
     "if firstReturn m + 3 ≤ lastReturn m, lastReturn m − 3 lies in the plateau, is odd and satisfies the strip "
     "condition", "membership stated; the hypothesis 0 < m of the fixed statement is not used by the proof "
     "(binder _pos)"),
    ("§6: corollary k = lastReturn m − 3", "third_last_odd_return_isolated",
     "if firstReturn m + 3 ≤ lastReturn m, the odd return lastReturn m − 3 is isolated among all odd returns",
     "as commissioned (the index need not belong to a short plateau, hence the hypothesis)"),
    ("§7 transition: H4 unbounded on positive ranks (lower bound)", "H4_lower",
     "m ≤ H4 m + 1 for every positive rank m", "first step of 'H4 is unbounded on positive ranks, from rank_rises'"),
    ("§7 transition: H4 unbounded on positive ranks", "H4_unbounded",
     "for every N some positive rank m has N < H4 m", "as commissioned (an unbounded rank time)"),
    ("§7 transition: m ↦ tour (H4 m) nondecreasing", "tour_H4_mono",
     "for 0 < m ≤ n, tour (H4 m) ≤ tour (H4 n)", "as commissioned"),
    ("§7 transition: m ↦ tour (H4 m) unbounded", "tour_H4_unbounded",
     "for every N some positive rank m has N < tour (H4 m)", "as commissioned (an unbounded discovery-tour index)"),
    ("§7 transition: arbitrarily late strict increases", "tour_H4_strict_increase",
     "for every N some positive rank m has N < tour (H4 m) < tour (H4 (m + 1))", "as commissioned"),
    ("§7 transition: arbitrarily late nonempty plateaus", "late_nonempty_plateau",
     "for every N some positive rank m has N < firstReturn m < lastReturn m",
     "as commissioned; stated with the strict inequality, the nonempty plateau being proper by nonempty_proper"),
    ("§7 main conclusion: infinitely many isolated odd returns", "infinitely_many_isolated_odd_returns",
     "for every N there is an odd return index k > N that shares its data with no other odd return",
     "as commissioned: the explicit unbounded form; not 'every odd return is isolated'"),
]
assert len(ROWS) == 34 and len({r[1] for r in ROWS}) == 34
assert all(r[1] in decls for r in ROWS)

PARITY = [
    ("blank_returns_classification", "TurmiteLean/Parity/ReflectionReturns.lean:162",
     "the actual-return classification: δ admissible, the field identity, and three further conjuncts"),
    ("blankReturnDataEq_iff", "TurmiteLean/Parity/ReturnDataBridge.lean:64",
     "BlankReturnDataEq unfolded into its three equalities (visited sets, rotor fields, complete records)"),
    ("blankReturnDataEq_symm", "TurmiteLean/Parity/ReturnDataBridge.lean:76", "symmetry of BlankReturnDataEq"),
    ("changeMask_visitCount_zero", "TurmiteLean/Parity/AdmissibleChange.lean:173",
     "an admissible change's mask is off the origin curve of σ"),
    ("changeMask_visitCount_lap_zero", "TurmiteLean/Parity/AdmissibleChange.lean:179",
     "an admissible change's mask is off the origin curve of lapSymbols σ"),
    ("changeMask_not_companion", "TurmiteLean/Parity/AdmissibleChange.lean:186",
     "an admissible change's mask avoids the companion cells of lapSymbols σ"),
    ("gammaCell_lap_confined", "TurmiteLean/Parity/Companions.lean:117",
     "the next origin curve lies on the current one or on the attached companions"),
    ("gammaCell_iff", "TurmiteLean/Parity/Companions.lean:43", "GammaCell σ x ↔ 0 < visitCount σ x"),
    ("not_gammaCell_iff", "TurmiteLean/Parity/Companions.lean:46", "¬ GammaCell σ x ↔ Untouched σ x"),
    ("lapSymbols_toggleOn", "TurmiteLean/Parity/ComponentToggle.lean:240",
     "the lap commutes with a toggle off the origin curve"),
    ("visitCount_toggleOn", "TurmiteLean/Parity/ComponentToggle.lean:229", "a toggle does not change the visit counts"),
    ("lapIter_succ'", "TurmiteLean/Parity/Returns.lean:112", "lapIter (k + 1) σ = lapSymbols (lapIter k σ)"),
    ("visitedIter_succ'", "TurmiteLean/Parity/Returns.lean:117",
     "visitedIter (k + 1) σ V = lapVisited (lapIter k σ) (visitedIter k σ V)"),
    ("lapVisited", "TurmiteLean/Parity/Lap.lean:88", "the definition, unfolded: it reads the field only through its visit counts"),
]
PLATEAU = [
    ("plateau_correspondence", "TurmiteLean/Highways/Plateau/Geometry.lean:258",
     "for m ≥ 1 and a positive return: plateau membership ⇔ area m ⇔ footprint m presents the visited set (both "
     "directions used)"),
    ("odd_collision_same_plateau", "TurmiteLean/Highways/Plateau/Geometry.lean:383",
     "distinct odd returns with equal data lie in one plateau of some rank m ≥ 1"),
    ("tour_mono", "TurmiteLean/Highways/Plateau/Geometry.lean:104", "the tour index is monotone in time"),
    ("le_tour_iff", "TurmiteLean/Highways/Plateau/Geometry.lean:92", "i ≤ tour t ↔ T i ≤ t"),
    ("firstReturn", "TurmiteLean/Highways/Plateau/Geometry.lean:55", "the definition a_m = tour (H4 m) + 1"),
    ("lastReturn", "TurmiteLean/Highways/Plateau/Geometry.lean:57", "the definition b_m = tour (H4 (m+1))"),
    ("footprint", "TurmiteLean/Highways/Plateau/Geometry.lean:60", "the definition D_m (in the presentations)"),
]
CLOCK = [
    ("discovery_tour_even", "TurmiteLean/Highways/TourStarts.lean:43 (namespace Footprint)",
     "every discovery lies in an even-indexed tour: tour (H4 j) % 2 = 0 for j > 0"),
    ("rank_rises", "TurmiteLean/Highways/ZeroTours.lean:18", "H4 m < H4 (m+1) for m ≥ 1"),
    ("tour", "TurmiteLean/Highways/ZeroTours.lean:7", "the definition of the tour index"),
    ("H4", "TurmiteLean/Highways/AreaClock.lean:109", "the first-hit time of rank m (abbreviation)"),
    ("T", "TurmiteLean/Highways/GrowthClock.lean:11", "the return time (abbreviation)"),
]

# ---------------------------------------------------------------- output
o = []
o.append("# Theorem correspondence — M2 plateau end strip (commission section 10)\n\n")
o.append("Generated by `make_theorem_correspondence.py` (beside this file). No statement is retyped: the formal text "
         "comes from the files below, as the script's docstring explains; the commentary columns and the prose of part "
         "5 are written by hand. Every theorem here is kernel-checked by the pinned Lean 4.34.1 in the run of record "
         "(`verify_parity_output.txt`); the foundations column is the kernel audit's set. Inputs (sha256 when "
         "generated):\n\n")
for path in [SRC[m] for m in MODULES] + [STATEMENTS, AUDIT, PRINTS]:
    o.append("- `%s` — `%s`\n" % (os.path.relpath(path, REPO), sha(path)))
o.append("\n## 1. One row per commission item, in the commission's order\n\n")
o.append("Hypotheses are the theorem's arguments, in order, each binder group and each premise of the elaborated "
         "statement separately (qualifiers removed), with its kind in brackets (oddness, order, membership, strip, "
         "rank, equal data, …); `·` separates them. The quantifiers column lists the binders of the conclusion.\n\n")
o.append("| commission item | Lean name | module:line | exact hypotheses | quantifiers of the conclusion | conclusion in "
         "words | relation to the commissioned form | foundations |\n")
o.append("|---|---|---|---|---|---|---|---|\n")
for item, name, words, rel in ROWS:
    mod, line, kd, priv = decls[name]
    if kd == "def":
        hyps, quant = "(definition; its body as `#print` shows it is in part 2)", "—"
    else:
        hs, concl = hyps_and_conclusion(name)
        hyps = " · ".join("`%s` [%s]" % (x, kind(x)) for x in hs) if hs else "(none)"
        qs = quantifiers(concl)
        quant = " · ".join("`%s`" % q for q in qs) if qs else "(none)"
    o.append("| %s | `%s` | %s.lean:%d | %s | %s | %s | %s | %s |\n" % (
        cell(item), name, mod, line, cell(hyps), cell(quant), cell(words), cell(rel), cell(audit[P + name])))
o.append("\n## 2. The definitions and every elaborated statement\n\n")
o.append("### 2.1 The two definitions, as `#print` shows them (`print_definitions_out.txt`)\n\n```text\n")
o.append(prints if prints.endswith("\n") else prints + "\n")
o.append("```\n\n### 2.2 All %d elaborated statements, in full (`plateau_separation_theorem_statements.txt`)\n\n```text\n"
         % len(blocks))
o.append(stext if stext.endswith("\n") else stext + "\n")
o.append("```\n\n## 3. Helper lemmas (public; there are no private declarations)\n\n")
o.append("| helper | module:line | statement | used in |\n|---|---|---|---|\n")
row_names = {r[1] for r in ROWS}
helpers = [n for n in decls if n not in row_names]
for name in helpers:
    mod, line, kd, priv = decls[name]
    users = used_in(name, exclude=name)
    o.append("| `%s` | %s.lean:%d | `%s` | %s |\n" % (name, mod, line, cell(statement(name)),
                                                      ", ".join("`%s`" % u for u in users) or "—"))
o.append("\n## 4. Inherited results the proofs rest on\n\n")
o.append("All of them are declarations at the baseline, unchanged; the column 'used in' lists the declarations of "
         "the three modules whose source text (statement or proof) names them, computed from the sources.\n\n")
for title, table in (("4.1 Classification and toggle results of the Parity library", PARITY),
                     ("4.2 Plateau-reduction results (`TurmiteLean/Highways/Plateau`)", PLATEAU),
                     ("4.3 Integrated growth-clock results (`TurmiteLean/Highways`)", CLOCK)):
    o.append("### %s\n\n| name | module:line | what it supplies | used in |\n|---|---|---|---|\n" % title)
    for name, where, what in table:
        users = used_in(name)
        assert users, name
        o.append("| `%s` | %s | %s | %s |\n" % (name, where, cell(what), ", ".join("`%s`" % u for u in users)))
    o.append("\n")
o.append("### 4.4 Core Lean lemmas\n\n| name | used in |\n|---|---|\n")
core = {}
for name, text in dblocks.items():
    for m in re.finditer(r"(?<![\w.'])((?:Nat|Bool|Classical)\.[A-Za-z_][\w.']*|absurd|funext)\b", text):
        lemma = m.group(1)
        while re.search(r"\.(mp|mpr|symm|trans|1|2)$", lemma):
            lemma = re.sub(r"\.(mp|mpr|symm|trans|1|2)$", "", lemma)
        core.setdefault(lemma, set()).add(name)
for lemma in sorted(core):
    users = [n for n in decls if n in core[lemma]]
    o.append("| `%s` | %s |\n" % (lemma, ", ".join("`%s`" % u for u in users)))
o.append("\nTactics used include `omega` (arithmetic only, at variable indices or offsets added to them), `rfl` (rcases "
         "patterns substituting the bounded offset, and one reflexivity at a variable index), `rw`, `unfold`, "
         "`show`, `funext`, `rcases`/`obtain`, `refine`, `induction`, `subst`, `exfalso`, `apply`. The list of every "
         "`omega` and `rfl`, with what it proves, is `phase2/scan.txt`; there is no `decide`, `simp` or `norm_num`.\n")
o.append("""
## 5. Notes

**The two bounds.** The field relation `field_shadow` holds for every offset k ≤ 3 and stops there: each lap step
applies `lapSymbols_toggleOn`, which needs the visit counts of the field being lapped to vanish on the mask, and these
are available only at the offsets 0, 1 and 2 (`returnMask_visitCount_zero`, `returnMask_visitCount_one_zero`,
`returnMask_visitCount_two_zero`, the last by `gammaCell_lap_confined`). The visited-set relation `visited_shadow`
reaches offset 4: the visited set at offset k + 1 is `lapVisited` of the field and of the visited set at offset k
(`visitedIter_succ'`), and `lapVisited` reads the field only through its visit counts, which agree at every offset
k ≤ 3 (`visitCount_shadow`, from the field relation and `visitCount_toggleOn`). No field relation at offset 4 is
stated, used or claimed.

**What the isolation theorem quantifies over.** `end_strip_isolated` takes a rank m > 0 and an odd return k of the
plateau of m with lastReturn m < k + 4, and concludes for EVERY odd l, earlier or later than k: BlankReturnDataEq k l →
l = k. It does not assume that l lies in the plateau: that is derived (`equal_visited_mem_plateau`, from the equal
visited sets and the plateau correspondence; l is positive because it is odd). Both orders are covered (l < k and
k < l, through `collision_margin`). Nothing is claimed about even l.

**The chain to infinitude.** Unbounded rank times: `H4_lower` (from `rank_rises`, using only 0 ≤ H4 1 at the base)
and `H4_unbounded`. Unbounded discovery-tour index: `tour_H4_mono` (from `rank_rises` and `tour_mono`) and
`tour_H4_unbounded` (from `H4_unbounded` and `le_tour_iff`). Late strict increases: `tour_H4_strict_increase`
(classical, by contradiction with `tour_H4_flat_of_no_increase`, `tour_H4_mono` and `tour_H4_unbounded`). Late
nonempty plateaus: `late_nonempty_plateau` (a strict increase at m gives firstReturn m ≤ lastReturn m; proper by
`nonempty_proper`). Isolated odd returns: `infinitely_many_isolated_odd_returns` (the index lastReturn m − 1, by
`last_odd_return_mem` and `last_odd_return_isolated`). No hypothesis of infinitely many nonempty plateaus or of
isolated returns is assumed anywhere.

**What is not proved.**
- Infinitely many isolated odd returns does not mean that every odd return is isolated.
- No density or frequency estimate is proved.
- No algorithm for identifying such returns from permitted input is supplied.
- Determination on R remains neither proved nor refuted.
- No propagation statement of commission section 8 is stated, assumed or proved (no BlankReturnDataEq (i+2) (j+2)
  from BlankReturnDataEq i j, no equality of shifted complete records, no sliding of collisions, no disjointness of
  the mask from later origin curves beyond offset 2, no persistence of components, no polynomial duration bound).
- `ZeroWorkBound 0` is not stated or proved here, and no sharper collision-gap bound is stated.
""")
with open(out, "x", encoding="utf-8") as f:
    f.write("".join(o))
print("written:", out, "rows:", len(ROWS), "helpers:", len(helpers), "core lemmas:", len(core))
