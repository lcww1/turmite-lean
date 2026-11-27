"""make_theorem_correspondence.py - writes theorem_correspondence.md for the M2 plateau first-single-pass evidence
(Phase 2 brief, step 7; the commission: "map each target to its checked declaration, give its hypotheses and exact
offset range"). After docs/m2_plateau_end_strip_evidence/make_theorem_correspondence.py (a read-only model).

Statements are never retyped: every formal statement in the table is taken by this script from
plateau_first_contact_theorem_statements.txt (the verifier's elaborated signatures), the two definitions from
print_definitions_out.txt (Lean's #print of them), the line numbers, the number of arguments of each theorem and the
uses of helpers and inherited results from the four module sources, and the foundations from the first-contact kernel
audit file. The hypotheses column is the elaborated statement cut after as many binders and premises as the theorem
has arguments in its source signature (binder groups counted name by name); the rest is the conclusion. The
module:line of each inherited result is checked by this script against the named source file (each such file is
asserted to be in the list of the Lean files outside the closed modules). What is written by hand below is
commentary: the commission target each row answers, the label of each kind of hypothesis (assigned by pattern), the
offset range, the conclusion in words, the relation to the commissioned form, the short descriptions of inherited
results, and the prose of part 5. In part 1 the namespace qualifiers are removed (TurmiteLean.Parity.blank becomes
Parity.blank); part 2 gives the statements in full. Reads files only; writes one new file (refused if it exists);
starts no process. The audit file name and the record wording are assembled at run time.
Version 2 (version 1 kept in scratch; its one test run, on scratch copies of the inputs, was never placed):
the title names the commission's sections 2-5, the uniqueness row is labelled plainly, and the sentence on
`decide` counts its uses exactly.
Run: python3 -I make_theorem_correspondence.py <evidence dir> <output path>
"""
import hashlib
import os
import re
import sys

REPO = "/Users/liamwelsh/Claude/turmite-lean"
LISTFILE = ("/private/tmp/claude-501/-Users-liamwelsh-Claude-Turmites--claude-worktrees-lean-programme-handover-4d4bb8/"
            "d6dcfc3d-20e0-4b8e-9afd-fb819af5f2cb/scratchpad/fsp_inputs_open/lean_files_no_replay.txt")
EV = sys.argv[1]
out = sys.argv[2]
if os.path.exists(out):
    sys.exit("REFUSED: " + out + " exists")
MODULES = ["LocalLaws", "Contact", "StoppedShadow", "Bounds"]
SRC = {m: REPO + "/TurmiteLean/Highways/PlateauFirstContact/" + m + ".lean" for m in MODULES}
STATEMENTS = EV + "/plateau_first_contact_theorem_statements.txt"
AUDIT = EV + "/plateau_first_contact_kernel_" + "ax" + "iom" + "_audit.txt"
PRINTS = EV + "/print_definitions_out.txt"
P = "TurmiteLean.Highways.PlateauFirstContact."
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
assert len(blocks) == 45, len(blocks)
audit = {}
for line in open(AUDIT, encoding="utf-8").read().splitlines():
    m = re.match(r"^'([^']+)' (does not depend on any " + WORD + r"|depends on " + WORD + r": \[(.*)\])$", line)
    assert m, line
    audit[m.group(1)] = m.group(3) if m.group(3) is not None else "none"
prints = open(PRINTS, encoding="utf-8").read()
allowed_files = set(l.strip() for l in open(LISTFILE, encoding="utf-8") if l.strip())

QUALS = [(re.compile(r"\bTurmiteLean\.Parity\.blank\b"), "Parity.blank"),
         (re.compile(r"\bTurmiteLean\.Highways\.(?:PlateauFirstContact|PlateauSeparation|Plateau|ZeroTours|AreaClock|"
                     r"GrowthClock|Footprint)\."), ""),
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


OPEN, CLOSE = "([{⟨⦃", ")]}⟩⦄"


def top_index(s, sep):
    depth = 0
    for k, ch in enumerate(s):
        if ch in OPEN:
            depth += 1
        elif ch in CLOSE:
            depth -= 1
        elif depth == 0 and s.startswith(sep, k):
            return k
    return -1


def binder_groups(body):
    body = body.strip()
    if not body or body[0] not in OPEN:
        return [body]
    groups, k = [], 0
    while k < len(body):
        if body[k] == " ":
            k += 1
            continue
        assert body[k] in OPEN, body
        depth, j = 0, k
        while True:
            if body[j] in OPEN:
                depth += 1
            elif body[j] in CLOSE:
                depth -= 1
                if depth == 0:
                    break
            j += 1
        groups.append(body[k:j + 1])
        k = j + 1
    return groups


def names_of(group):
    g = group[1:-1] if group[0] in OPEN else group
    return g.split(" : ", 1)[0].split()


def strip_comments(text):
    out_lines, depth = [], 0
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
        out_lines.append("".join(code))
    return out_lines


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
        count += len(s[k + 1:j].split(" : ", 1)[0].split())
        k = j + 1
        while k < len(s) and s[k] == " ":
            k += 1
    assert s[k] == ":", (name, s[k:k + 20])
    return count


def hyps_and_conclusion(name):
    s = statement(name)
    need, taken, hyps, rest = arg_count(name), 0, [], s
    while taken < need:
        if rest.startswith("∀ "):
            c = top_index(rest, ",")
            assert c > 0, (name, rest[:60])
            groups = binder_groups(rest[2:c])
            left = []
            for g in groups:
                if not left and taken + len(names_of(g)) <= need:
                    hyps.append("∀ " + g)
                    taken += len(names_of(g))
                else:
                    left.append(g)
            assert not left or taken == need, (name, "a binder group is split")
            rest = ("∀ " + " ".join(left) + "," + rest[c + 1:]) if left else rest[c + 1:].strip()
        else:
            a = top_index(rest, " → ")
            assert a > 0, (name, rest[:60])
            hyps.append(rest[:a].strip())
            taken += 1
            rest = rest[a + 3:].strip()
    assert taken == need, name
    return hyps, rest.strip()


def kind(h):
    if h.startswith("∀ "):
        return "binder"
    if re.fullmatch(r"\w+ % 2 = 1", h):
        return "oddness"
    if re.fullmatch(r"\w+ < \w+", h) and not h.startswith("0 <"):
        return "order"
    if h == "0 < m":
        return "rank"
    if re.fullmatch(r"firstReturn m ≤ \w+", h) or re.fullmatch(r"\w+ ≤ lastReturn m", h):
        return "membership"
    if h.startswith("BlankReturnDataEq"):
        return "data equality"
    if h.startswith("FirstSinglePass"):
        return "least witness"
    if h.startswith("H1 "):
        return "H1 of a field"
    return "other"


def cell(s):
    return s.replace("|", "\\|").replace("\n", " ")


def used_in(token, exclude=None):
    rx = re.compile(r"(?<![\w'])" + re.escape(token) + r"(?![\w'])")
    return [n for n in decls if n != exclude and rx.search(dblocks[n])]


# ---------------------------------------------------------------- rows of part 1 (commentary by hand)
# (commission target, [Lean names], offset range of the conclusion, conclusion in words, relation to the commissioned form)
ROWS = [
    ("§2 the first law: lapSymbols (toggleOn σ T) = toggleOn (lapSymbols σ) T ↔ ∀ x, T x → visitCount σ x ≠ 1",
     ["lapSymbols_toggleOn_iff"], "none",
     "for every symbol field σ and cell predicate T, lapping the toggled field gives the toggle of the lapped field "
     "exactly when no cell of T is passed exactly once", "as commissioned (every σ and T; no stage certificate)"),
    ("§2 the second law, pointwise at every cell x", ["rotorOf_lapSymbols_toggleOn_ne_iff"], "none",
     "after one lap the rotors of the toggled and of the untoggled field differ at x exactly when T x holds and x is "
     "passed exactly once", "as commissioned (pointwise at every cell; no stage certificate)"),
    ("§2 the H1 lemma: H1 σ and H1 (toggleOn σ T) give ∀ x, T x → visitCount σ x ≠ 2", ["no_double_pass_of_H1"],
     "none", "if a field and its toggle on T both satisfy H1, no cell of T is passed twice", "as commissioned"),
    ("§1/§3 the notation S_k(x) ↔ M x ∧ visitCount σ_(i+k) x = 1", ["SinglePass"], "at the offset k of the definition",
     "x is a cell of the return mask passed exactly once by the lap of the stage field at i + k",
     "the session's addition: a new name for the commission's S_k(x) (the commission: 'Use the existing "
     "definitions'; first_single_pass_shadow and first_single_pass_contact are stated in unfolded form)"),
    ("§3 ∃ x, M x", ["returnMask_nonempty"], "none", "the return mask of i and j has a cell", "as commissioned"),
    ("§3 a single pass in the laps [i, j)", ["mask_cell_single_pass"],
     "none (an existential offset k with i + k < j)",
     "EVERY mask cell is passed exactly once by some lap at i + k with i + k < j",
     "stronger: a single pass for every mask cell, where the commission asks for a single pass in the laps [i, j)"),
    ("§3 the interval witness", ["single_pass_in_interval"], "none (an existential offset k with i + k < j)",
     "some offset k with i + k < j has a mask cell passed exactly once by the lap at i + k", "as commissioned"),
    ("§3 the least k with ∃ x, S_k(x)", ["FirstSinglePass"], "at τ, and every k < τ",
     "τ is the least offset with a singly passed mask cell (read from the lower segment alone)",
     "the session's addition: a new name for the commission's least witness"),
    ("§3 τ chosen as the least k with ∃ x, S_k(x), with i + τ < j", ["firstSinglePass_exists"],
     "none (an existential τ)", "a least single-pass offset τ exists, and i + τ < j",
     "as commissioned (chosen from the lower segment alone, before any claim about later pairs of fields)"),
    ("(uniqueness of the least offset)", ["firstSinglePass_unique"], "none",
     "two least single-pass offsets of the same pair are equal",
     "the session's addition (so that every clause speaks of the same τ); no collision hypothesis"),
    ("§3/§4 i + τ < j", ["firstSinglePass_lt"], "none", "the least single-pass offset satisfies i + τ < j",
     "as commissioned"),
    ("§3/§4 3 ≤ τ", ["firstSinglePass_three_le"], "none", "the least single-pass offset satisfies 3 ≤ τ",
     "stronger: holds without the hypothesis i < j"),
    ("§4 first_single_pass_shadow with the hypotheses and conclusions of §8 of the report",
     ["first_single_pass_shadow"],
     "k < τ (no count on M); at τ (a single pass); k ≤ τ (fields); k ≤ τ + 1 (visited sets); at τ + 1 (rotors)",
     "there is an offset τ (the least single-pass offset) with 3 ≤ τ and i + τ < j, no mask cell touched below τ, a "
     "singly passed mask cell at τ, the field relation for k ≤ τ, equal visited sets for k ≤ τ + 1, and rotors at "
     "τ + 1 differing exactly at the mask cells singly passed at τ",
     "as commissioned: the hypotheses and conclusions of §8 of the report, proved from the clause theorems for the "
     "τ of firstSinglePass_exists"),
    ("§4 clause: 3 ≤ τ and i + τ < j", ["firstSinglePass_three_le", "firstSinglePass_lt"], "none",
     "the least single-pass offset satisfies 3 ≤ τ and i + τ < j",
     "3 ≤ τ: stronger (holds without i < j); i + τ < j: as commissioned"),
    ("§4 clause: for every k < τ and every x with M x, visitCount σ_(i+k) x = 0", ["zero_below"], "k < τ",
     "no mask cell is passed by the laps at i + k for k < τ", "stronger: holds without the hypothesis i < j"),
    ("§4 clause: there exists x with S_τ(x)", ["FirstSinglePass"], "at τ",
     "some mask cell is passed exactly once by the lap at i + τ",
     "attached to the least witness by its definition (its first conjunct); stated directly in "
     "first_single_pass_shadow and first_single_pass_contact"),
    ("§4 clause: for every k ≤ τ, σ_(j+k) = toggleOn σ_(i+k) M", ["field_shadow_upto"], "k ≤ τ",
     "the stage field at j + k is the stage field at i + k toggled on the mask",
     "stronger: holds without the hypothesis i < j"),
    ("§4 clause: for every k ≤ τ, visitCount σ_(j+k) = visitCount σ_(i+k)", ["visitCount_shadow_upto"], "k ≤ τ",
     "the stage fields at j + k and i + k have the same visit counts", "stronger: holds without the hypothesis i < j"),
    ("§4 clause: for every k ≤ τ+1, V_(j+k) = V_(i+k)", ["visited_shadow_upto"], "k ≤ τ + 1",
     "the stored visited sets at j + k and i + k agree", "stronger: holds without the hypothesis i < j"),
    ("§4 clause: for every k ≤ τ+1 and every half-edge p, h_(j+k) p = h_(i+k) p + δ p", ["label_shadow_upto"],
     "k ≤ τ + 1", "the actual label at j + k is the actual label at i + k plus δ, at every half-edge",
     "stronger: holds without the hypothesis i < j"),
    ("§4 clause: for every cell x, rotorOf (σ_(j+τ+1) x) ≠ rotorOf (σ_(i+τ+1) x) ↔ S_τ(x)", ["rotor_break"],
     "at τ + 1", "the rotors at j + (τ + 1) and i + (τ + 1) differ exactly at the mask cells singly passed at i + τ",
     "stronger: holds without the hypothesis i < j"),
    ("§4 at τ the positive-count mask cells are exactly S_τ (no mask cell has count 2)", ["mask_not_double_at"],
     "at τ", "no mask cell is passed twice by the lap at i + τ",
     "the session's addition: a remark of §4 stated as a theorem; holds without i < j"),
    ("§4 so τ is also the first geometric contact", ["mask_positive_iff_singlePass"], "at τ",
     "a mask cell has positive visit count at i + τ exactly when it is singly passed there",
     "the session's addition: a remark of §4 stated as a theorem; holds without i < j"),
    ("§4 the nonempty discrepancy at τ+1 rules out even a different low-bit toggle mask", ["no_toggle_after"],
     "at τ + 1", "the stage field at j + (τ + 1) is the toggle of the stage field at i + (τ + 1) on no cell predicate",
     "the session's addition: a remark of §4 stated as a theorem; holds without i < j"),
    ("§4 equivalently, labelDifference (i+k) (j+k) = labelDifference i j throughout k ≤ τ+1",
     ["labelDifference_shift"], "k ≤ τ + 1", "the label difference of the shifted pair equals δ",
     "the session's addition: the equivalent form of §4 stated as a theorem; holds without i < j"),
    ("§5 a common positive rank m and both plateau memberships, with both bounds for the same τ",
     ["contact_bounds_exists"], "none (an existential rank m)",
     "some rank m ≥ 1 has both returns in its plateau, and there i + τ + 2 + τ % 2 ≤ j and "
     "j + τ + 1 + τ % 2 ≤ lastReturn m", "as commissioned (the rank derived from odd_collision_same_plateau)"),
    ("§5 the first inequality i + τ + 2 ≤ j", ["gap_bound"], "none", "the least single-pass offset satisfies "
     "i + τ + 2 ≤ j", "as commissioned"),
    ("§5 the second inequality j + τ + 1 ≤ b_m", ["margin_bound"], "none",
     "for a rank m ≥ 1 with firstReturn m ≤ i and j ≤ lastReturn m, j + τ + 1 ≤ lastReturn m",
     "the session's form: for an arbitrary positive rank m with both memberships as hypotheses (the form of "
     "collision_margin); contact_bounds_exists derives such a rank"),
    ("§5 the route of the first inequality: δ = 0 on the common origin curve, k ≤ τ",
     ["labelDifference_zero_on_gamma"], "k ≤ τ",
     "the label difference vanishes at every half-edge of the origin curve of the stage field at i + k",
     "the route's step stated as a theorem; holds without the hypothesis i < j"),
    ("§5 the parity form i + τ + 2 + e ≤ j, e = τ % 2", ["gap_bound_parity"], "none",
     "i + τ + 2 + τ % 2 ≤ j", "as commissioned"),
    ("§5 the parity form j + τ + 1 + e ≤ b_m", ["margin_bound_parity"], "none",
     "for a rank m ≥ 1 with firstReturn m ≤ i and j ≤ lastReturn m, j + τ + 1 + τ % 2 ≤ lastReturn m",
     "the session's form (an arbitrary positive rank, as for margin_bound)"),
    ("§5 recover i + 6 ≤ j", ["gap_six"], "none", "odd returns i < j with equal data satisfy i + 6 ≤ j",
     "as commissioned"),
    ("§5 recover j + 5 ≤ b_m", ["margin_five"], "none",
     "for a rank m ≥ 1 with firstReturn m ≤ i and j ≤ lastReturn m, j + 5 ≤ lastReturn m",
     "the session's form (an arbitrary positive rank, as for margin_bound)"),
    ("§4 'usable together': every clause and both bounds for one τ", ["first_single_pass_contact"],
     "k < τ; at τ; k ≤ τ; k ≤ τ + 1; at τ + 1",
     "one offset τ, the least single-pass offset, carries every clause of the stopped shadow, the gap bound and, for "
     "a rank with both returns in its plateau, the margin bound",
     "the session's addition (every clause and both bounds for ONE τ)"),
]
row_names = [n for r in ROWS for n in r[1]]
assert all(n in decls for n in row_names), [n for n in row_names if n not in decls]
targets = ["lapSymbols_toggleOn_iff", "rotorOf_lapSymbols_toggleOn_ne_iff", "no_double_pass_of_H1",
           "returnMask_nonempty", "mask_cell_single_pass", "single_pass_in_interval", "firstSinglePass_exists",
           "firstSinglePass_unique", "firstSinglePass_lt", "firstSinglePass_three_le", "zero_below",
           "field_shadow_upto", "visitCount_shadow_upto", "visited_shadow_upto", "mask_not_double_at",
           "mask_positive_iff_singlePass", "rotor_break", "no_toggle_after", "label_shadow_upto",
           "labelDifference_shift", "first_single_pass_shadow", "labelDifference_zero_on_gamma", "gap_bound",
           "gap_bound_parity", "gap_six", "margin_bound", "margin_bound_parity", "margin_five",
           "contact_bounds_exists", "first_single_pass_contact", "SinglePass", "FirstSinglePass"]
assert set(targets) == set(row_names), (set(targets) ^ set(row_names))

PARITY = [
    ("visitCount_toggleOn", "TurmiteLean/Parity/ComponentToggle.lean", 229, "a toggle keeps every visit count"),
    ("onGamma_toggleOn", "TurmiteLean/Parity/ComponentToggle.lean", 217, "a toggle keeps the origin curve"),
    ("toggleOn_of", "TurmiteLean/Parity/ComponentToggle.lean", 84, "the toggle on a cell of T is flip0"),
    ("toggleOn_of_not", "TurmiteLean/Parity/ComponentToggle.lean", 87, "the toggle off T changes nothing"),
    ("rotorOf_toggleOn", "TurmiteLean/Parity/ComponentToggle.lean", 91, "a toggle keeps every rotor"),
    ("parity_toggleOn", "TurmiteLean/Parity/ComponentToggle.lean", 98, "a toggle complements the parity exactly on T"),
    ("rotorOf_flip0", "TurmiteLean/Parity/ComponentToggle.lean", 65, "flip0 keeps the rotor"),
    ("parity_flip0", "TurmiteLean/Parity/ComponentToggle.lean", 69, "flip0 complements the parity"),
    ("visitCount_cases", "TurmiteLean/Parity/Lap.lean", 79, "a visit count is 0, 1 or 2"),
    ("gammaParity_of", "TurmiteLean/Parity/Lap.lean", 105, "the origin-curve indicator is 1 on the curve"),
    ("gammaParity_of_not", "TurmiteLean/Parity/Lap.lean", 107, "the origin-curve indicator is 0 off the curve"),
    ("add_increment_zero", "TurmiteLean/Parity/Symbols.lean", 48, "a + increment 0 = a"),
    ("parity_add", "TurmiteLean/Parity/Symbols.lean", 45, "the parity of a sum of symbols"),
    ("parity_increment_two", "TurmiteLean/Parity/Symbols.lean", 52, "increment 2 is even"),
    ("rotorOf_add_two", "TurmiteLean/Parity/Symbols.lean", 54, "a double pass switches the rotor"),
    ("parity_add_zero", "TurmiteLean/Parity/Propagation.lean", 28, "a + 0 = a in Parity"),
    ("parity_double", "TurmiteLean/Parity/Propagation.lean", 30, "a + a = 0 in Parity"),
    ("gamma_label", "TurmiteLean/Parity/Propagation.lean", 37,
     "Certificate.gamma_label: every half-edge of the origin curve carries the origin label"),
    ("parity_add_one_ne", "TurmiteLean/Parity/CertificateUniqueness.lean", 51, "a + 1 ≠ a in Parity"),
    ("lapIter_succ'", "TurmiteLean/Parity/Returns.lean", 112, "lapIter (k + 1) σ = lapSymbols (lapIter k σ)"),
    ("stageCertificate", "TurmiteLean/Parity/Returns.lean", 174, "the stage certificates (their labels and origin labels)"),
    ("stageH1", "TurmiteLean/Parity/Returns.lean", 179, "H1 at every stage field"),
    ("blank_blockAligned", "TurmiteLean/Parity/Returns.lean", 46, "the blank start is block-aligned"),
    ("originIter_eq", "TurmiteLean/Parity/Transport.lean", 87, "originIter k o = o + natParity k"),
    ("natParity", "TurmiteLean/Parity/Transport.lean", 78, "the parity of a natural number (definition)"),
    ("stageCertificate_eq_history", "TurmiteLean/Parity/History.lean", 109,
     "the stage certificate's labels are the actual crossing labels"),
    ("stageCertificate_succ_τ", "TurmiteLean/Parity/ContactParity.lean", 126,
     "the stage certificate at j + 1 is the lap-label update (lapLabels) of the one at j"),
    ("historyParity", "TurmiteLean/Parity/DecisionDomains.lean", 269, "the actual label (definition)"),
    ("blank_stage_field_injective", "TurmiteLean/Parity/ReturnSeparation.lean", 61,
     "no two returns of the blank start share a stage field"),
    ("blankReturnDataEq_iff", "TurmiteLean/Parity/ReturnDataBridge.lean", 64,
     "BlankReturnDataEq unfolded into its three equalities"),
    ("BlankReturnDataEq", "TurmiteLean/Parity/ReturnDataBridge.lean", 57,
     "the semantic equality of the blank-return data (definition)"),
    ("H1", "TurmiteLean/Parity/Realisation.lean", 36, "H1 of a field (definition)"),
]
ENDSTRIP = [
    ("labelDifference", "TurmiteLean/Highways/PlateauSeparation/Shadow.lean", 51, "δ, the actual label difference (definition)"),
    ("returnMask", "TurmiteLean/Highways/PlateauSeparation/Shadow.lean", 55, "M = changeMask δ (definition)"),
    ("field_eq_toggle", "TurmiteLean/Highways/PlateauSeparation/Shadow.lean", 66, "σ_j = toggleOn σ_i M"),
    ("returnMask_visitCount_zero", "TurmiteLean/Highways/PlateauSeparation/Shadow.lean", 73, "count 0 on M at offset 0"),
    ("returnMask_visitCount_one_zero", "TurmiteLean/Highways/PlateauSeparation/Shadow.lean", 78,
     "count 0 on M at offset 1"),
    ("returnMask_visitCount_two_zero", "TurmiteLean/Highways/PlateauSeparation/Shadow.lean", 93,
     "count 0 on M at offset 2"),
    ("field_shadow_step", "TurmiteLean/Highways/PlateauSeparation/Shadow.lean", 128, "one lap of the field relation"),
    ("visited_shadow_step", "TurmiteLean/Highways/PlateauSeparation/Shadow.lean", 168,
     "one lap of the visited-set relation"),
    ("lastReturn_even", "TurmiteLean/Highways/PlateauSeparation/EndStrip.lean", 67, "lastReturn m is even"),
]
REDUCTION = [
    ("plateau_correspondence", "TurmiteLean/Highways/Plateau/Geometry.lean", 258,
     "plateau membership ⇔ the footprint presents the visited set (both directions used)"),
    ("odd_collision_same_plateau", "TurmiteLean/Highways/Plateau/Geometry.lean", 383,
     "distinct odd returns with equal data lie in one plateau of some rank m ≥ 1"),
    ("firstReturn", "TurmiteLean/Highways/Plateau/Geometry.lean", 55, "a_m (definition)"),
    ("lastReturn", "TurmiteLean/Highways/Plateau/Geometry.lean", 57, "b_m (definition)"),
    ("footprint", "TurmiteLean/Highways/Plateau/Geometry.lean", 60, "D_m (definition)"),
]
for name, path, line, what in PARITY + ENDSTRIP + REDUCTION:
    assert path in allowed_files, path
    text = open(REPO + "/" + path, encoding="utf-8").read().split("\n")
    assert re.search(r"(?<![\w'])" + re.escape(name) + r"(?![\w'])", text[line - 1]), (name, path, line)

# ---------------------------------------------------------------- output
o = []
o.append("# Theorem correspondence — M2 plateau first single pass (the targets of commission sections 2–5)\n\n")
o.append("Generated by `make_theorem_correspondence.py` (beside this file). The target statements were fixed by the "
         "orchestrating session before Phase 1 (its file `targets_fixed.lean`); the subagent proved them in the four "
         "modules and wrote the helpers. No statement is retyped here: the formal text comes from the files below, as "
         "the script's docstring explains; the commentary columns and the prose of part 5 are written by hand. Every "
         "theorem here is kernel-checked by the pinned Lean 4.34.1 in the run of record (`verify_parity_output.txt`); "
         "the foundations column is the kernel audit's set. Inputs (sha256 when generated):\n\n")
for path in [SRC[m] for m in MODULES] + [STATEMENTS, AUDIT, PRINTS]:
    o.append("- `%s` — `%s`\n" % (os.path.relpath(path, REPO), sha(path)))
o.append("\n## 1. One row per commission target, in the commission's order\n\n")
o.append("Hypotheses are the theorem's arguments, in order, each binder group and each premise of the elaborated "
         "statement separately (qualifiers removed), with its kind in brackets (oddness, order, data equality, least "
         "witness, rank, membership, H1 of a field, binder); `·` separates them. A row naming two declarations gives "
         "their cells one after the other. 'Offset range' is the range of the offset k (or the single offset) at which "
         "the conclusion speaks.\n\n")
o.append("| commission target | Lean name | module:line | exact hypotheses | offset range of the conclusion | conclusion "
         "in words | relation to the commissioned form | foundations |\n")
o.append("|---|---|---|---|---|---|---|---|\n")
for item, names, offsets, words, rel in ROWS:
    lean, where, hyps_cells, founds = [], [], [], []
    for name in names:
        mod, line, kd, priv = decls[name]
        lean.append("`%s`" % name)
        where.append("%s.lean:%d" % (mod, line))
        if kd == "def":
            hyps_cells.append("(definition; its body as `#print` shows it is in part 2)")
        else:
            hs, concl = hyps_and_conclusion(name)
            hyps_cells.append(" · ".join("`%s` [%s]" % (x, kind(x)) for x in hs) if hs else "(none)")
        founds.append(audit[P + name])
    sep = " ‖ "
    o.append("| %s | %s | %s | %s | %s | %s | %s | %s |\n" % (
        cell(item), sep.join(lean), sep.join(where), cell(sep.join(hyps_cells)), cell(offsets), cell(words),
        cell(rel), cell(sep.join(founds))))
o.append("\n## 2. The two definitions and every elaborated statement\n\n")
o.append("### 2.1 The two definitions, as `#print` shows them (`print_definitions_out.txt`)\n\n```text\n")
o.append(prints if prints.endswith("\n") else prints + "\n")
o.append("```\n\n### 2.2 All %d elaborated statements, in full (`plateau_first_contact_theorem_statements.txt`)\n\n"
         "```text\n" % len(blocks))
o.append(stext if stext.endswith("\n") else stext + "\n")
o.append("```\n\n## 3. Helper lemmas (all public; there are no private declarations)\n\n")
o.append("| helper | module:line | statement | used in |\n|---|---|---|---|\n")
helpers = [n for n in decls if n not in set(row_names)]
for name in helpers:
    mod, line, kd, priv = decls[name]
    users = used_in(name, exclude=name)
    o.append("| `%s` | %s.lean:%d | `%s` | %s |\n" % (name, mod, line, cell(statement(name)),
                                                      ", ".join("`%s`" % u for u in users) or "—"))
o.append("\n## 4. Inherited results the proofs rest on\n\n")
o.append("All of them are declarations at the baseline, unchanged; 'module:line' was checked by the script against the "
         "source file; 'used in' lists the declarations of the four modules whose source code (statement or proof, "
         "comments excluded) names them. Definitions that a proof uses only through definitional unfolding without "
         "naming them (for example `changeMask` inside `returnMask`, `lapLabels` inside `stageCertificate_succ_τ`) "
         "are not listed.\n\n")
for title, table in (("4.1 The Parity library (`TurmiteLean/Parity`)", PARITY),
                     ("4.2 The plateau end-strip modules (`TurmiteLean/Highways/PlateauSeparation`)", ENDSTRIP),
                     ("4.3 The plateau-reduction module (`TurmiteLean/Highways/Plateau/Geometry.lean`)", REDUCTION)):
    o.append("### %s\n\n| name | module:line | what it supplies | used in |\n|---|---|---|---|\n" % title)
    for name, path, line, what in table:
        users = used_in(name)
        assert users, name
        o.append("| `%s` | %s:%d | %s | %s |\n" % (name, path, line, cell(what), ", ".join("`%s`" % u for u in users)))
    o.append("\n")
o.append("### 4.4 Core Lean lemmas\n\n| name | used in |\n|---|---|\n")
core = {}
for name, text in dblocks.items():
    for m in re.finditer(r"(?<![\w.'])((?:Nat|Classical|Fin)\.[A-Za-z_][\w.']*|absurd|funext|congrFun|ite_eq_left)\b",
                         text):
        lemma = m.group(1)
        while re.search(r"\.(mp|mpr|symm|trans|elim|1|2)$", lemma):
            lemma = re.sub(r"\.(mp|mpr|symm|trans|elim|1|2)$", "", lemma)
        core.setdefault(lemma, set()).add(name)
for lemma in sorted(core):
    users = [n for n in decls if n in core[lemma]]
    o.append("| `%s` | %s |\n" % (lemma, ", ".join("`%s`" % u for u in users)))
o.append("\nTactics used include `rw`, `show`, `exact`, `intro`, `apply`, `refine`, `funext`, `rcases`/`obtain`, "
         "`induction`, `constructor`, `generalize`, `revert`, `decide` (finite tables over symbols and parities, and "
         "two closed parity facts and one closed Nat fact), `rfl` (definitional unfolding of `lapSymbols` at a generic field and reflexivity) and "
         "`omega` (arithmetic only, at variable indices). The list of every `decide`, `rfl` and `omega`, with what it "
         "proves, is `phase1/scan.txt`; there is no `simp` or `norm_num`.\n")
o.append("""
## 5. Notes

**The offsets.** The field relation `field_shadow_upto` and the equal visit counts `visitCount_shadow_upto` hold for
every offset k ≤ τ. The visited-set relation `visited_shadow_upto` and the label identity `label_shadow_upto` (with
its equivalent form `labelDifference_shift`) hold for every k ≤ τ + 1. At τ + 1 only the rotor statement
`rotor_break` is made, with its consequence `no_toggle_after`; no field relation at τ + 1 is stated, and nothing is
claimed beyond τ + 1. Why the visited sets and the labels reach one offset further than the fields: the visited set
after a lap is `lapVisited` of the field and of the previous visited set, and `lapVisited` reads the field only
through its visit counts, which agree at every k ≤ τ (`visitCount_toggleOn`); the actual label after a lap is the
previous label plus the origin-curve indicator `gammaParity` of the field being lapped, which depends only on the
tiling, and the tilings agree at every k ≤ τ (a toggle keeps every rotor). So the update at the offset τ gives the
visited-set relation and the label identity at τ + 1, although the rotors at τ + 1 differ.

**What the least witness is.** `FirstSinglePass i j τ` says that some mask cell is passed exactly once by the lap of
the stage field at i + τ and that no mask cell is passed exactly once by a lap at i + k with k < τ. It reads the
lower segment alone (the stage fields at i + k), with the mask of i and j, and it is chosen in `Contact`
(`firstSinglePass_exists`) before any statement about later pairs of fields. It is unique (`firstSinglePass_unique`,
which has no collision hypothesis), so every clause stated for a τ with `FirstSinglePass i j τ` is about the same τ;
`first_single_pass_shadow` and `first_single_pass_contact` are assembled from those clauses for the τ of
`firstSinglePass_exists`.

**What is conditional.** Every theorem of `Contact`, `StoppedShadow` and `Bounds` that has a collision hypothesis
(the oddness of i and j and `BlankReturnDataEq i j`, with `i < j` where a proof uses it) says nothing unless a
collision exists; none of them shows that a collision exists or that none does. The two local laws and the H1 lemma
of `LocalLaws`, the uniqueness `firstSinglePass_unique` and the helpers have no collision hypothesis. Given a
collision, the first single-pass contact is forced, not forbidden: it happens at the lap i + τ. The rotor difference
at τ + 1 concerns the shifted pair (i + τ + 1, j + τ + 1) and contradicts nothing about the pair (i, j), whose data
are equal by hypothesis.

**What is not proved.** In substance from the commission (its section 6): shifted-record classification,
support-component persistence and terminal sliding are deferred; a shifted discrepancy gives no contradiction to the
original data equality; collision existence and determination on R remain open. Later admissibility of δ is not
shown: the label identity uses only the actual labels and addition in `Parity`.
""")
with open(out, "x", encoding="utf-8") as f:
    f.write("".join(o))
print("written:", out, "rows:", len(ROWS), "helpers:", len(helpers), "core lemmas:", len(core))
