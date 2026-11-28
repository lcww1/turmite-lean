"""make_theorem_correspondence.py - writes theorem_correspondence.md for the M2 plateau terminal-sliding evidence
(Phase 2 brief, step 7; the commission: "Hand back a concise mapping from each target to its declaration, with exact
hypotheses, witness fields, offset ranges and terminal bound. Identify any missing implication or weaker result
explicitly."). After docs/m2_plateau_first_single_pass_evidence/make_theorem_correspondence.py (a read-only model).
Written by the subagent (Claude Opus 5.5).

Statements are never retyped: every formal statement in the table is taken by this script from the verifier's
elaborated signatures (plateau_terminal_sliding_theorem_statements.txt); the line numbers and the uses of helpers and
inherited results from the four module sources; the foundations from the terminal-sliding kernel audit file. The
hypotheses column is the elaborated statement's leading binders and premises, peeled one by one (a binder group, or a
premise before a top-level arrow) until the conclusion; the rest is the conclusion. The module:line of each inherited
result is checked by this script against the named source file (each such file is asserted to be in the list of the
Lean files outside the closed modules). What is written by hand below is commentary: the commission target each row
answers, the label of each kind of hypothesis (assigned by pattern), the witness, the offset range or timestamp, the
conclusion in words, the relation to the commissioned form, the short descriptions of inherited results, and the prose
of part 5. In part 1 the namespace qualifiers are removed (TurmiteLean.Parity.blank becomes Parity.blank); part 2
gives the statements in full. Reads files only; writes one new file (refused if it exists); starts no process. The
audit file name and the record wording are assembled at run time.
Run: python3 -I make_theorem_correspondence.py <statements file> <audit file> <output path>
Version 2 (version 1 kept in scratch; its one test run, on the verifier's two outputs, was never placed): the sentence
of part 5 on component persistence reworded (it gives the CurveConnected counts per module plainly).
"""
import hashlib
import os
import re
import sys

REPO = "/Users/liamwelsh/Claude/turmite-lean"
LISTFILE = ("/private/tmp/claude-501/-Users-liamwelsh-Claude-Turmites--claude-worktrees-lean-programme-handover-4d4bb8/"
            "d6dcfc3d-20e0-4b8e-9afd-fb819af5f2cb/scratchpad/pts_inputs_open/lean_files_no_replay.txt")
STATEMENTS, AUDIT, out = sys.argv[1], sys.argv[2], sys.argv[3]
if os.path.exists(out):
    sys.exit("REFUSED: " + out + " exists")
MODULES = ["ShiftedData", "Witnesses", "Slide", "Terminal"]
SRC = {m: REPO + "/TurmiteLean/Highways/PlateauTerminalSliding/" + m + ".lean" for m in MODULES}
P = "TurmiteLean.Highways.PlateauTerminalSliding."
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
assert len(blocks) == 36, len(blocks)
audit = {}
for line in open(AUDIT, encoding="utf-8").read().splitlines():
    m = re.match(r"^'([^']+)' (does not depend on any " + WORD + r"|depends on " + WORD + r": \[(.*)\])$", line)
    assert m, line
    audit[m.group(1)] = m.group(3) if m.group(3) is not None else "none"
allowed_files = set(l.strip() for l in open(LISTFILE, encoding="utf-8") if l.strip())

QUALS = [(re.compile(r"\bTurmiteLean\.Parity\.blank\b"), "Parity.blank"),
         (re.compile(r"\bTurmiteLean\.Highways\.(?:PlateauTerminalSliding|PlateauFirstContact|PlateauSeparation|"
                     r"Plateau)\."), ""),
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


def peel(s):
    """Leading binder groups and premises of an elaborated statement, then its conclusion."""
    hyps, rest = [], s
    while True:
        if rest.startswith("∀ "):
            c = top_index(rest, ",")
            assert c > 0, rest[:60]
            for g in binder_groups(rest[2:c]):
                hyps.append("∀ " + g)
            rest = rest[c + 1:].strip()
            continue
        if rest.startswith("¬∀") or rest.startswith("¬∃") or rest.startswith("∃"):
            break
        a = top_index(rest, " → ")
        if a > 0:
            hyps.append(rest[:a].strip())
            rest = rest[a + 3:].strip()
            continue
        break
    return hyps, rest.strip()


def kind(h):
    if h.startswith("∀ "):
        return "binder"
    if re.fullmatch(r"\w+ % 2 = 1", h):
        return "oddness"
    if re.fullmatch(r"[ij] < [ij]", h):
        return "order"
    if h == "BlankReturnDataEq i j":
        return "data equality"
    if h == "BlankReturnDataEq (i + 2) (j + 2)":
        return "data equality of the slid pair (the slide succeeds)"
    if h == "¬BlankReturnDataEq (i + 2) (j + 2)":
        return "data inequality of the slid pair (the slide fails)"
    if h == "FirstSinglePass i j τ":
        return "least witness"
    if re.fullmatch(r"[kτN0-9 +\-]+ (≤|<) [kτN0-9 +\-]+", h):
        return "range"
    if re.fullmatch(r"(returnMask i j|SinglePass i j τ|CompanionCell \(.*\)|T) x", h):
        return "cell"
    if h == "σ' = toggleOn σ T":
        return "field relation"
    if re.fullmatch(r"\(∀ \(y : Cell\), T y → visitCount .* y = 0\)", h):
        return "zero counts"
    if h == "visitCount σ x = 1":
        return "single pass"
    if h == "(A ↔ ¬B)":
        return "logical premise"
    return "other"


def cell(s):
    return s.replace("|", "\\|").replace("\n", " ")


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
curve_tokens = {}
for mod in MODULES:
    raw = open(SRC[mod], encoding="utf-8").read()
    curve_tokens[mod] = raw.count("CurveConnected")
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
assert all(d[2] == "theorem" for d in decls.values()), "a definition exists"


def used_in(token, exclude=None):
    rx = re.compile(r"(?<![\w'])" + re.escape(token) + r"(?![\w'])")
    return [n for n in decls if n != exclude and rx.search(dblocks[n])]


def closure(start):
    seen, todo = set(), [start]
    while todo:
        t = todo.pop()
        for u in used_in(t, exclude=t):
            if u not in seen:
                seen.add(u)
                todo.append(u)
    return [n for n in decls if n in seen]


# ---------------------------------------------------------------- rows of part 1 (commentary by hand)
# (commission target, [Lean names], witness, offset range or timestamp, conclusion in words, relation)
NOI = "holds without the hypothesis i < j"
ROWS = [
    ("§2 the criterion, both directions: BlankReturnDataEq (i+k) (j+k) ↔ ∀ x, M x → ¬ CompanionCell σ_(i+k+1) x, "
     "for every k with k + 2 ≤ τ (odd k included)", ["shifted_data_iff"], "none",
     "k + 2 ≤ τ; the companions attached by the lap at i + k + 1",
     "the complete data of the shifted pair (i + k, j + k) are equal exactly when no mask cell lies on a companion "
     "attached by the lap at i + k + 1", "as commissioned (both directions; odd k included); stronger: " + NOI),
    ("§2 'the same criterion classifies R_(i+k) = R_(j+k)'", ["shifted_record_iff"], "none",
     "k + 2 ≤ τ; the records at i + k and j + k; the lap at i + k + 1",
     "the stored records at i + k and j + k are equal exactly when no mask cell lies on a companion attached by the "
     "lap at i + k + 1", "as commissioned; stronger: " + NOI),
    ("§2 'On this range the visited sets and rotor fields already agree' (data equality ⇔ record equality)",
     ["shifted_data_iff_record"], "none", "k ≤ τ (wider than the commissioned k + 2 ≤ τ)",
     "the complete data of the shifted pair are equal exactly when its two stored records are equal",
     "the session's addition (the wider range k ≤ τ); " + NOI),
    ("§2 necessity: a mask cell on the indicated companion 'is off both relevant origin curves, hence lies in the "
     "stored parity domain'", ["mask_companion_in_piDom"],
     "the given mask cell x (cell hypotheses M x and CompanionCell σ_(i+k+1) x)",
     "k + 2 ≤ τ; the stored π domain of the record at i + k",
     "such a cell lies in the stored π domain of the record at i + k",
     "the session's addition: a step of the commissioned necessity proof stated as a theorem; " + NOI),
    ("§2 the equivalent formulation 'M avoids K2 Parity.blank (i+k)': the two avoidance conditions agree",
     ["mask_avoids_K2_iff"], "none", "k + 2 ≤ τ; K2 at i + k; the lap at i + k + 1",
     "the mask avoids K2 Parity.blank (i + k) exactly when it avoids the companions attached by the lap at i + k + 1",
     "as commissioned (K2_iff with the zero counts on M at k and k + 1); " + NOI),
    ("§2 the criterion in the K2 form", ["shifted_data_iff_K2"], "none", "k + 2 ≤ τ; K2 at i + k",
     "the complete data of the shifted pair are equal exactly when the mask avoids K2 Parity.blank (i + k)",
     "as commissioned; " + NOI),
    ("§3 k = τ−2: 'Use gammaCell_lap_confined at offset τ−1 and the zero counts below τ to put x on a companion of "
     "that lap and off the two record origin curves'", ["contact_cell_on_companion"],
     "a contact cell x (cell hypothesis S_τ(x)); no existential witness",
     "the companions attached by the lap at i + (τ − 1); the origin curves of the laps at i + (τ − 2) and i + (τ − 1)",
     "x lies on a companion attached by the lap at i + (τ − 1) and on neither origin curve of the laps at i + (τ − 2) "
     "and i + (τ − 1)",
     "the session's addition: the first step of the commissioned τ − 2 witness stated as a theorem; " + NOI),
    ("§3 k = τ−2: 'Stored π differs at x. ... Exhibit membership in each record's π domain and compare its values at "
     "x.'", ["pi_witness"],
     "the contact cell x; the existential witnesses h₁ and h₂ (x in the stored π domain of the record at i + (τ − 2) "
     "and of the record at j + (τ − 2), each in its own record); the stored field π",
     "at τ − 2: the records at i + (τ − 2) and j + (τ − 2)",
     "x lies in both stored π domains, and the two stored parities at x differ", "as commissioned; " + NOI),
    ("§3 k = τ−1 and k = τ: the exchange decisions of 'the laps at i+τ and j+τ' are opposite ('Both singly pass x, "
     "and exchanged_single_iff with the opposite symbol parities gives opposite decisions.')",
     ["exchange_decisions_opposite"], "the contact cell x", "the laps at i + τ and j + τ",
     "the lap at i + τ exchanges x exactly when the lap at j + τ does not",
     "the session's addition: the shared step of the F1 and F0 witnesses stated as a theorem; " + NOI),
    ("§3 k = τ−1: 'The stored F1 decisions at x differ.'", ["F1_witness"], "the contact cell x; the stored field F1",
     "at τ − 1: the records at i + (τ − 1) and j + (τ − 1), whose F1 fields are the exchange decisions of the laps at "
     "i + τ and j + τ", "the F1 decisions of the two records at x differ", "as commissioned; " + NOI),
    ("§3 k = τ: 'The stored F0 decisions at x differ.'", ["F0_witness"], "the contact cell x; the stored field F0",
     "at τ: the records at i + τ and j + τ, whose F0 fields are the exchange decisions of the laps at i + τ and j + τ",
     "the F0 decisions of the two records at x differ", "as commissioned; " + NOI),
    ("§3 k = τ+1: 'The rotor fields differ at x by rotor_break. This suffices for inequality of the permitted data at "
     "this offset.'", ["shifted_data_ne_at_tau_plus_one"],
     "none in the statement; inside the proof a contact cell x (from FirstSinglePass) and the rotor fields, through "
     "the inherited rotor_break", "at τ + 1: the stages at i + (τ + 1) and j + (τ + 1)",
     "the complete data of the shifted pair at offset τ + 1 are not equal",
     "as commissioned (the rotor witness is the inherited rotor_break); " + NOI),
    ("§3 'deduce ¬ BlankReturnDataEq (i+k) (j+k)' at τ − 2, at τ − 1 and at τ, one offset each",
     ["shifted_data_ne_at_tau_minus_two", "shifted_data_ne_at_tau_minus_one", "shifted_data_ne_at_tau"],
     "none in the statements; inside the proofs a contact cell and, in turn, the π, F1 and F0 witnesses",
     "at τ − 2; at τ − 1; at τ", "the complete data of the shifted pair are not equal at the offset",
     "the session's addition: the commissioned deduction stated offset by offset; " + NOI),
    ("§3 'deduce ¬ BlankReturnDataEq (i+k) (j+k) for every τ−2 ≤ k ≤ τ+1'", ["four_differences"], "none",
     "τ − 2 ≤ k ≤ τ + 1", "the complete data of the shifted pair (i + k, j + k) are not equal for every such k",
     "as commissioned; " + NOI),
    ("(the stored records differ at the three offsets where a stored field differs)", ["three_record_differences"],
     "none in the statement; inside the proof a contact cell and the π, F1 and F0 witnesses", "τ − 2 ≤ k ≤ τ",
     "the stored records at i + k and j + k are not equal for every such k", "the session's addition; " + NOI),
    ("§3 'At τ−2 the criterion in §2 still holds and its avoidance condition fails.'",
     ["avoidance_fails_at_tau_minus_two"],
     "none in the statement (a negated universal); inside the proof a contact cell",
     "at τ − 2: the companions attached by the lap at i + (τ − 2) + 1",
     "some mask cell lies on a companion attached by the lap at i + (τ − 2) + 1: the avoidance condition of the "
     "criterion fails at k = τ − 2, where the criterion itself holds (k + 2 ≤ τ)", "as commissioned; " + NOI),
    ("§3 'At the original pair M avoids K2 Parity.blank i.'", ["original_mask_avoids_K2"], "none",
     "at the original pair: K2 at i", "no mask cell lies in K2 Parity.blank i",
     "as commissioned; " + NOI + " and without a least offset"),
    ("§4 the exact two-step slide: BlankReturnDataEq (i+2) (j+2) ↔ 4 ≤ τ ∧ (∀ x, M x → ¬ CompanionCell σ_(i+3) x)",
     ["two_step_slide_iff"], "none", "the slid pair (i + 2, j + 2); the lap at i + 3",
     "the data at (i + 2, j + 2) are equal exactly when 4 ≤ τ and no mask cell lies on a companion attached by the lap "
     "at i + 3",
     "as commissioned (τ = 3 by the F1 witness at k = 2; τ ≥ 4 by the criterion at k = 2); " + NOI),
    ("§4 'a successful slide in fact requires τ ≥ 5'", ["slide_requires_five"], "none",
     "the slid pair (i + 2, j + 2)", "equal data at (i + 2, j + 2) force 5 ≤ τ",
     "as commissioned (at τ = 4 the offset 2 is the endpoint τ − 2 of the four differences); " + NOI),
    ("§4 'For a successful slide prove that i+2 and j+2 form an ordered odd collision, their actual label difference "
     "is δ, their return mask is M, and FirstSinglePass (i+2) (j+2) (τ−2) holds.'", ["slide_package"], "none",
     "the slid pair (i + 2, j + 2); its least offset τ − 2",
     "(i + 2) and (j + 2) are odd, i + 2 < j + 2, their data are equal, their label difference is δ, their mask is M, "
     "their least single-pass offset is τ − 2, and 5 ≤ τ",
     "as commissioned, with 5 ≤ τ added; the δ, M and least-offset clauses hold without the slide "
     "(labelDifference_shift, returnMask_shift, firstSinglePass_shift_two)"),
    ("§4 'their return mask is M' (general form; 'Use labelDifference_shift and the definition of returnMask.')",
     ["returnMask_shift"], "none", "k ≤ τ + 1", "the return mask of the shifted pair (i + k, j + k) is M",
     "the session's addition: the general form; holds without the slide and without i < j"),
    ("§4 'Transport the contact witness and its minimality by reindexing SinglePass.' (general form)",
     ["firstSinglePass_shift"], "none in the statement (the transported contact witness is the existential of "
     "FirstSinglePass)", "k ≤ τ; the least offset τ − k",
     "the shifted pair (i + k, j + k) has least single-pass offset τ − k",
     "the session's addition: the general form; holds without the slide and without i < j"),
    ("§4 'FirstSinglePass (i+2) (j+2) (τ−2) holds'", ["firstSinglePass_shift_two"], "none",
     "the slid pair; its least offset τ − 2", "the pair (i + 2, j + 2) has least single-pass offset τ − 2",
     "as commissioned; holds without the slide and without i < j"),
    ("§5 'a single existence theorem for the full chain', 'For some n ≤ (τ−3)/2 (natural division)', the witnesses "
     "derived 'from the original collision hypotheses alone'", ["terminal_sliding"],
     "the existential witnesses τ (a least single-pass offset), n (the number of slides), τr for every r ≤ n, τs for "
     "the terminal pair, and an existential mask cell x in the terminal alternative",
     "n ≤ (τ − 3) / 2 (natural division; n = 0 permitted); r ≤ n; r < n; the laps at i + 2r + 3, i + 2n + 2, "
     "i + 2n + 3", "for odd returns i < j with equal data there are τ and n ≤ (τ − 3) / 2 carrying the whole chain",
     "as commissioned"),
    ("§5 the chain for the given least offset τ", ["terminal_chain_of_first"],
     "the existential witnesses n, τr for every r ≤ n, τs and the terminal mask cell x",
     "n ≤ (τ − 3) / 2; r ≤ n; r < n", "the chain of terminal_sliding for a given τ with FirstSinglePass i j τ",
     "the session's addition (terminal_sliding derives τ from firstSinglePass_exists and applies it)"),
    ("§5 clause: 'For every r ≤ n require an ordered odd collision at (i_r,j_r), with original δ and M and least "
     "offset τ_r satisfying τ_r + 2r = τ.'", ["terminal_sliding", "terminal_chain_of_first"],
     "the existential τr for every r ≤ n", "r ≤ n",
     "(i + 2r) and (j + 2r) are odd, i + 2r < j + 2r, their data are equal, their label difference is δ and their "
     "mask M, and FirstSinglePass (i + 2r) (j + 2r) τr with τr + 2r = τ", "as commissioned"),
    ("§5 clause: 'For each r < n the proved one-step criterion licenses the next pair.'",
     ["terminal_sliding", "terminal_chain_of_first"], "none", "r < n; the lap at i + 2r + 3",
     "4 ≤ τr and no cell of the original mask lies on a companion attached by the lap at i + 2r + 3: the right-hand "
     "side of the slide criterion at (i + 2r, j + 2r)", "as commissioned (the criterion written with the original M)"),
    ("§5 the stopping condition: 'At r = n require both the collision itself and ¬ BlankReturnDataEq (i_n+2) (j_n+2).'",
     ["terminal_sliding", "terminal_chain_of_first"], "none",
     "at r = n: the immediate +2 successor (i + 2n + 2, j + 2n + 2)",
     "the data at (i + 2n + 2, j + 2n + 2) are not equal; the clause at r = n gives the collision at (i + 2n, j + 2n)",
     "as commissioned"),
    ("§5 the two terminal alternatives: 'τ* = 3 and ∃ x, M x ∧ CompanionCell σ_(i*+2) x, or 4 ≤ τ* and ∃ x, M x ∧ "
     "CompanionCell σ_(i*+3) x' (with the original mask)",
     ["terminal_sliding", "terminal_chain_of_first", "terminal_alternatives"],
     "the existential τs (the terminal pair's least offset) and an existential mask cell x",
     "at the terminal pair (i + 2n, j + 2n), τs + 2n = τ: the laps at i + 2n + 2 (τs = 3) and i + 2n + 3 (4 ≤ τs); "
     "for terminal_alternatives, one pair: the laps at i + 2 and i + 3",
     "either τs = 3 and a mask cell lies on a companion attached by the lap at i + 2n + 2, or 4 ≤ τs and a mask cell "
     "lies on a companion attached by the lap at i + 2n + 3",
     "as commissioned; terminal_alternatives (the one-pair form, the session's addition) is stated under the failed "
     "slide, and its first alternative does not use that premise"),
]
row_names = [n for r in ROWS for n in r[1]]
assert all(n in decls for n in row_names), [n for n in row_names if n not in decls]
targets = ["shifted_data_iff_record", "shifted_record_iff", "shifted_data_iff", "mask_avoids_K2_iff",
           "shifted_data_iff_K2", "mask_companion_in_piDom", "original_mask_avoids_K2", "contact_cell_on_companion",
           "pi_witness", "avoidance_fails_at_tau_minus_two", "exchange_decisions_opposite", "F1_witness", "F0_witness",
           "shifted_data_ne_at_tau_minus_two", "shifted_data_ne_at_tau_minus_one", "shifted_data_ne_at_tau",
           "shifted_data_ne_at_tau_plus_one", "four_differences", "three_record_differences", "two_step_slide_iff",
           "slide_requires_five", "returnMask_shift", "firstSinglePass_shift", "firstSinglePass_shift_two",
           "slide_package", "terminal_alternatives", "terminal_chain_of_first", "terminal_sliding"]
assert len(targets) == 28 and set(targets) == set(row_names), (set(targets) ^ set(row_names))

PARITY = [
    ("stageRecord", "TurmiteLean/Parity/StageRecord.lean", 35, "the stored record of a stage state, ten fields (definition)"),
    ("StoredArcState.π_congr", "TurmiteLean/Parity/ChangeClassification.lean", 135,
     "π across an equality of records, a membership proof taken in each record"),
    ("stageRecord_piDom_of", "TurmiteLean/Parity/ChangeClassification.lean", 144,
     "a companion cell of the next lap off both origin curves lies in the stored π domain"),
    ("stageRecord_toggleOn", "TurmiteLean/Parity/ComponentToggle.lean", 316,
     "equal stored records of a field and its toggle, from the three premises"),
    ("companionCell_lap_toggleOn", "TurmiteLean/Parity/ComponentToggle.lean", 306,
     "a toggle with zero counts at both stages keeps the companion cells of the next lap"),
    ("lapSymbols_toggleOn", "TurmiteLean/Parity/ComponentToggle.lean", 240, "the lap commutes with a toggle off Γ(σ)"),
    ("gammaCell_toggleOn", "TurmiteLean/Parity/ComponentToggle.lean", 221, "a toggle keeps the origin-curve cells"),
    ("parity_toggleOn", "TurmiteLean/Parity/ComponentToggle.lean", 98, "a toggle complements the parity exactly on T"),
    ("rotorOf_toggleOn", "TurmiteLean/Parity/ComponentToggle.lean", 91, "a toggle keeps every rotor"),
    ("visitCount_toggleOn", "TurmiteLean/Parity/ComponentToggle.lean", 229, "a toggle keeps every visit count"),
    ("toggleOn", "TurmiteLean/Parity/ComponentToggle.lean", 81, "the low-bit toggle on a cell predicate (definition)"),
    ("not_gammaCell_iff", "TurmiteLean/Parity/Companions.lean", 46, "off the origin curve ⇔ visit count zero"),
    ("gammaCell_iff", "TurmiteLean/Parity/Companions.lean", 43, "on the origin curve ⇔ positive visit count"),
    ("gammaCell_lap_confined", "TurmiteLean/Parity/Companions.lean", 117,
     "the one-lap confinement: a cell of the next origin curve lies on the current origin curve or on a companion "
     "attached by the lap"),
    ("CompanionCell", "TurmiteLean/Parity/Companions.lean", 41, "the cells of the companions attached by a lap (definition)"),
    ("GammaCell", "TurmiteLean/Parity/Companions.lean", 38, "the cells of the origin curve (definition)"),
    ("K2", "TurmiteLean/Parity/DecisionDomains.lean", 68, "K2_i (definition)"),
    ("K2_iff", "TurmiteLean/Parity/DecisionDomains.lean", 71, "K2_i = cells(Γ_i) ∪ cells(Γ_{i+1}) ∪ cells(Φ_i)"),
    ("exchanged_single_iff", "TurmiteLean/Parity/Lap.lean", 167, "a singly passed cell is exchanged iff its symbol is odd"),
    ("Exchanged", "TurmiteLean/Parity/Lap.lean", 92, "the exchange decision of a lap (definition)"),
    ("lapSymbols", "TurmiteLean/Parity/Lap.lean", 84, "one lap of a symbol field (definition)"),
    ("visitCount", "TurmiteLean/Parity/Lap.lean", 70, "the visit multiplicity (definition)"),
    ("blankReturnDataEq_iff", "TurmiteLean/Parity/ReturnDataBridge.lean", 64,
     "BlankReturnDataEq unfolded into its three equalities"),
    ("BlankReturnDataEq", "TurmiteLean/Parity/ReturnDataBridge.lean", 57,
     "the semantic equality of the blank-return data (definition)"),
    ("lapIter_succ'", "TurmiteLean/Parity/Returns.lean", 112, "lapIter (k + 1) σ = lapSymbols (lapIter k σ)"),
    ("parity_add_one_ne", "TurmiteLean/Parity/CertificateUniqueness.lean", 51, "a + 1 ≠ a in Parity"),
    ("parity", "TurmiteLean/Parity/Symbols.lean", 31, "the parity of a symbol (definition)"),
    ("changeMask", "TurmiteLean/Parity/AdmissibleChange.lean", 78, "the toggle mask of a change (definition)"),
    ("lapIter", "TurmiteLean/Parity/Transport.lean", 57, "the stage fields (definition)"),
    ("visitedIter", "TurmiteLean/Parity/Transport.lean", 61, "the stored visited sets (definition)"),
    ("emptyVisited", "TurmiteLean/Parity/Returns.lean", 51, "the empty visited set (definition)"),
    ("blank", "TurmiteLean/Parity/Returns.lean", 44, "the blank start (definition)"),
]
FIRSTCONTACT = [
    ("SinglePass", "TurmiteLean/Highways/PlateauFirstContact/Contact.lean", 52, "the commission's S_k(x) (definition)"),
    ("FirstSinglePass", "TurmiteLean/Highways/PlateauFirstContact/Contact.lean", 57,
     "the least single-pass offset (definition)"),
    ("firstSinglePass_exists", "TurmiteLean/Highways/PlateauFirstContact/Contact.lean", 139,
     "a least single-pass offset exists for odd returns i < j with equal data"),
    ("firstSinglePass_three_le", "TurmiteLean/Highways/PlateauFirstContact/Contact.lean", 168, "3 ≤ τ"),
    ("zero_below", "TurmiteLean/Highways/PlateauFirstContact/StoppedShadow.lean", 97,
     "every mask cell has visit count 0 in σ_(i+k) for k < τ"),
    ("field_shadow_upto", "TurmiteLean/Highways/PlateauFirstContact/StoppedShadow.lean", 70,
     "σ_(j+k) = toggleOn σ_(i+k) M for k ≤ τ"),
    ("visited_shadow_upto", "TurmiteLean/Highways/PlateauFirstContact/StoppedShadow.lean", 123,
     "V_(j+k) = V_(i+k) for k ≤ τ + 1"),
    ("rotor_break", "TurmiteLean/Highways/PlateauFirstContact/StoppedShadow.lean", 174,
     "the rotors at τ + 1 differ exactly at the mask cells singly passed at τ"),
    ("labelDifference_shift", "TurmiteLean/Highways/PlateauFirstContact/StoppedShadow.lean", 240,
     "labelDifference (i + k) (j + k) = labelDifference i j for k ≤ τ + 1"),
]
ENDSTRIP = [
    ("labelDifference", "TurmiteLean/Highways/PlateauSeparation/Shadow.lean", 51, "δ, the actual label difference (definition)"),
    ("returnMask", "TurmiteLean/Highways/PlateauSeparation/Shadow.lean", 55, "M = changeMask δ (definition)"),
    ("returnMask_off_origin_curves", "TurmiteLean/Highways/PlateauSeparation/Shadow.lean", 109,
     "M is off the origin curves at i, i + 1, i + 2 and off the companions of the lap at i + 1"),
]
for name, path, line, what in PARITY + FIRSTCONTACT + ENDSTRIP:
    assert path in allowed_files, path
    text = open(REPO + "/" + path, encoding="utf-8").read().split("\n")
    short = name.split(".")[-1]
    assert re.search(r"(?<![\w'])" + re.escape(short) + r"(?![\w'])", text[line - 1]), (name, path, line)

# ---------------------------------------------------------------- output
o = []
o.append("# Theorem correspondence — M2 shifted records and finite terminal sliding (commission sections 2–5)\n\n")
o.append("Generated by `make_theorem_correspondence.py` (beside this file), a script written by the subagent (Claude "
         "Opus 5.5), from the four modules that the subagent wrote and from the verifier's two outputs "
         "`plateau_terminal_sliding_theorem_statements.txt` and the terminal-sliding kernel audit file. The 28 fixed "
         "statements are the orchestrating session's (Claude Fable 5.2; its file `targets_fixed.lean`, fixed before "
         "Phase 1); the subagent proved them in the four modules and wrote the eight helpers. No statement is retyped "
         "here: the formal text comes from the files below, as the script's docstring explains; the commentary columns "
         "and the prose of part 5 are written by hand. Every theorem here is kernel-checked by the pinned Lean 4.34.1 "
         "in the run of record (`verify_parity_output.txt`); the foundations column is the kernel audit's set. Inputs "
         "(sha256 when generated):\n\n")
for path in [SRC[m] for m in MODULES]:
    o.append("- `%s` — `%s`\n" % (os.path.relpath(path, REPO), sha(path)))
for path in [STATEMENTS, AUDIT]:
    o.append("- `%s` — `%s`\n" % (os.path.basename(path), sha(path)))
o.append("\nNotation: σ_r = `lapIter r Parity.blank`, V_r = `visitedIter r Parity.blank emptyVisited`, R_r = "
         "`stageRecord σ_r V_r`, M = `returnMask i j`, δ = `labelDifference i j`, S_τ(x) = `SinglePass i j τ x` "
         "(a contact cell).\n")
o.append("\n## 1. One row per commission target, in the commission's order\n\n")
o.append("Hypotheses are every leading binder group and premise of the elaborated statement, in order (qualifiers "
         "removed), with its kind in brackets (binder, oddness, order, data equality, least witness, range, cell; for "
         "the slide statements, the data (in)equality of the slid pair); `·` separates them, and the rest of the "
         "statement is the conclusion. A row naming several declarations gives their cells one after the other, "
         "separated by `‖`. There is no missing implication and no weaker result: every fixed statement is proved as "
         "fixed.\n\n")
o.append("| commission target | Lean name | module:line | exact hypotheses | witness | offset range or timestamp of the "
         "conclusion | conclusion in words | relation to the commissioned form | foundations |\n")
o.append("|---|---|---|---|---|---|---|---|---|\n")
for item, names, witness, offsets, words, rel in ROWS:
    lean, where, hyps_cells, founds = [], [], [], []
    for name in names:
        mod, line, kd, priv = decls[name]
        lean.append("`%s`" % name)
        where.append("%s.lean:%d" % (mod, line))
        hs, concl = peel(statement(name))
        hyps_cells.append(" · ".join("`%s` [%s]" % (x, kind(x)) for x in hs) if hs else "(none)")
        founds.append(audit[P + name])
    sep = " ‖ "
    o.append("| %s | %s | %s | %s | %s | %s | %s | %s | %s |\n" % (
        cell(item), sep.join(lean), sep.join(where), cell(sep.join(hyps_cells)), cell(witness), cell(offsets),
        cell(words), cell(rel), cell(sep.join(founds))))
kinds_seen = {}
for name in targets:
    for h in peel(statement(name))[0]:
        kinds_seen[kind(h)] = kinds_seen.get(kind(h), 0) + 1
assert "other" not in kinds_seen, kinds_seen
o.append("\nHypothesis kinds over the 28 fixed statements (each statement counted once): %s.\n"
         % ", ".join("%s %d" % (k, v) for k, v in sorted(kinds_seen.items())))
o.append("\n## 2. Every elaborated statement, in full (`plateau_terminal_sliding_theorem_statements.txt`)\n\n")
o.append("All %d public declarations of the four modules, in the generator's order (the 28 fixed statements and the "
         "eight helpers); there are no definitions and no private declarations.\n\n```text\n" % len(blocks))
o.append(stext if stext.endswith("\n") else stext + "\n")
o.append("```\n\n## 3. Helper lemmas (all public theorems; there are no helper definitions and no private "
         "declarations)\n\n")
o.append("| helper | module:line | statement | collision hypothesis | used in |\n|---|---|---|---|---|\n")
helpers = [n for n in decls if n not in set(row_names)]
assert len(helpers) == 8, helpers
for name in helpers:
    mod, line, kd, priv = decls[name]
    users = used_in(name, exclude=name)
    st = statement(name)
    coll = "yes (oddness, data equality, least witness)" if "BlankReturnDataEq i j" in st else "none"
    o.append("| `%s` | %s.lean:%d | `%s` | %s | %s |\n" % (name, mod, line, cell(st), coll,
                                                           ", ".join("`%s`" % u for u in users) or "—"))
o.append("\n## 4. Inherited results the proofs rest on\n\n")
o.append("All of them are declarations at the baseline commit c2d8f0d7, unchanged; 'module:line' was checked by the "
         "script against the source file; 'used in' lists the declarations of the four modules whose source code "
         "(statement or proof, comments excluded) names them. Definitions that a proof uses only through definitional "
         "unfolding without naming them (for example `GammaCells` and `AttachedCells` inside `K2`) are not listed.\n\n")
for title, table in (("4.1 The Parity library (`TurmiteLean/Parity`)", PARITY),
                     ("4.2 The plateau first-contact modules of commit c2d8f0d7 "
                      "(`TurmiteLean/Highways/PlateauFirstContact`)", FIRSTCONTACT),
                     ("4.3 The plateau end-strip shadow module (`TurmiteLean/Highways/PlateauSeparation/Shadow.lean`)",
                      ENDSTRIP)):
    o.append("### %s\n\n| name | module:line | what it supplies | used in |\n|---|---|---|---|\n" % title)
    for name, path, line, what in table:
        users = used_in(name)
        assert users, name
        o.append("| `%s` | %s:%d | %s | %s |\n" % (name, path, line, cell(what), ", ".join("`%s`" % u for u in users)))
    o.append("\n")
o.append("### 4.4 Core Lean lemmas and constants named in the proofs\n\n| name | used in |\n|---|---|\n")
core = {}
for name, text in dblocks.items():
    for m in re.finditer(r"(?<![\w.'])((?:Nat|Classical)\.[A-Za-z_][\w.']*|absurd|congrFun|congrArg|ite_eq_left|"
                         r"Iff\.of_eq|Eq\.mp|Eq\.mpr|Or\.inl|Or\.inr)\b", text):
        lemma = m.group(1)
        while re.search(r"\.(mp|mpr|symm|trans|elim|1|2)$", lemma) and lemma not in ("Eq.mp", "Eq.mpr"):
            lemma = re.sub(r"\.(mp|mpr|symm|trans|elim|1|2)$", "", lemma)
        core.setdefault(lemma, set()).add(name)
for lemma in sorted(core):
    users = [n for n in decls if n in core[lemma]]
    o.append("| `%s` | %s |\n" % (lemma, ", ".join("`%s`" % u for u in users)))
o.append("\nTactics used: `intro`, `exact`, `rw`, `show`, `refine`, `constructor`, `apply`, `obtain`/`rcases`, "
         "`subst`, `induction`, `revert`, `decide` (once: the two-case parity table `parity_eq_one_iff_add_one_ne_one`), "
         "`rfl` (four times, reflexivity of `labelDifference i j` and `returnMask i j` in the chain proof) and `omega` "
         "(arithmetic on indices and offsets only, at variable indices). The list of every `decide`, `rfl` and `omega` "
         "with what it proves is `phase1/scan.txt`; there is no `simp` and no `norm_num`.\n")
pc = used_in("gammaCell_lap_confined")
through = closure("contact_cell_on_companion")
o.append("""
## 5. Notes

**The timestamps.** `CompanionCell σ_r x` says that the cell x lies on a companion attached by the lap of the stage
field at r. The criterion at offset k (`shifted_data_iff`, `shifted_record_iff`, `shifted_data_iff_K2`) reads the
companions attached by the lap at i + k + 1; the exact slide `two_step_slide_iff` reads the lap at i + 3;
`terminal_alternatives` reads the laps at i + 2 (when τ = 3) and i + 3 (when 4 ≤ τ); the chain reads the lap at
i + 2r + 3 for every r < n and, at the terminal pair, the laps at i + 2n + 2 and i + 2n + 3. The record at an offset
r, `stageRecord σ_r V_r`, stores in F0 the exchange decisions of the lap at r and in F1 those of the lap at r + 1;
its π is the symbol parity of the stage at r on the cells of the companions attached by the lap at r + 1 that lie off
the origin curves of the laps at r and r + 1. The four witnesses live at their own timestamps: at τ − 2 the stored π
fields of the records at i + (τ − 2) and j + (τ − 2), the contact cell lying on a companion attached by the lap at
i + (τ − 1) (`contact_cell_on_companion`, `pi_witness`); at τ − 1 the stored F1 fields of the records at
i + (τ − 1) and j + (τ − 1), which are the exchange decisions of the laps at i + τ and j + τ (`F1_witness`); at τ
the stored F0 fields of the records at i + τ and j + τ, the decisions of the same laps, now the current ones
(`F0_witness`); at τ + 1 the rotor fields of the stages at i + (τ + 1) and j + (τ + 1) (the inherited
`rotor_break`, used by `shifted_data_ne_at_tau_plus_one`).

**The ranges.** The criterion, for the complete data and for the records, holds for every k with k + 2 ≤ τ. Data
equality and record equality of the shifted pair are equivalent for every k ≤ τ (`shifted_data_iff_record`): there
the visited sets agree (for k ≤ τ + 1) and so do the rotor fields (for k ≤ τ). The complete data differ for every k
with τ − 2 ≤ k ≤ τ + 1 (`four_differences`) and the records for every k with τ − 2 ≤ k ≤ τ
(`three_record_differences`). The mask of the shifted pair is M for every k ≤ τ + 1 (`returnMask_shift`) and its
least single-pass offset is τ − k for every k ≤ τ (`firstSinglePass_shift`). Nothing is stated beyond τ + 1. At
k = τ − 2 the criterion holds and its avoidance condition fails (`avoidance_fails_at_tau_minus_two`), in agreement
with the difference at τ − 2; the commission remarks that earlier offsets can also fail that condition, and no
theorem here says which.

**What is conditional.** Every theorem with a collision hypothesis (the oddness of i and j and `BlankReturnDataEq i j`,
with `FirstSinglePass i j τ` where it is stated, and with `i < j` in `slide_package`, `terminal_chain_of_le`,
`terminal_chain_of_first` and `terminal_sliding`) says nothing unless a collision exists; none of them shows that a
collision exists or that none does. Four helpers have no collision hypothesis: `pi_ne_toggleOn` and
`exchanged_toggleOn_single_iff` (for an arbitrary symbol field and cell predicate), `parity_eq_one_iff_add_one_ne_one`
(a parity table) and `not_iff_of_iff_not_left` (propositional).

**What the terminal reduction says and does not say.** In the commission's words: "The stopping condition concerns the
immediate +2 successor. It supplies no classification of arbitrarily later pairs. This reduction is conditional and
is compatible with determination on R remaining open." The chain stops at the first n for which the data at
(i + 2n + 2, j + 2n + 2) differ; nothing is said about any pair beyond that successor. Every slid pair of the chain is
itself a collision by its own hypotheses, so the criterion is applied to it again; a difference of shifted data, at
any of the offsets τ − 2, …, τ + 1 or at the terminal successor, contradicts nothing about the original pair, whose
data are equal by hypothesis.

**Component persistence.** No proof uses it. Evidence: the number of occurrences of the token `CurveConnected` in the
four module sources (counted by this script) is %s; no proof states or uses a comparison of the curve connectivity of the tilings at two different offsets. The two
segments are compared offset by offset through the toggle, which keeps the tiling. The one inherited fact that relates
two consecutive offsets of one segment is the one-lap confinement `gammaCell_lap_confined`, an inclusion of the cells
of the next origin curve in the cells of the current origin curve and of the attached companions, not an equality of
connectivity relations; it is named in %s, and through that theorem the proofs of %s rest on it.

**What is not proved.** Persistence of components at τ + 1, or of unrelated components; admissibility of δ at a shifted
stage from mask equality alone; reflection; a general component classification; a reachability proof; that a
collision exists, or that none does; determination on R.
""" % ("; ".join("%s %d" % (m, curve_tokens[m]) for m in MODULES),
       ", ".join("`%s`" % u for u in pc), ", ".join("`%s`" % u for u in through)))
with open(out, "x", encoding="utf-8") as f:
    f.write("".join(o))
print("written:", out, "rows:", len(ROWS), "helpers:", len(helpers), "core lemmas:", len(core),
      "CurveConnected tokens:", curve_tokens, "users of gammaCell_lap_confined:", pc, "through it:", through)
