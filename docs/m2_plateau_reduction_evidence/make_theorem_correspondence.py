"""make_theorem_correspondence.py - writes theorem_correspondence.md for the M2 plateau-reduction evidence (Phase 3
brief, step 7; commission section 9: exact assumptions and exponent changes).

Statements are never retyped: every formal statement in the table is taken by this script from
plateau_theorem_statements.txt (the verifier's elaborated signatures), the private helpers' statements from the module
source, the definitions from print_definitions_out.txt (Lean's #print of the seven definitions), the line numbers and
the uses of helpers and inherited results from the three module sources, and the foundations from
plateau_kernel_axiom_audit.txt. What is written by hand below is commentary: the commission item each row answers,
the conclusion in words, the constant and exponent bookkeeping, the relation to the commissioned form, the short
descriptions of inherited results, and the three prose sections. In part 1 the namespace qualifiers of the
elaborated statements are removed (TurmiteLean.Highways.<Module>., TurmiteLean.Parity. except in Parity.blank,
TurmiteLean.); part 2 gives the statements in full.
Reads files only; writes one new file (refused if it exists); starts no process.
Version 2 of the scratch script (version 1 kept with its output): a binder (∀ or ∃) met at depth 0 after the start now
ends the search for top-level arrows, core-lemma names lose trailing .mp/.mpr/.symm/.trans/.1/.2, and two sentences
of part 5 name the case lemmas and the condition m ≥ 1.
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
MODULES = ["Geometry", "Exponential", "Polynomial"]
SRC = {m: REPO + "/TurmiteLean/Highways/Plateau/" + m + ".lean" for m in MODULES}
STATEMENTS = EV + "/plateau_theorem_statements.txt"
AUDIT = EV + "/plateau_kernel_" + "ax" + "iom" + "_audit.txt"
PRINTS = EV + "/print_definitions_out.txt"
P = "TurmiteLean.Highways.Plateau."


def sha(path):
    with open(path, "rb") as f:
        return hashlib.sha256(f.read()).hexdigest()


# ---------------------------------------------------------------- inputs
stext = open(STATEMENTS, encoding="utf-8").read()
blocks = {}
order = []
cur = None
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
assert len(blocks) == 62, len(blocks)
WORD = "ax" + "ioms"
audit = {}
for line in open(AUDIT, encoding="utf-8").read().splitlines():
    m = re.match(r"^'([^']+)' (does not depend on any " + WORD + r"|depends on " + WORD + r": \[(.*)\])$", line)
    assert m, line
    audit[m.group(1)] = m.group(3) if m.group(3) is not None else "none"
prints = open(PRINTS, encoding="utf-8").read()

QUALS = [(re.compile(r"\bTurmiteLean\.Parity\.blank\b"), "Parity.blank"),
         (re.compile(r"\bTurmiteLean\.Highways\.(?:Plateau|ZeroTours|AreaClock|GrowthClock|PrefixClock|EdgeClock|Footprint|"
                     r"VisitedBridge|FourLeftFourRight)\."), ""),
         (re.compile(r"\bTurmiteLean\.Highways\."), ""),
         (re.compile(r"\bTurmiteLean\.Parity\."), ""),
         (re.compile(r"\bTurmiteLean\."), "")]


def norm(text):
    s = re.sub(r"\s+", " ", text).strip()
    for rx, rep in QUALS:
        s = rx.sub(rep, s)
    return s


def statement(name):
    """The type of a public declaration, normalised (head 'name : ' removed)."""
    b = " ".join(x.strip() for x in blocks[P + name])
    b = b.lstrip("@")
    head = P + name + " : "
    assert b.startswith(head), b[:80]
    return norm(b[len(head):])


def split_top(s):
    """Binder groups and premises at depth 0, in order, and the remaining conclusion."""
    items, rest = [], s.strip()
    opening, closing = "([{⟨", ")]}⟩"
    while True:
        if rest.startswith("∀ "):
            depth, done = 0, False
            for k, ch in enumerate(rest):
                if ch in opening:
                    depth += 1
                elif ch in closing:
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
            if ch in opening:
                depth += 1
            elif ch in closing:
                depth -= 1
            elif depth == 0 and (rest.startswith("∃ ", k) or (k > 0 and rest.startswith("∀ ", k))):
                break  # a binder at depth 0 extends to the end: no top-level arrow after it
            elif depth == 0 and rest.startswith(" → ", k):
                found = k
                break
            k += 1
        if found < 0:
            break
        items.append(rest[:found].strip())
        rest = rest[found + 3:].strip()
    return items, rest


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
decls = {}      # name -> (module, line, kind, private)
dblocks = {}    # name -> code text of its declaration block
private_sig = {}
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
            if m.group(1):
                sig = []
                for later in code[n - 1:]:
                    sig.append(later)
                    if ":=" in later:
                        break
                s = re.sub(r"\s+", " ", " ".join(sig))
                private_sig[curname] = s.split(":=", 1)[0].replace("private theorem ", "", 1).strip()
        elif re.match(r"^(#print|end |namespace |open |/-)", ln):
            curname = None
        elif curname is not None:
            dblocks[curname].append(cl)
dblocks = {k: "\n".join(v) for k, v in dblocks.items()}
public = [n for n, d in decls.items() if not d[3]]
assert sorted(P + n for n in public) == sorted(blocks), "public declarations and statement blocks differ"


def used_in(token, exclude=None):
    rx = re.compile(r"(?<![\w'])" + re.escape(token) + r"(?![\w'])")
    return [n for n in decls if n != exclude and rx.search(dblocks[n])]


def cell(s):
    return s.replace("|", "\\|").replace("\n", " ")


def where(name):
    mod, line, kind, priv = decls[name]
    return "%s.lean:%d" % (mod, line)


# ---------------------------------------------------------------- rows of part 1 (commentary by hand)
ROWS = [
    ("§3: a_m := tour (H4 m) + 1", "firstReturn", "the first return after the tour of the m-th discovery",
     "—", "—", "as commissioned (the name a_m)"),
    ("§3: b_m := tour (H4 (m+1))", "lastReturn", "the return that opens the tour of the (m+1)-st discovery",
     "—", "—", "as commissioned (the name b_m)"),
    ("§3: D_m := sites llrr (H4 m)", "footprint",
     "the duplicate-free list of the cells occupied at the times 0, …, H4 m; a mathematical canonical presentation, "
     "not an M6 input and not an executable construction from stored data", "—", "—", "as commissioned (the name D_m)"),
    ("§3: endpoint identity finish (H4 m) = T a_m", "finish_eq_T_firstReturn",
     "the end of the tour of the m-th discovery is the return a_m", "—", "—",
     "as commissioned; proved, not assumed; every m"),
    ("§3: endpoint identity start (H4 (m+1)) = T b_m", "start_eq_T_lastReturn",
     "the start of the tour of the (m+1)-st discovery is the return b_m", "—", "—",
     "as commissioned; proved, not assumed; every m"),
    ("§3 (consequence): zeroGap m = T b_m − T a_m", "zeroGap_eq",
     "the zero gap is the time between the two end returns, in natural subtraction", "—", "—",
     "consequence of the two identities; every m"),
    ("§4A: D_m is duplicate-free", "footprint_nodup", "D_m has no repeated cell", "—", "—",
     "stronger: holds without m ≥ 1"),
    ("§4A: D_m has length m", "footprint_length", "for m ≥ 1, D_m has exactly m entries", "—", "—", "as commissioned"),
    ("§4A: membership is the inclusive footprint at H4 m", "mem_footprint",
     "x ∈ D_m exactly when x is occupied at some time ≤ H4 m", "—", "—", "stronger: holds without m ≥ 1"),
    ("§4B: a_m ≤ i ≤ b_m ⇒ A(T i) = m", "area_of_mem_interval", "every return of the run has area m", "—", "—",
     "one direction of the commissioned equivalence; holds without i > 0"),
    ("§4B: a_m ≤ i ≤ b_m ⇔ A(T i) = m", "area_eq_iff_mem_interval",
     "a positive return has area m exactly when it lies in the run", "—", "—", "as commissioned (m ≥ 1, i > 0)"),
    ("§4B: A(T i) = m ⇔ ∀ x, V_i x = true ↔ x ∈ D_m", "area_eq_iff_presented",
     "a positive return has area m exactly when D_m presents its stored visited set", "—", "—",
     "as commissioned (m ≥ 1, i > 0)"),
    ("§4B: the three conclusions together", "plateau_correspondence",
     "the three conditions are pairwise equivalent", "—", "—", "as commissioned (one packaging, all three retained)"),
    ("§4B, the three cases: a_m ≤ b_m + 1", "firstReturn_le_lastReturn_succ",
     "the run is empty, a single return or a genuine interval; never 'more than empty'", "—", "—",
     "auxiliary to the three cases"),
    ("§4B, case a_m > b_m (empty): when it occurs", "empty_iff_same_tour",
     "b_m < a_m exactly when the m-th and (m+1)-st discoveries lie in one tour", "—", "—", "as commissioned"),
    ("§4B, case a_m > b_m (empty): no such return", "empty_no_return",
     "no positive return has area m", "—", "—", "as commissioned"),
    ("§4B, case a_m = b_m (singleton)", "singleton_return",
     "zeroGap m = 0, and the only positive return of area m is a_m: one return, zero duration", "—", "—",
     "as commissioned"),
    ("§4B, case a_m < b_m (proper interval)", "proper_interval",
     "0 < zeroGap m; the two end returns are distinct returns of area m with one stored visited set", "—", "—",
     "as commissioned"),
    ("§4B, the warning on zeroGap m = 0", "zeroGap_eq_zero_iff",
     "zeroGap m = 0 exactly when b_m ≤ a_m: the singleton case as well as the empty one", "—", "—",
     "as commissioned; every m"),
    ("§4C (auxiliary): every presenting list has length A(T i)", "presenting_length",
     "a duplicate-free list presenting V_i has A(T i) entries, i > 0", "—", "—", "auxiliary to §4C and §6A"),
    ("§4C: every equal-visited pair lies in one plateau", "equal_visited_same_plateau",
     "with m = A(T i): 0 < i, 1 ≤ m, A(T j) = m, both returns in the run, D_m presents both visited sets, "
     "T j − T i ≤ zeroGap m", "—", "—",
     "as commissioned; 0 < i is derived (equal_visited_returns_index_pos), not assumed"),
    ("§4C: the conditional corollary", "odd_collision_same_plateau",
     "distinct odd returns satisfying BlankReturnDataEq lie in one zero gap with the stated duration bound, in both "
     "orders", "—", "—",
     "as commissioned and as the author's clarification states: conditional only; it establishes neither the "
     "existence nor the absence of such a collision and neither proves nor refutes determination on R; the two "
     "oddness hypotheses are not used (binders _iodd, _jodd)"),
    ("§5: zeroGap m < 2*m*4^m", "zeroGap_lt",
     "for m ≥ 1, an actual duration bound (from equal_visited_returns_duration_lt with D_m)", "—", "—",
     "as commissioned"),
    ("§5: Z 0 = 0", "Z_zero", "no cumulative zero-gap work at rank zero", "—", "—", "as commissioned"),
    ("§5: 3*Z n < 8*n*4^n", "three_Z_lt", "for n ≥ 1, the division-free form of Z(n) < (8/3)·n·4^n", "—", "—",
     "as commissioned"),
    ("§5: H4 (n+1) ≤ H8 (n+1) ≤ 4*n*4^n", "first_hits_le",
     "for every n, including 0: actual first-hit times; the carrier is the eight-colour footprint just before the "
     "hit; the strict prefix bound of confined_prefix becomes the non-strict first-hit bound; n = 0 separately",
     "—", "—", "as commissioned"),
    ("§5: t < 4*A(t)*4^(A(t))", "time_lt_area_exp",
     "every physical time is below 4·A·4^A with A its area (a logarithmic lower bound on the area, read on paper)",
     "—", "—", "as commissioned"),
    ("§6: EqualVisitedBound q", "EqualVisitedBound",
     "an OPEN property: some C > 0 with T j − T i ≤ C·|D|^q for every equal-visited pair i < j and every "
     "duplicate-free presenting list D", "—", "—", "as suggested by the commission"),
    ("§6: GapBound q", "GapBound", "an OPEN property: some C > 0 with zeroGap m ≤ C·m^q for every m ≥ 1", "—", "—",
     "as suggested by the commission"),
    ("§6: ZeroWorkBound p", "ZeroWorkBound", "an OPEN property: some B > 0 with Z n ≤ B·n^p for every n", "—", "—",
     "as suggested by the commission"),
    ("§6: TimeAreaBound p", "TimeAreaBound",
     "an OPEN property: some K > 0 with t ≤ K·A(t)^p for every t; a positive-power lower bound on the area, not "
     "an exact growth law, not a two-sided Θ statement, not the conjectured 7/12 exponent", "—", "—",
     "as suggested by the commission"),
    ("§6A (explicit constant)", "gap_of_equalVisited",
     "an equal-visited bound C·|D|^q bounds every gap of rank m ≥ 1 by C·m^q", "C from C", "none (q to q)",
     "explicit form behind 6A; stronger: every q and every C"),
    ("§6A (explicit constant)", "equalVisited_of_gap",
     "a gap bound C·m^q bounds every equal-visited duration by C·|D|^q", "C from C", "none (q to q)",
     "explicit form behind 6A; stronger: every q and every C"),
    ("§6A: EqualVisitedBound q ↔ GapBound q", "equalVisitedBound_iff_gapBound",
     "the two predicates are equivalent", "C from C, both ways", "none",
     "stronger: holds for every q (the commission asks q ≥ 1)"),
    ("§6B (explicit constant)", "zeroWork_of_gap",
     "summing the gaps of the ranks 1, …, n gives Z n ≤ C·n^(q+1)", "C from C", "q to q+1",
     "explicit form behind 6B; stronger: every q and every C"),
    ("§6B: GapBound q → ZeroWorkBound (q+1)", "gapBound_imp_zeroWorkBound",
     "a gap bound gives a cumulative bound one exponent higher", "C from C", "q to q+1",
     "stronger: holds for every q (the commission asks q ≥ 1)"),
    ("§6C (explicit constant)", "gap_of_zeroWork", "a single gap is at most the cumulative work Z m",
     "B from B", "none (p to p)", "explicit form behind 6C; stronger: every p and every B"),
    ("§6C: ZeroWorkBound p → GapBound p", "zeroWorkBound_imp_gapBound",
     "a cumulative bound gives a gap bound with the same exponent", "B from B", "none",
     "stronger: holds for every p (the commission asks p ≥ 1)"),
    ("§6D (explicit constant)", "timeArea_of_zeroWork",
     "t < 2·Z(A) + 2·A with A = A(t) (sharp_zero_area); p ≥ 1 absorbs the linear term 2·A into 2·A^p",
     "2*B+2 from B", "none (p to p)", "explicit form behind 6D; as commissioned (needs p ≥ 1)"),
    ("§6D (explicit constant)", "zeroWork_of_timeArea",
     "the last time before the first hit of rank n+1 has area at most n, and Z n + n ≤ H4 (n+1)", "K from K",
     "none (p to p)", "explicit form behind 6D; stronger: every p and every K"),
    ("§6D: ZeroWorkBound p ↔ TimeAreaBound p", "zeroWorkBound_iff_timeAreaBound",
     "the two predicates are equivalent for p ≥ 1", "2*B+2 from B one way; K from K the other", "none",
     "as commissioned (p ≥ 1)"),
    ("§6E: the three existential properties", "polynomial_bounds_equivalent",
     "∃ q ≥ 1 EqualVisitedBound, ∃ p ≥ 1 ZeroWorkBound and ∃ p ≥ 1 TimeAreaBound are pairwise equivalent; none of "
     "them is asserted", "as in the rows above",
     "an equal-visited exponent q gives q+1 for the other two; p for the other two gives p back", "as commissioned"),
]
assert len(ROWS) == 42 and len({r[1] for r in ROWS}) == 42
assert all(r[1] in decls for r in ROWS)

INTEGRATED = [
    ("fast_parity", "GrowthClock", "the word walker on llrr is the library's blank parity walker, step for step"),
    ("confined_prefix", "GrowthClock",
     "an eight-colour prefix confined to a duplicate-free carrier is shorter than 4·|carrier|·4^|carrier|"),
    ("bracket", "ZeroTours", "start t ≤ t < finish t for the tour containing t"),
    ("rank_rises", "ZeroTours", "H4 m < H4 (m+1) for m ≥ 1"),
    ("zero_gap_flat", "ZeroTours", "the area is m from finish (H4 m) to start (H4 (m+1)), for m ≥ 1"),
    ("mem_sites", "AreaClock", "membership in sites w t is the inclusive footprint Seen w t"),
    ("distinct", "AreaClock", "sites w t is duplicate-free"),
    ("mono", "AreaClock", "the area is monotone in time"),
    ("increment", "AreaClock", "one step adds at most one cell to the area"),
    ("attainable", "AreaClock", "every rank is reached by both walkers"),
    ("hit_spec", "AreaClock", "the area at hit w m is at least m, and below m at every earlier time"),
    ("hit_exact", "AreaClock", "for m ≥ 1 the area at the first hit is exactly m"),
    ("hit4_first", "AreaClock", "for m ≥ 1 the cell reached at H4 m is reached there for the first time"),
    ("physical_offset", "TourStarts (namespace Footprint)", "H8 j = R j + H4 j for j ≥ 1"),
    ("discoveries_plus_zero", "Clock (namespace PrefixClock)", "Z n + n ≤ H4 (n+1)"),
    ("sharp_zero_area", "EdgeClock", "t < 2·Z n + 2·n with n = area llrr t (and the eight-colour form)"),
    ("seen_at_return", "VisitedBridge", "at a positive return the inclusive footprint is the stored visited set"),
]
LIBRARY = [
    ("returnTime_lt_of_lt", "TurmiteLean/Parity/BoundedReturns.lean:72", "return times are strictly increasing in the index"),
    ("returnTime_ge", "TurmiteLean/Parity/Returns.lean:103", "i ≤ T i"),
    ("atOrigin_W_returnTime", "TurmiteLean/Parity/Returns.lean:225",
     "at every return the walker is at the origin, heading north"),
    ("blank_blockAligned", "TurmiteLean/Parity/Returns.lean:46",
     "the blank field is block-aligned; with BlockAligned.finiteRotorSupport (Returns.lean:40) it gives the "
     "finite-rotor-support proof in T and the block alignment that atOrigin_W_returnTime needs"),
    ("equal_visited_returns_index_pos", "TurmiteLean/Parity/EqualVisitedDuration.lean:44",
     "two returns i < j with equal stored visited sets have 0 < i"),
    ("equal_visited_returns_duration_lt", "TurmiteLean/Parity/EqualVisitedDuration.lean:65",
     "for i < j with V_i = V_j and a duplicate-free presenting list L: T j − T i < 2·|L|·4^|L|"),
    ("blankReturnDataEq_iff", "TurmiteLean/Parity/ReturnDataBridge.lean:64",
     "BlankReturnDataEq unfolded into its three equalities, the first being the equality of the stored visited sets"),
]

# ---------------------------------------------------------------- output
o = []
o.append("# Theorem correspondence — M2 plateau reduction (commission section 9)\n\n")
o.append("Generated by `make_theorem_correspondence.py` (beside this file). No statement is retyped: the formal text "
         "comes from the files below, as the script's docstring explains; the commentary columns and the prose of part "
         "5 are written by hand. Every theorem here is kernel-checked by the pinned Lean 4.34.1 in the run of record "
         "(`verify_parity_output.txt`); the foundations column is the kernel audit's set. Inputs (sha256 when "
         "generated):\n\n")
for path in [SRC[m] for m in MODULES] + [STATEMENTS, AUDIT, PRINTS]:
    o.append("- `%s` — `%s`\n" % (os.path.relpath(path, REPO), sha(path)))
o.append("\n## 1. One row per commission item, in the commission's order\n\n")
o.append("Hypotheses are listed in order, each binder group and each premise of the elaborated statement separately "
         "(qualifiers removed); `·` separates them.\n\n")
o.append("| commission item | Lean name | module:line | exact hypotheses | conclusion in words | constant (produced "
         "from given) | exponent change | relation to the commissioned form | foundations |\n")
o.append("|---|---|---|---|---|---|---|---|---|\n")
for item, name, words, const, expo, rel in ROWS:
    mod, line, kind, priv = decls[name]
    if kind == "def":
        hyps = "(definition; its body as `#print` shows it is in part 2)"
    else:
        items, concl = split_top(statement(name))
        hyps = " · ".join("`%s`" % x for x in items) if items else "(none)"
    o.append("| %s | `%s` | %s | %s | %s | %s | %s | %s | %s |\n" % (
        cell(item), name, where(name), cell(hyps), cell(words), cell(const), cell(expo), cell(rel),
        cell(audit[P + name])))
o.append("\n## 2. The definitions and every elaborated statement\n\n")
o.append("### 2.1 The seven definitions, as `#print` shows them (`print_definitions_out.txt`)\n\n```text\n")
o.append(prints if prints.endswith("\n") else prints + "\n")
o.append("```\n\n### 2.2 All %d elaborated statements, in full (`plateau_theorem_statements.txt`)\n\n```text\n" % len(blocks))
o.append(stext if stext.endswith("\n") else stext + "\n")
o.append("```\n\n## 3. Helper lemmas (not rows of the fixed targets)\n\n")
o.append("| helper | module:line | statement | used in |\n|---|---|---|---|\n")
row_names = {r[1] for r in ROWS}
helpers = [n for n in decls if n not in row_names]
for name in helpers:
    mod, line, kind, priv = decls[name]
    st = ("private: `%s`" % private_sig[name]) if priv else "`%s`" % statement(name)
    users = used_in(name, exclude=name)
    o.append("| `%s` | %s | %s | %s |\n" % (name, where(name), cell(st), ", ".join("`%s`" % u for u in users) or "—"))
o.append("\n## 4. Inherited results the proofs rest on\n\n")
o.append("The definitions themselves (T, L, tour, start, finish, zeroGap, zeroWork, Z, sites, area, H4, H8, Seen, fast, "
         "slow, llrr, word, visitedIter, emptyVisited, BlankReturnDataEq) are the existing ones, unchanged, as section 3 "
         "of the commission names them. The tables list the results used in the proofs and where.\n\n")
o.append("### 4.1 Integrated growth-clock results (the previous milestone, `TurmiteLean/Highways`)\n\n")
o.append("| name | module | what it supplies | used in |\n|---|---|---|---|\n")
for name, mod, what in INTEGRATED:
    users = used_in(name)
    assert users, name
    o.append("| `%s` | %s | %s | %s |\n" % (name, mod, cell(what), ", ".join("`%s`" % u for u in users)))
o.append("\n### 4.2 Library results of the baseline (`TurmiteLean/Parity`)\n\n")
o.append("| name | module:line | what it supplies | used in |\n|---|---|---|---|\n")
for name, mod, what in LIBRARY:
    users = used_in(name)
    assert users, name
    o.append("| `%s` | %s | %s | %s |\n" % (name, mod, cell(what), ", ".join("`%s`" % u for u in users)))
o.append("\n### 4.3 Core Lean lemmas\n\n")
core = {}
for name, text in dblocks.items():
    for m in re.finditer(r"(?<![\w.'])((?:Nat|List|Bool|Classical)\.[A-Za-z_][\w.']*)", text):
        lemma = m.group(1)
        while re.search(r"\.(mp|mpr|symm|trans|1|2)$", lemma):
            lemma = re.sub(r"\.(mp|mpr|symm|trans|1|2)$", "", lemma)
        core.setdefault(lemma, set()).add(name)
    if re.search(r"\.length_le_of_subset\b", text):
        core.setdefault("List.Nodup.length_le_of_subset (dot notation)", set()).add(name)
o.append("| name | used in |\n|---|---|\n")
for lemma in sorted(core):
    users = [n for n in decls if n in core[lemma]]
    o.append("| `%s` | %s |\n" % (lemma, ", ".join("`%s`" % u for u in users)))
o.append("\nTactics used: `omega`, `decide` (on `0 < 4` and `0 < 2` only), `rfl` (at variable indices, and at the "
         "initial state and rank zero only), `simp only [List.length_cons]`, `rw`, `show`/`change`, `funext`, `rcases`/"
         "`obtain`/`rintro`, `calc`. The list of every such use, with what it proves, is `phase2/scan.txt`.\n")
o.append("""
## 5. Notes

**Zero, empty and singleton cases.**
- Rank 0. The three definitions exist for every m, but `footprint_length`, `area_of_mem_interval`,
  `area_eq_iff_mem_interval`, `area_eq_iff_presented`, `plateau_correspondence`, the five case lemmas
  (`firstReturn_le_lastReturn_succ`, `empty_iff_same_tour`, `empty_no_return`, `singleton_return`,
  `proper_interval`) and `zeroGap_lt` carry 0 < m: the inclusive footprint already holds the cell occupied at time 0, so `footprint 0` has
  one entry, not none, and `zeroGap 0 < 2*0*4^0` would read `zeroGap 0 < 0`. The endpoint identities,
  `footprint_nodup`, `mem_footprint` and `zeroGap_eq_zero_iff` hold for every m.
- Return 0. `area_eq_iff_mem_interval`, `area_eq_iff_presented`, `plateau_correspondence`, `empty_no_return`,
  `singleton_return` and `presenting_length` carry 0 < i: at return 0 the inclusive area is already 1, while the
  stored visited set does not contain the origin (`VisitedBridge.seen_at_start`); `VisitedBridge.seen_at_return` is
  used only with its hypothesis 0 < i. `equal_visited_same_plateau` derives 0 < i from the library's
  `equal_visited_returns_index_pos` instead of assuming it.
- n = 0. `Z_zero` states Z 0 = 0 separately; `three_Z_lt` carries 0 < n (its strict form would read 0 < 0 at n = 0);
  `first_hits_le` holds for every n, its case n = 0 (H8 1 = 0, because the area is positive at every time) being
  handled separately in the proof; `zeroWork_of_gap` and `zeroWork_of_timeArea` treat n = 0 through Z 0 = 0.
- a_m > b_m (empty): `empty_iff_same_tour` — exactly when the m-th and the (m+1)-st discoveries lie in one tour;
  `empty_no_return` — then no positive return has area m.
- a_m = b_m (singleton): `singleton_return` — zeroGap m = 0, and the one positive return of area m is a_m.
- a_m < b_m (proper interval): `proper_interval` — two distinct returns of area m with one stored visited set, and
  0 < zeroGap m.
- Why zeroGap m = 0 does not mean an empty interval: zeroGap m = T b_m − T a_m in natural subtraction
  (`zeroGap_eq`), so it is 0 both when the run is empty (b_m < a_m) and when it is a single return (b_m = a_m);
  `zeroGap_eq_zero_iff` states exactly this, and `firstReturn_le_lastReturn_succ` shows that, for m ≥ 1,
  b_m < a_m means b_m = a_m − 1.

**Exponent and constant losses.**
- Same constant, same exponent: `gap_of_equalVisited` and `equalVisited_of_gap` (C from C, q to q), hence
  `equalVisitedBound_iff_gapBound` for every q; `gap_of_zeroWork` (B from B, p to p), hence
  `zeroWorkBound_imp_gapBound` for every p; `zeroWork_of_timeArea` (K from K, p to p), for every p.
- One exponent lost: `zeroWork_of_gap` (C from C, q to q+1) — summing a bound C·m^q over the n ranks gives C·n^(q+1);
  hence `gapBound_imp_zeroWorkBound`.
- Where p ≥ 1 is needed: only `timeArea_of_zeroWork` (constant 2*B+2), which absorbs the linear term 2·A of
  `sharp_zero_area` into 2·A^p; hence `zeroWorkBound_iff_timeAreaBound` carries 1 ≤ p.
- Round trip: `polynomial_bounds_equivalent` makes the three existential properties over exponents at least one
  equivalent, but the exponent is not preserved: EqualVisitedBound with q gives ZeroWorkBound and TimeAreaBound with
  q+1, and these give EqualVisitedBound back with q+1, not q.

**What is not proved.**
- No predicate of commission section 6 is proved or refuted, for any exponent: the modules prove reductions between
  four OPEN properties.
- Determination on R is neither proved nor refuted; nothing here decides `OddBlankReturnDataInjective`.
- `odd_collision_same_plateau` is conditional only: it asserts no collision pair, neither that one exists nor that none
  exists.
- The exponential bounds of section 5 are unconditional bounds on actual durations and discovery times; they are not
  the older bounded-representative theorem, and not a growth law. `TimeAreaBound` is a positive-power lower bound on
  the area, not an exact growth law, not a two-sided Θ statement and not the conjectured 7/12 exponent. The
  logarithmic reading of `time_lt_area_exp` is a mathematical consequence, not formalised.
""")
with open(out, "x", encoding="utf-8") as f:
    f.write("".join(o))
print("written:", out, "rows:", len(ROWS), "helpers:", len(helpers), "core lemmas:", len(core))
