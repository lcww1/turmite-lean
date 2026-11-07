"""Textual correspondence checks of the m6-finite-projection statements (reads repository files only).

All paths are relative to ONE root, the environment variable CORRESPONDENCE_ROOT (default: the repository), so a
negative control can run this same script on a scratch copy of the data. As in
docs/m6_reflection_changes_evidence/statement_correspondence_check.py, the script returns a nonzero exit status
when any check fails: it ends with sys.exit(0 if ok else 1).

1. Appendix C of docs/m6_finite_reduction_audit_report.md: the statements this milestone owns (Λ, L0, L1, L2, L2b,
   L3, L6, L6b, L8, L9) are extracted from the report's fenced block and compared with the sources: each is,
   whitespace normalised, exactly the type of the corresponding theorem (for Λ: the binders and the body of the
   definition blankLabelSet).
2. The printed statements (docs/m6_finite_projection_evidence/theorem_statements.txt; whitespace normalised, the
   qualifying prefixes "TurmiteLean.Parity." and "TurmiteLean." dropped; the printer elides the proof
   blank_blockAligned.finiteRotorSupport as ⋯): each owned statement equals its expected printed form exactly, agrees
   with its Appendix C text after a canonicalisation that ignores only parentheses, binder annotations and the
   elided proof, and contains the commission's conclusions literally (L8's bound, index parity, the two full-field
   equalities and the labels at every half-edge; L9's bounded right-hand side; L6's five conclusions; L6b's
   defaults), together with the supporting statements of items 2–5.
3. Hypothesis discipline: L8 and L9 take no index bound, no fuel, no presentation order and no equality test — the
   only list is L with its membership characterisation; L9 has no authenticity hypothesis (no index binder i, no
   RealisesArcs R blank i); Λ has exactly the five conjuncts of the audit; the bound on running projected states
   and the actual-walk injectivity assume no cross-consistency, encoding, cardinality, commutation or pigeonhole.
4. The bound expression is m * 2 ^ (7 * m + 2) everywhere (printed statements and sources; no weaker exponent).
5. No new module mentions traceDX, Query, ParityRequest or another operational evaluator; nothing is #eval'ed.
6. Sources: the derivations named by the commission (the walk's actual path for L2, visitedLookup_correct_arcs for
   L2b, cross-consistency in the code injectivity, before_departure for the equality outside D in L8, the transport
   of the complete projection, observeArcs_eq_stageRecord for the record), and the scope sentences of the headers."""
import os, re, sys
from pathlib import Path
root = Path(os.environ.get('CORRESPONDENCE_ROOT', '/Users/liamwelsh/Claude/turmite-lean'))
modules = ('VisitedSet', 'FiniteProjection', 'BoundedReturns', 'BoundedLabels')
mods = {m: (root/f'TurmiteLean/Parity/{m}.lean').read_text(encoding='utf-8') for m in modules}
src = '\n'.join(mods.values())
norm = lambda t: re.sub(r'\s+', ' ', t).strip()
strip = lambda t: t.replace('TurmiteLean.Parity.', '').replace('TurmiteLean.', '')
ok = True
def report(label, cond):
    global ok
    print(f'{"PASS" if cond else "FAIL"}  {label}')
    ok &= bool(cond)
def blocks(path):
    out = {}; cur = None
    for line in path.read_text(encoding='utf-8').splitlines():
        m = re.match(r'^@?TurmiteLean\.Parity\.(\S+) :(.*)$', line)
        if m and not line.startswith(' '):
            cur = m.group(1); out[cur] = [m.group(2)]
        else:
            out[cur].append(line)
    return {k: norm(' '.join(v)) for k, v in out.items()}
P = blocks(root/'docs/m6_finite_projection_evidence/theorem_statements.txt')
PS = {k: strip(v) for k, v in P.items()}
def signature_in(text, name, keyword='theorem'):
    m = re.search(r'(?m)^' + keyword + r' ' + re.escape(name) + r'(?=[\s(\[{:])', text)
    assert m, name
    i = m.end(); depth = 0; j = i
    while True:
        ch = text[j]
        if ch in '([{⟨': depth += 1
        elif ch in ')]}⟩': depth -= 1
        elif depth == 0 and text.startswith(':=', j): return norm(text[i:j]), j
        j += 1
def signature(name, keyword='theorem'):
    return signature_in(src, name, keyword)[0]
def body(name, keyword='theorem'):
    """The source text from the declaration's := to the next blank line."""
    _, j = signature_in(src, name, keyword)
    rest = src[j:]
    end = re.search(r'\n\n', rest)
    return norm(rest[:end.start()] if end else rest)
def docstring(name, keyword='theorem'):
    m = re.search(r'/--((?:(?!-/).)*)-/\n' + keyword + r' ' + re.escape(name) + r'(?=[\s(\[{:])', src, re.S)
    return norm(m.group(1)) if m else ''
def top_split(t, sep):
    """Split t at the top-level (depth 0) occurrences of sep."""
    parts = []; depth = 0; start = 0; i = 0
    while i < len(t):
        ch = t[i]
        if ch in '([{⟨': depth += 1
        elif ch in ')]}⟩': depth -= 1
        elif depth == 0 and t.startswith(sep, i):
            parts.append(t[start:i].strip()); i += len(sep); start = i; continue
        i += 1
    parts.append(t[start:].strip())
    return parts
def canon(t):
    """Ignore parentheses, binder annotations and the printer's elision of the support proof; nothing else."""
    t = t.replace('blank_blockAligned.finiteRotorSupport', '⋯')
    t = re.sub(r"∃ ([\w'₀]+) : [^,]+,", r'∃ \1,', t)
    t = re.sub(r"∃ ([\w'₀]+), ∃ ([\w'₀]+),", r'∃ \1 \2,', t)
    t = re.sub(r"∀ ([\w'₀]+) : ([^,(]+),", r'∀ (\1 : \2),', t)
    t = re.sub(r'\{\s*(\w) : Cell // ', r'{\1 // ', t).replace('{ ', '{').replace(' }', '}')
    t = t.replace('¬ ', '¬').replace('(', ' ').replace(')', ' ')
    return norm(t)
# ---------------------------------------------------------------------------------------------------------------
print('1. Appendix C of the finite-reduction audit, literally in the sources:')
rep = (root/'docs/m6_finite_reduction_audit_report.md').read_text(encoding='utf-8')
block = rep.split('## Appendix C.', 1)[1].split('```lean', 1)[1].split('```', 1)[0]
parts = re.split(r"/- \((Λ|L\d+b?'*)\)[^\n]*?-/\n", block)
appc = {}
for k in range(1, len(parts), 2):
    b = parts[k + 1].replace('open TurmiteLean TurmiteLean.Parity in\n', '').strip()
    assert b.startswith('#check '), parts[k]
    appc[parts[k]] = norm(b[len('#check '):])
owned = {'L0': 'blankLabelSet_nonempty', 'L1': 'unvisited_symbols_start', 'L2': 'visited_closure',
         'L2b': 'visitedLookup_closure', 'L3': 'visited_mono', 'L6': 'projection_step', 'L6b': 'before_departure',
         'L8': 'bounded_representative', 'L9': 'bounded_labels_iff'}
report(f'Appendix C statements found: {sorted(appc)} (owned here: Λ, ' + ', '.join(owned) + ')',
       all(k in appc for k in ['Λ', *owned]))
for lab, name in owned.items():
    a = appc[lab]
    a = a[1:-1].strip() if a.startswith('(') and a.endswith(')') else a
    s = signature(name)
    s = s[1:].strip() if s.startswith(':') else 'BINDERS BEFORE THE COLON: ' + s
    report(f'{lab} = {name}: the theorem type is the Appendix C text, literally', s == a)
lam = appc['Λ']
mm = re.match(r'fun (.*?) => (.*)$', lam)
dsig, _ = signature_in(src, 'blankLabelSet', 'def')
dbin, dtype = dsig.rsplit(' : Prop', 1)[0], dsig.rsplit(' : Prop', 1)[1:]
dbody = body('blankLabelSet', 'def')[len(':='):].strip()
report('Λ = blankLabelSet: the binders are the Appendix C binders, literally', mm and dbin == mm.group(1))
report('Λ = blankLabelSet: the body is the Appendix C body, literally (the five conjuncts)', mm and dbody == mm.group(2))
# ---------------------------------------------------------------------------------------------------------------
print('2. the printed statements of the verifier run:')
L8P = ("∀ (j : Nat) (L : List Cell), (∀ (x : Cell), (W blank (returnTime blank ⋯ j)).visited x = true ↔ x ∈ L) → "
       "∃ j', returnTime blank ⋯ j' < L.length * 2 ^ (7 * L.length + 2) + 1 ∧ j' % 2 = j % 2 ∧ "
       "(W blank (returnTime blank ⋯ j')).symbols = (W blank (returnTime blank ⋯ j)).symbols ∧ "
       "(W blank (returnTime blank ⋯ j')).visited = (W blank (returnTime blank ⋯ j)).visited ∧ "
       "∀ (p : LatticeHalfEdge), historyParity blank blank_blockAligned j' p = historyParity blank blank_blockAligned j p")
LAMC = ("j % 2 = 1 ∧ RealisesArcs R blank j ∧ RotorOracleCorrect blank blank_blockAligned j R o ∧ "
        "VisOracleCorrect blank blank_blockAligned j R.erase ov ∧ historyParity blank blank_blockAligned j e = v")
ORC = "(o : { c // ¬R.Material c } → Rotor) (ov : { u // ¬R.erase.NDom u } → Bool) (e : LatticeHalfEdge)"
L9P = (f"∀ (R : StoredArcState) {ORC} (L : List Cell), (∀ (x : Cell), visitedLookup R.erase ov x = true ↔ x ∈ L) → "
       f"∀ (v : Parity), (∃ j, {LAMC}) ↔ ∃ j, returnTime blank ⋯ j < L.length * 2 ^ (7 * L.length + 2) + 1 ∧ {LAMC}")
L6P = ("∀ (D : Cell → Prop) (w w' : WalkerState), D w.cell → w.cell = w'.cell → w.heading = w'.heading → "
       "(∀ (x : Cell), D x → w.symbols x = w'.symbols x) → (∀ (x : Cell), D x → w.visited x = w'.visited x) → "
       "(∀ (p : LatticeHalfEdge), D p.cell ∨ D (cross p).cell → w.counters p % 2 = w'.counters p % 2) → "
       "(step w).cell = (step w').cell ∧ (step w).heading = (step w').heading ∧ "
       "(∀ (x : Cell), D x → (step w).symbols x = (step w').symbols x) ∧ "
       "(∀ (x : Cell), D x → (step w).visited x = (step w').visited x) ∧ "
       "∀ (p : LatticeHalfEdge), D p.cell ∨ D (cross p).cell → (step w).counters p % 2 = (step w').counters p % 2")
L6bP = ("∀ (σ₀ : SymbolField) (n : Nat) (D : Cell → Prop), (∀ (k : Nat), k < n → D (W σ₀ k).cell) → "
        "(∀ (x : Cell), ¬D x → (W σ₀ n).visited x = false ∧ (W σ₀ n).symbols x = σ₀ x) ∧ "
        "∀ (p : LatticeHalfEdge), ¬D p.cell → ¬D (cross p).cell → (W σ₀ n).counters p = 0")
exact = {
    'blankLabelSet': f"(R : StoredArcState) → ({{ c // ¬R.Material c }} → Rotor) → ({{ u // ¬R.erase.NDom u }} → Bool) → LatticeHalfEdge → Parity → Prop",
    'blankLabelSet_iff': f"∀ (R : StoredArcState) {ORC} (v : Parity), blankLabelSet R o ov e v ↔ ∃ j, {LAMC}",
    'blankLabelSet_nonempty': (f"∀ (i : Nat) (R : StoredArcState) {ORC}, i % 2 = 1 → RealisesArcs R blank i → "
        "RotorOracleCorrect blank blank_blockAligned i R o → VisOracleCorrect blank blank_blockAligned i R.erase ov → "
        f"∃ v j, {LAMC}"),
    'unvisited_symbols_start': "∀ (σ₀ : SymbolField) (n : Nat) (x : Cell), (W σ₀ n).visited x = false → (W σ₀ n).symbols x = σ₀ x",
    'visited_closure': ("∀ (σ₀ : SymbolField) (n : Nat) (E : Cell → Prop), E (0, 0) → (∀ (x : Cell) (s : Side), E x → "
        "(W σ₀ n).visited (neighbour x s) = true → E (neighbour x s)) → ∀ (x : Cell), (W σ₀ n).visited x = true → E x"),
    'visitedLookup_closure': ("∀ (i : Nat) (R : StoredArcState) (ov : { u // ¬R.erase.NDom u } → Bool) (E : Cell → Prop), "
        "RealisesArcs R blank i → VisOracleCorrect blank blank_blockAligned i R.erase ov → E (0, 0) → "
        "(∀ (x : Cell), E x → visitedLookup R.erase ov x = true) → (∀ (x : Cell) (s : Side), E x → "
        "visitedLookup R.erase ov (neighbour x s) = true → E (neighbour x s)) → ∀ (x : Cell), "
        "visitedLookup R.erase ov x = true ↔ E x"),
    'visited_mono': "∀ (σ₀ : SymbolField) (n m : Nat) (x : Cell), (W σ₀ n).visited x = true → (W σ₀ (n + m)).visited x = true",
    'projection_step': L6P, 'before_departure': L6bP, 'bounded_representative': L8P, 'bounded_labels_iff': L9P,
}
for n, e in exact.items():
    report(f'{n}: the printed statement, exactly', PS.get(n) == e)
for lab, name in owned.items():
    a = appc[lab]
    a = a[1:-1].strip() if a.startswith('(') and a.endswith(')') else a
    report(f'{lab} = {name}: printed statement and Appendix C text agree up to parentheses, binder annotations and ⋯',
           canon(PS[name]) == canon(a))
lams = canon(re.match(r'fun (.*?) => (.*)$', appc['Λ']).group(2))
report('Λ: the printed unfolding blankLabelSet_iff agrees with the Appendix C body (same canonicalisation)',
       canon(PS['blankLabelSet_iff'].split(' ↔ ', 1)[1]) == lams)
lits = [
    ('bounded_representative', 'L8: the bound', "returnTime blank ⋯ j' < L.length * 2 ^ (7 * L.length + 2) + 1"),
    ('bounded_representative', 'L8: the same index parity', "j' % 2 = j % 2"),
    ('bounded_representative', 'L8: the full symbol field', "(W blank (returnTime blank ⋯ j')).symbols = (W blank (returnTime blank ⋯ j)).symbols"),
    ('bounded_representative', 'L8: the full visited set', "(W blank (returnTime blank ⋯ j')).visited = (W blank (returnTime blank ⋯ j)).visited"),
    ('bounded_representative', 'L8: the crossing parity at every half-edge',
     "∀ (p : LatticeHalfEdge), historyParity blank blank_blockAligned j' p = historyParity blank blank_blockAligned j p"),
    ('bounded_labels_iff', 'L9: the bounded right-hand side',
     f"↔ ∃ j, returnTime blank ⋯ j < L.length * 2 ^ (7 * L.length + 2) + 1 ∧ {LAMC}"),
    ('projection_step', 'L6: next cell', '(step w).cell = (step w\').cell'),
    ('projection_step', 'L6: next heading', '(step w).heading = (step w\').heading'),
    ('projection_step', 'L6: symbols on D', "(∀ (x : Cell), D x → (step w).symbols x = (step w').symbols x)"),
    ('projection_step', 'L6: visited on D', "(∀ (x : Cell), D x → (step w).visited x = (step w').visited x)"),
    ('projection_step', 'L6: parity on every edge incident to D',
     "∀ (p : LatticeHalfEdge), D p.cell ∨ D (cross p).cell → (step w).counters p % 2 = (step w').counters p % 2"),
    ('before_departure', 'L6b: unvisited and the start symbol outside D', "(∀ (x : Cell), ¬D x → (W σ₀ n).visited x = false ∧ (W σ₀ n).symbols x = σ₀ x)"),
    ('before_departure', 'L6b: zero count on edges not incident to D', "∀ (p : LatticeHalfEdge), ¬D p.cell → ¬D (cross p).cell → (W σ₀ n).counters p = 0"),
    ('W_succ_visited', 'item 2: the cell being LEFT is marked', "(W σ₀ (n + 1)).visited x = true ↔ (W σ₀ n).visited x = true ∨ x = (W σ₀ n).cell"),
    ('arrival_not_marked', 'item 2: arriving does not mark', "(W σ₀ (n + 1)).visited (W σ₀ (n + 1)).cell = (W σ₀ n).visited (W σ₀ (n + 1)).cell"),
    ('visited_finite', 'item 2: a finite presentation at each time', "∃ L, L.length = n ∧ ∀ (x : Cell), (W σ₀ n).visited x = true ↔ x ∈ L"),
    ('visited_iff_mem_occupied', 'item 2: the explicit presentation', "x ∈ List.map (fun k => (W σ₀ k).cell) (List.range n)"),
    ('origin_visited_returnTime', 'item 2: the origin at positive returns', "1 ≤ i → (W σ₀ (returnTime σ₀ hs i)).visited (0, 0) = true"),
    ('projBits_length', 'item 3: exactly 7m + 2 bits', "(projBits L w).length = 7 * L.length + 2"),
    ('projCode_lt', 'item 3: the code bound', "w.cell ∈ L → projCode L w < L.length * 2 ^ (7 * L.length + 2)"),
    ('projCode_injective', 'item 3: code injectivity, the representatives identified by cross-consistency',
     "projCode L w = projCode L w' → CrossConsistent w.counters → CrossConsistent w'.counters → ProjEq (fun x => x ∈ L) w w'"),
    ('projectedStateBound_eq', 'item 3: S(m) = m · 2^(7m + 2)', "projectedStateBound m = m * 2 ^ (7 * m + 2)"),
    ('incident_edges_bound', 'item 3: at most 4 · |D| incident physical edges',
     "∃ es, es.length = 4 * L.length ∧ ∀ (p : LatticeHalfEdge), p.cell ∈ L ∨ (cross p).cell ∈ L → p ∈ es ∨ cross p ∈ es"),
    ('projEq_exit', 'item 3: the exit, explicitly', "(step w).cell = (step w').cell ∧ (D (step w).cell ↔ D (step w').cell)"),
    ('running_projection_repeats', 'item 3: the bound on running projected states',
     "∃ a b, a < b ∧ b ≤ L.length * 2 ^ (7 * L.length + 2) ∧ ProjEq (fun x => x ∈ L) (W σ₀ a) (W σ₀ b)"),
    ('projectedStateBound_nodup_le', 'item 4: duplicates are conservative',
     "L'.Nodup → (∀ (x : Cell), x ∈ L' ↔ x ∈ L) → L'.length ≤ L.length ∧ projectedStateBound L'.length ≤ projectedStateBound L.length"),
    ('atOrigin_iff_returnTime', 'item 4: origin encounters are exactly the return times', "AtOrigin (W σ₀ n) ↔ ∃ i, n = returnTime σ₀ ⋯ i"),
    ('odd_return_iff', 'item 4: odd returns from the axis bit, no phase bit, no index',
     "AtOrigin (W σ₀ n) → ((W σ₀ n).counters axisEdge % 2 = 1 ↔ ∃ i, i % 2 = 1 ∧ n = returnTime σ₀ ⋯ i)"),
    ('departure_excludes_returns', 'item 4: departure excludes every later return with visited set D (pending arrival included)',
     "¬D (W σ₀ n).cell → ∀ (i : Nat), n ≤ returnTime σ₀ ⋯ i → 0 < returnTime σ₀ ⋯ i → ¬∀ (x : Cell), (W σ₀ (returnTime σ₀ ⋯ i)).visited x = true ↔ D x"),
    ('pending_arrival_excluded', 'item 4: the pending arrival', "0 < n → ¬(AtOrigin (W σ₀ n) ∧ ∀ (x : Cell), (W σ₀ n).visited x = true ↔ D x)"),
    ('zero_return', 'item 4: the zero return', "returnTime σ₀ hs 0 = 0 ∧ (W σ₀ (returnTime σ₀ hs 0)).visited = emptyVisited ∧ AtOrigin (W σ₀ (returnTime σ₀ hs 0))"),
    ('presentation_nil_iff', 'item 4: the empty list presents exactly the zero return', "(L = [] ↔ j = 0)"),
    ('zero_return_bound', 'item 4: the zero return within the empty-list bound', "returnTime σ₀ hs 0 < [].length * 2 ^ (7 * [].length + 2) + 1"),
    ('observeArcs_eq_of_returns', 'item 5: the entire record transported', "→ observeArcs σ₀ i' = observeArcs σ₀ i"),
    ('observeArcs_transport_fields', 'item 5: both timestamps', "lapIter i' σ₀ = lapIter i σ₀ ∧ lapIter (i' + 1) σ₀ = lapIter (i + 1) σ₀"),
    ('observeArcs_transport_fields', 'item 5: N on its dependent domain',
     "(∀ (x : Cell) (hx : (observeArcs σ₀ i').erase.NDom x) (hx' : (observeArcs σ₀ i).erase.NDom x), (observeArcs σ₀ i').N ⟨x, hx⟩ = (observeArcs σ₀ i).N ⟨x, hx'⟩)"),
    ('observeArcs_transport_fields', 'item 5: π on its dependent domain',
     "∀ (x : Cell) (hx : (observeArcs σ₀ i').erase.PiDom x) (hx' : (observeArcs σ₀ i).erase.PiDom x), (observeArcs σ₀ i').π ⟨x, hx⟩ = (observeArcs σ₀ i).π ⟨x, hx'⟩"),
    ('rotorOracleCorrect_transport', 'item 5: the rotor oracle on R\'s own domain',
     "(o : { c // ¬R.Material c } → Rotor), (W σ₀ (returnTime σ₀ ⋯ i')).symbols = (W σ₀ (returnTime σ₀ ⋯ i)).symbols → RotorOracleCorrect σ₀ hb i R o → RotorOracleCorrect σ₀ hb i' R o"),
    ('visOracleCorrect_transport', 'item 5: the visitedness oracle on R\'s own domain',
     "(ov : { u // ¬R.erase.NDom u } → Bool), (W σ₀ (returnTime σ₀ ⋯ i')).visited = (W σ₀ (returnTime σ₀ ⋯ i)).visited → VisOracleCorrect σ₀ hb i R.erase ov → VisOracleCorrect σ₀ hb i' R.erase ov"),
    ('blankLabelSet_own', 'item 5: L0, definition form', "blankLabelSet R o ov e (historyParity blank blank_blockAligned i e)"),
    ('blankLabelSet_iff_bounded', 'item 5: L9, definition form',
     f"blankLabelSet R o ov e v ↔ ∃ j, returnTime blank ⋯ j < projectedStateBound L.length + 1 ∧ {LAMC}"),
]
for n, label, lit in lits:
    report(f'{n}: {label}: "{lit}"', n in PS and lit in PS[n])
# ---------------------------------------------------------------------------------------------------------------
print('3. hypothesis discipline:')
hyp8 = PS['bounded_representative'].split(" ∃ j',", 1)[0]
report(f'L8 takes exactly the binders j, L and the membership characterisation of L: "{hyp8}"',
       hyp8 == "∀ (j : Nat) (L : List Cell), (∀ (x : Cell), (W blank (returnTime blank ⋯ j)).visited x = true ↔ x ∈ L) →")
hyp9 = PS['bounded_labels_iff'].split(' ∀ (v : Parity),', 1)[0]
report(f'L9 takes exactly R, o, ov, e, L and the membership characterisation of L: "{hyp9}"',
       hyp9 == f"∀ (R : StoredArcState) {ORC} (L : List Cell), (∀ (x : Cell), visitedLookup R.erase ov x = true ↔ x ∈ L) →")
for n in ('bounded_representative', 'bounded_labels_iff'):
    h = hyp8 if n == 'bounded_representative' else hyp9
    report(f'{n}: no index or time bound, fuel, order, duplicate-freeness or equality test among the hypotheses',
           not re.search(r'fuel|Fuel|Nodup|DecidableEq|BEq|idxOf|≤|<|Sorted|Pairwise|Decidable', h))
report('L8: the only return time among its hypotheses is the one inside the membership characterisation',
       re.findall(r'returnTime[^)]*\)', hyp8) == ['returnTime blank ⋯ j)'])
report('L9: no authenticity hypothesis (no index binder i, no RealisesArcs/oracle-correctness hypothesis before the iff)',
       not re.search(r'\(i : Nat\)|RealisesArcs|OracleCorrect', hyp9))
report('L8, L9: no binder before the colon in the sources (the statement is the whole type)',
       signature('bounded_representative').startswith(':') and signature('bounded_labels_iff').startswith(':'))
conj = top_split(PS['blankLabelSet_iff'].split(' ↔ ∃ j, ', 1)[1], ' ∧ ')
report(f'Λ has exactly the five conjuncts of the audit: {conj}', conj == top_split(LAMC, ' ∧ '))
lhs9, rhs9 = PS['bounded_labels_iff'].split(' ∀ (v : Parity), ', 1)[1].split(' ↔ ∃ j, ', 1)
report('L9: the left-hand side is Λ itself (the same five conjuncts)', lhs9 == f'(∃ j, {LAMC})')
report('L9: the right-hand side adds exactly the bound to the five conjuncts',
       top_split(rhs9, ' ∧ ') == ['returnTime blank ⋯ j < L.length * 2 ^ (7 * L.length + 2) + 1'] + top_split(LAMC, ' ∧ '))
hrun = PS['running_projection_repeats'].split(' ∃ a b,', 1)[0]
report(f'the bound on running projected states assumes only that the head stays in L: "{hrun}"',
       hrun == '∀ (σ₀ : SymbolField) (L : List Cell), (∀ (k : Nat), k ≤ L.length * 2 ^ (7 * L.length + 2) → (W σ₀ k).cell ∈ L) →')
report('the actual-walk code injectivity takes no cross-consistency hypothesis',
       'CrossConsistent' not in PS['projCode_injective_W'])
hlpt = PS['least_projection_time'].split(' ∃ n₀,', 1)[0]
report(f'the transport of the complete projection assumes only that the head stays in L before T: "{hlpt}"',
       hlpt == '∀ (σ₀ : SymbolField) (L : List Cell) (T : Nat), (∀ (k : Nat), k < T → (W σ₀ k).cell ∈ L) →')
report('L2 and L2b take no list (no supplied visited-set presentation)',
       'List' not in PS['visited_closure'] and 'List' not in PS['visitedLookup_closure'])
# ---------------------------------------------------------------------------------------------------------------
print('4. the bound expression:')
newnames = [n for n in PS if re.search(r'(?m)^(theorem|def) ' + re.escape(n) + r'(?=[\s(\[{:])', src)]
pw = []
for n in newnames:
    for m in re.finditer(r'2 \^ \(', PS[n]):
        pw.append((n, PS[n][max(0, m.start() - 16):m.end() + 22]))
good = [x for x in pw if re.search(r'(L\.length|m|\[\]\.length) \* 2 \^ \(7 \* (L\.length|m|\[\]\.length) \+ 2\)', x[1])]
same_var = all(re.search(r'(\S+) \* 2 \^ \(7 \* \1 \+ 2\)', x[1]) for x in pw)
report(f'every power of 2 in the printed new statements is X * 2 ^ (7 * X + 2) ({len(pw)} occurrences in {len({x[0] for x in pw})} statements)',
       pw and len(good) == len(pw) and same_var)
def exponents(t):
    out = []
    for m in re.finditer(r'2 \^ \(', t):
        i = m.end(); depth = 1; j = i
        while depth:
            depth += {'(': 1, ')': -1}.get(t[j], 0); j += 1
        out.append(norm(t[i:j - 1]))
    return out
spw = exponents(src)
report(f'every parenthesised power of 2 in the sources (code and prose) has the exponent 7 · m + 2 ({len(spw)} occurrences: {sorted(set(spw))})',
       spw and all(re.fullmatch(r'7 ?[*·]? ?.+ \+ 2', e) and not re.fullmatch(r'7 ?[*·]? ?.+ \+ [013-9]\d*', e) for e in spw))
dbody_b = body('projectedStateBound', 'def')
report(f'the definition of the bound: "{dbody_b}"', dbody_b == ':= m * 2 ^ (7 * m + 2)')
# ---------------------------------------------------------------------------------------------------------------
print('5. no operational evaluator, nothing evaluated:')
opnames = r'\b(traceDX|Query|ParityRequest|ParityInput|adaptedTraceDX|AnswerCorrect|runPackets|PacketState|Schedule)\b'
report('no new module mentions traceDX, Query, ParityRequest or another operational evaluator',
       not any(re.search(opnames, t) for t in mods.values()))
report('nothing is #eval\'ed and no example is stated in the new modules',
       not re.search(r'#eval|^example\b', src, re.M))
report('no proof placeholder or unsafe construct in the new modules',
       not re.search(r'\b(sorry|admit|axiom|native_decide|unsafe|implemented_by)\b', src))
imports = re.findall(r'(?m)^import (\S+)$', src)
report(f'imports: {imports} (never TurmiteLean.Parity.All)', 'TurmiteLean.Parity.All' not in imports)
# ---------------------------------------------------------------------------------------------------------------
print('6. sources: the derivations named by the commission, and the scope sentences:')
cb = lambda n: body(n)
derivs = [
    ('visited_closure', 'L2 by the walk\'s actual path', ['W_succ_cell', 'occupied_visited', 'W_visited_iff']),
    ('visitedLookup_closure_of', 'L2b through the reviewed lookup correctness and L2', ['visitedLookup_correct_arcs', 'visited_closure']),
    ('unvisited_symbols_start', 'L1 by induction through the genuine step', ['induction n', 'Bool.or_eq_false_iff', 'ite_eq_right']),
    ('projCode_injective', 'the boundary representative read through cross-consistency', ['hc (cross p)', "hc' (cross p)", 'cross_involutive']),
    ('projCode_injective_W', 'cross-consistency proved along the actual walk', ['run_crossConsistent']),
    ('running_projection_repeats', 'the pigeonhole over the code', ['bounded_pigeonhole', 'projCode_lt', 'projCode_injective_W']),
    ('least_projection_time', 'the transport of the COMPLETE projection', ['exists_least_nat', 'running_projection_repeats', 'projEq_run']),
    ('bounded_representative_of', 'L8: odd returns, labels and equality outside D from before_departure',
     ['least_projection_time', 'returns_complete', 'history_origin_label', 'before_departure', 'hP.2.2.2.2 axisEdge']),
    ('observeArcs_eq_of_returns', 'the record through observeArcs_eq_stageRecord', ['observeArcs_eq_stageRecord', 'W_returnTime_symbols', 'W_returnTime_visited']),
    ('observeArcs_transport_fields', 'the second timestamp through lapIter_succ\'', ["lapIter_succ'"]),
    ('realisesArcs_transport', 'realisation as record equality', ['realisesArcs_iff_eq', 'observeArcs_eq_of_returns']),
    ('bounded_labels_iff', 'L9: the lookup is the actual visited set of a compatible return, then L8',
     ['visitedLookup_correct_arcs', 'bounded_representative j L hpres', 'realisesArcs_transport', 'rotorOracleCorrect_transport', 'visOracleCorrect_transport']),
    ('blankLabelSet_nonempty', 'L0: the input\'s own return', ['historyParity blank blank_blockAligned i e, i, hi, hR, ho, hov, rfl']),
]
for n, label, toks in derivs:
    b = cb(n)
    report(f'{n}: {label}: {toks}', all(t in b for t in toks))
report('L2b docstrings: a semantic closure statement that supplies no list to any procedure',
       'supplies no list to any procedure' in docstring('visitedLookup_closure') and
       'supplies no list to any procedure' in docstring('visitedLookup_closure_of'))
hdr = norm(mods['BoundedLabels'].split('-/', 1)[0])
report('BoundedLabels header: L9 still contains the semantic compatibility conditions; not an implemented finite test, '
       'not a finite-query recovery theorem, not Theorem F',
       all(t in hdr for t in ['L9 still contains the semantic compatibility conditions', 'not an implemented finite test',
                               'not a finite-query recovery theorem', "not the audit's Theorem F"]))
hdr4 = norm(mods['BoundedReturns'].split('-/', 1)[0])
report('BoundedReturns header: no bound on T_j or on j is inferred', 'No bound on T_j or on j is inferred' in hdr4)
hdr3 = norm(mods['FiniteProjection'].split('-/', 1)[0])
report('FiniteProjection header: no encoding, cardinality, cross-consistency, commutation or pigeonhole is a hypothesis',
       'No finite-state encoding, cardinality, cross-consistency, commutation or pigeonhole conclusion is a hypothesis' in hdr3)
counts = {m: len(re.findall(r'(?m)^(?:theorem|def) ', t)) for m, t in mods.items()}
print('declarations per module:', counts, 'total', sum(counts.values()))
print('ALL CORRESPONDENCE CHECKS PASSED' if ok else 'SOME CORRESPONDENCE CHECK FAILED')
sys.exit(0 if ok else 1)
