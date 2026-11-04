"""Textual correspondence checks of the m6-certificate-uniqueness statements (reads repository files only).

All paths are relative to ONE root, the environment variable CORRESPONDENCE_ROOT (default: the repository), so a
negative control can run this same script on a scratch copy of the data. Unlike the archived
docs/m6_certified_twin_evidence/statement_correspondence_check.py, this script returns a nonzero exit status when
any check fails: it ends with sys.exit(0 if ok else 1).

1. The commission's required conclusions appear literally in the printed statements (the regenerated
   docs/m6_certificate_uniqueness_evidence/theorem_statements.txt; whitespace normalised, the qualifying prefixes
   "TurmiteLean.Parity." and "TurmiteLean." dropped): uniqueness C₁.τ = C₂.τ with two visited-set binders, the
   lattice connectivity step, the twin ≠ σ, the label law at EVERY half-edge, the unchanged rotors, tiling and
   record, the derived origin condition, the cancelling case, the zero change, the recovery of the single-component
   construction, the converse (admissibility, the field, the labels) and the classification iff.
2. Sources: the witness class elided by the printer (∃ C' : Certificate (changedField σ δ) V o); the definitions as
   commissioned (the six clauses of AdmissibleChange, the toggle mask on the two entry sides, the field by the
   reviewed toggleOn, the labels C.τ q + δ q); stageRecord_toggleOn reused with its three hypotheses derived; the
   origin condition derived from gamma_zero at the origin cell; the anchors and the record fields F0, F1, π used by
   the converse; the elided argument of converse_certificate_τ.
3. Hypothesis discipline (binder groups of the sources): uniqueness takes two visited-set binders and no premise;
   cell_reach and labels_unique take no connectivity or label-equality premise; item 3's theorems take an arbitrary
   origin label and no record-equality or certificate-validity premise; the converse and the classification take
   Certificate … 1 exactly and the FULL rotor equality; no binder of the three modules mentions lapIter,
   BlockAligned, FiniteRotorSupport, ReflInvariant, historyParity, W, returnTime, RealisesArcs, ValidContext,
   CurveCache or a correctness predicate."""
import os, re, sys
from pathlib import Path
root = Path(os.environ.get('CORRESPONDENCE_ROOT', '/Users/liamwelsh/Claude/turmite-lean'))
modules = ('CertificateUniqueness', 'AdmissibleChange', 'ChangeClassification')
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
P = blocks(root/'docs/m6_certificate_uniqueness_evidence/theorem_statements.txt')
PS = {k: strip(v) for k, v in P.items()}
def signature_in(text, name, keyword='theorem'):
    m = re.search(r'(?m)^' + keyword + r' ' + re.escape(name) + r'(?=[\s(\[{])', text)
    assert m, name
    i = m.end(); depth = 0; j = i
    while True:
        ch = text[j]
        if ch in '([{⟨': depth += 1
        elif ch in ')]}⟩': depth -= 1
        elif depth == 0 and text.startswith(':=', j): return norm(text[i:j]), j
        elif depth == 0 and text.startswith(' where\n', j): return norm(text[i:j]), j
        j += 1
def signature(name, keyword='theorem'):
    return signature_in(src, name, keyword)[0]
def body(name, keyword='theorem'):
    """The source text from the declaration's := to the next blank line."""
    _, j = signature_in(src, name, keyword)
    rest = src[j:]
    end = re.search(r'\n\n', rest)
    return norm(rest[:end.start()] if end else rest)
def split(sig):
    depth = 0
    for j, ch in enumerate(sig):
        if ch in '([{⟨': depth += 1
        elif ch in ')]}⟩': depth -= 1
        elif ch == ':' and depth == 0: return norm(sig[:j]), norm(sig[j + 1:])
    raise ValueError(sig)
def binders(b):
    out = []; depth = 0; start = None
    for j, ch in enumerate(b):
        if ch in '([{⟨':
            if depth == 0: start = j
            depth += 1
        elif ch in ')]}⟩':
            depth -= 1
            if depth == 0: out.append(b[start:j + 1])
    return out
concl = lambda n, kw='theorem': split(signature(n, kw))[1]
print('1. the commission\'s required conclusions in the printed statements:')
lits = [
    # item 2: uniqueness, the explicit lattice connectivity, the twin
    ('Certificate.τ_unique', 'uniqueness with two visited-set binders, arbitrary o',
     '∀ {σ : SymbolField} {V₁ V₂ : Cell → Bool} {o : Parity} (C₁ : Certificate σ V₁ o) (C₂ : Certificate σ V₂ o), C₁.τ = C₂.τ'),
    ('Certificate.τ_unique_apply', 'uniqueness at a half-edge', 'C₁.τ q = C₂.τ q'),
    ('labels_unique', 'labels-only uniqueness from the two origin values', 'τ₁ axisEdge = o → τ₂ axisEdge = o → τ₁ = τ₂'),
    ('labels_cell_constant', 'the difference agrees on every side of a cell',
     'τ₁ { cell := x, side := s } + τ₂ { cell := x, side := s } = τ₁ { cell := x, side := u } + τ₂ { cell := x, side := u }'),
    ('labels_neighbour_constant', 'the difference propagates to every side of the neighbour',
     'τ₁ { cell := neighbour x s, side := t } + τ₂ { cell := neighbour x s, side := t } = τ₁ { cell := x, side := s } + τ₂ { cell := x, side := s }'),
    ('cell_reach', 'the lattice connectivity step, no connectivity premise',
     '∀ (Q : Cell → Prop), Q (0, 0) → (∀ (x : Cell) (s : Side), Q x → Q (neighbour x s)) → ∀ (c : Cell), Q c'),
    ('toggleComponent_ne', 'the anchor-free twin differs from σ', 'StageAnchorFree σ V p → toggleComponent σ p ≠ σ'),
    ('exists_oneArcOn', 'the one-arc toggle set is nonempty', 'StageAnchorFree σ V p → ∃ x, OneArcOn σ p x'),
    # item 3: the simultaneous construction, arbitrary o
    ('changedCertificate_τ', 'the label law at EVERY half-edge', '(changedCertificate C hδ).τ q = C.τ q + δ q'),
    ('stageRecord_changedField', 'the full record unchanged, from admissibility alone',
     'AdmissibleChange σ V δ → stageRecord (changedField σ δ) V = stageRecord σ V'),
    ('rotorOf_changedField', 'the rotor field unchanged', 'rotorOf (changedField σ δ x) = rotorOf (σ x)'),
    ('tiling_changedField', 'the tiling unchanged', 'tiling (changedField σ δ) = tiling σ'),
    ('changed_origin', 'the origin condition, derived', 'AdmissibleChange σ V δ → changedLabels C δ axisEdge = o'),
    ('simultaneous_change', 'the bundle: rotors', '(∀ (x : Cell), rotorOf (changedField σ δ x) = rotorOf (σ x))'),
    ('simultaneous_change', 'the bundle: tiling', 'tiling (changedField σ δ) = tiling σ'),
    ('simultaneous_change', 'the bundle: record', 'stageRecord (changedField σ δ) V = stageRecord σ V'),
    ('simultaneous_change', 'the bundle: the label law at every half-edge', '∃ C\', ∀ (q : LatticeHalfEdge), C\'.τ q = C.τ q + δ q'),
    ('simultaneous_change', 'the bundle: arbitrary origin label o', '(o : Parity) (C : Certificate σ V o) (δ : Labels), AdmissibleChange σ V δ →'),
    ('changeMask_iff', 'the toggle mask: the two entry-side values differ',
     'changeMask δ x ↔ δ { cell := x, side := (entryPair (oddColour x)).fst } + δ { cell := x, side := (entryPair (oddColour x)).snd } = 1'),
    ('not_changeMask_of_both', 'the cancelling case: both arcs change 1, no toggle',
     'δ { cell := x, side := (entryPair (oddColour x)).fst } = 1 → δ { cell := x, side := (entryPair (oddColour x)).snd } = 1 → ¬changeMask δ x'),
    ('parity_changedField', 'the parity changes by the two arc changes',
     'parity (changedField σ δ x) = parity (σ x) + δ { cell := x, side := (entryPair (oddColour x)).fst } + δ { cell := x, side := (entryPair (oddColour x)).snd }'),
    ('admissible_zero', 'the zero change is admissible', 'AdmissibleChange σ V fun x => 0'),
    ('changedField_zero', 'the zero change gives σ', '(changedField σ fun x => 0) = σ'),
    ('changedLabels_zero', 'the zero change gives C.τ', '(changedLabels C fun x => 0) = C.τ'),
    ('memInd_admissible', 'memInd under StageAnchorFree is admissible', 'StageAnchorFree σ V p → AdmissibleChange σ V (memInd σ p)'),
    ('changeMask_memInd', 'its mask is the one-arc set', 'changeMask (memInd σ p) x ↔ OneArcOn σ p x'),
    ('changedField_memInd', 'the single-component construction recovered', 'changedField σ (memInd σ p) = toggleComponent σ p'),
    ('changedLabels_memInd', 'its labels', 'changedLabels C (memInd σ p) = toggledLabels C p'),
    ('changedField_injective', 'distinct admissible changes give distinct fields',
     'AdmissibleChange σ V δ → AdmissibleChange σ V δ\' → changedField σ δ = changedField σ δ\' → δ = δ\''),
    ('AdmissibleChange.add', 'admissible changes combine', 'AdmissibleChange σ V δ → AdmissibleChange σ V δ\' → AdmissibleChange σ V fun q => δ q + δ\' q'),
    # item 4: the converse at origin label 1 and the classification
    ('delta_admissible', 'δ := C.τ + C\'.τ is admissible, origin label 1',
     '(C : Certificate σ V 1) (C\' : Certificate σ\' V 1), (∀ (x : Cell), rotorOf (σ\' x) = rotorOf (σ x)) → stageRecord σ V = stageRecord σ\' V → AdmissibleChange σ V fun q => C.τ q + C\'.τ q'),
    ('converse_field', 'σ\' is exactly the constructed field', 'σ\' = changedField σ fun q => C.τ q + C\'.τ q'),
    ('converse_labels', 'C\'.τ is exactly the constructed labels', 'C\'.τ q = changedLabels C (fun q => C.τ q + C\'.τ q) q'),
    ('classification_converse', 'the converse bundle, its hypotheses',
     '(C : Certificate σ V 1) (C\' : Certificate σ\' V 1), (∀ (x : Cell), rotorOf (σ\' x) = rotorOf (σ x)) → stageRecord σ V = stageRecord σ\' V →'),
    ('classification_converse', 'the converse bundle, its three conclusions',
     '(AdmissibleChange σ V fun q => C.τ q + C\'.τ q) ∧ (σ\' = changedField σ fun q => C.τ q + C\'.τ q) ∧ ∀ (q : LatticeHalfEdge), C\'.τ q = C.τ q + (C.τ q + C\'.τ q)'),
    ('classification_iff', 'the classification iff, origin label 1',
     '∀ {σ : SymbolField} {V : Cell → Bool} (C : Certificate σ V 1) (σ\' : SymbolField), Nonempty (Certificate σ\' V 1) ∧ (∀ (x : Cell), rotorOf (σ\' x) = rotorOf (σ x)) ∧ stageRecord σ V = stageRecord σ\' V ↔ ∃ δ, AdmissibleChange σ V δ ∧ σ\' = changedField σ δ'),
    ('converse_certificate_τ', 'the constructed certificate carries C\'s labels', '(changedCertificate C ⋯).τ = C\'.τ'),
    ('StoredArcState.π_congr', 'the dependent π domain, one membership proof per record',
     'R = R\' → ∀ (x : Cell) (hx : ObsPi (arcHalfEdges R.arcs0) (arcHalfEdges R.arcs1) (arcHalfEdges R.arcsFos) x) (hx\' : ObsPi (arcHalfEdges R\'.arcs0) (arcHalfEdges R\'.arcs1) (arcHalfEdges R\'.arcsFos) x), R.π ⟨x, hx⟩ = R\'.π ⟨x, hx\'⟩'),
    ('stageRecord_piDom_of', 'membership of the Π domain from stage facts',
     'CompanionCell (lapSymbols σ) x → ¬GammaCell σ x → ¬GammaCell (lapSymbols σ) x → (stageRecord σ V).erase.PiDom x'),
    ('parity_eq_on_piDom', 'equal parities on the Π domain', 'stageRecord σ V = stageRecord σ\' V → ∀ (x : Cell), CompanionCell (lapSymbols σ) x → ¬GammaCell σ x → ¬GammaCell (lapSymbols σ) x → parity (σ x) = parity (σ\' x)'),
]
for n, label, lit in lits:
    report(f'{n}: {label}: "{lit}"', n in PS and lit in PS[n])
report('cell_reach: the printed statement is exactly the connectivity step (no further premise)',
       PS.get('cell_reach') == '∀ (Q : Cell → Prop), Q (0, 0) → (∀ (x : Cell) (s : Side), Q x → Q (neighbour x s)) → ∀ (c : Cell), Q c')
print('2. sources: the elided witness class, the definitions, the derived hypotheses, the anchors:')
report('simultaneous_change: ∃ C\' : Certificate (changedField σ δ) V o (the same arbitrary o)',
       '∃ C\' : Certificate (changedField σ δ) V o,' in concl('simultaneous_change'))
report('changedCertificate : Certificate (changedField σ δ) V o', concl('changedCertificate', 'def') == 'Certificate (changedField σ δ) V o')
fields = re.search(r'structure AdmissibleChange \(σ : SymbolField\) \(V : Cell → Bool\) \(δ : Labels\) : Prop where\n(.*?)\n\n', src, re.S)
field_lines = [l.strip() for l in fields.group(1).splitlines() if not l.strip().startswith('/--')] if fields else []
expected_fields = ['cross_consistent : ∀ p, δ (cross p) = δ p', 'arc_constant : ∀ p, δ ((tiling σ).internal p) = δ p',
                   'unvisited_zero : ∀ x, V x = false → ∀ s, δ ⟨x, s⟩ = 0', 'gamma_zero : ∀ x, GammaCell σ x → ∀ s, δ ⟨x, s⟩ = 0',
                   'next_gamma_zero : ∀ x, GammaCell (lapSymbols σ) x → ∀ s, δ ⟨x, s⟩ = 0',
                   'companion_zero : ∀ x, CompanionCell (lapSymbols σ) x → ∀ s, δ ⟨x, s⟩ = 0']
report(f'AdmissibleChange (σ) (V) (δ) : Prop has exactly the six commissioned clauses: {field_lines == expected_fields}',
       field_lines == expected_fields)
report('changeMask: toggle exactly when the two entry sides carry different changes',
       body('changeMask', 'def') == ':= δ ⟨x, (entryPair (oddColour x)).1⟩ ≠ δ ⟨x, (entryPair (oddColour x)).2⟩')
report('changedField: the reviewed toggleOn on the mask', body('changedField', 'noncomputable def') == ':= toggleOn σ (changeMask δ)')
report('changedLabels: C.τ q + δ q at every half-edge', body('changedLabels', 'def') == ':= fun q => C.τ q + δ q')
report('stageRecord_changedField reuses stageRecord_toggleOn with the three hypotheses derived from admissibility',
       body('stageRecord_changedField') == ':= stageRecord_toggleOn σ (changeMask δ) V (changeMask_visitCount_zero hδ) '
       '(changeMask_visitCount_lap_zero hδ) (changeMask_not_companion hδ)')
report('changed_origin derives the origin condition from gamma_zero at the origin cell (0, 0)',
       'hδ.gamma_zero (0, 0) ⟨.south, onGamma_axis σ⟩ .south' in body('changed_origin'))
anchor_uses = {'delta_zero_gamma': ['C.gamma_label', 'C\'.gamma_label', 'C.anchor_gamma', 'C\'.anchor_gamma', 'exchanged_eq_of_record hrec'],
               'delta_zero_next_gamma_off': ['C.anchor_next_gamma_arc', 'C\'.anchor_next_gamma_arc', 'C.anchor_next_gamma_other',
                                             'C\'.anchor_next_gamma_other', 'exchanged_lap_eq_of_record hrec'],
               'delta_zero_fossil_off': ['C.anchor_fossil_arc', 'C\'.anchor_fossil_arc', 'C.anchor_fossil_other',
                                         'C\'.anchor_fossil_other', 'parity_eq_on_piDom hrot hrec']}
for n, uses in anchor_uses.items():
    b = body(n)
    report(f'{n} uses the existing certificate-level anchors for both certificates and the shared field: {uses}', all(u in b for u in uses))
report('the record fields used: F0 (exchanged_eq_of_record), F1 (exchanged_lap_eq_of_record)',
       body('exchanged_eq_of_record') == ':= (congrArg StoredArcState.F0 hrec).symm' and
       body('exchanged_lap_eq_of_record') == ':= (congrArg StoredArcState.F1 hrec).symm')
report('the dependent π: parity_eq_on_piDom compares π through StoredArcState.π_congr with one membership proof per record',
       'StoredArcState.π_congr hrec x (stageRecord_piDom_of σ V x hf h0 h1) (stageRecord_piDom_of σ\' V x hf\' h0\' h1\')' in body('parity_eq_on_piDom'))
report('converse_certificate_τ: the elided argument is delta_admissible C C\' hrot hrec',
       '(changedCertificate C (delta_admissible C C\' hrot hrec)).τ = C\'.τ' in concl('converse_certificate_τ'))
print('3. hypothesis discipline (binder groups of the sources):')
decls = []
for m, text in mods.items():
    for mm in re.finditer(r'(?m)^(theorem|noncomputable def|def) ([\w.\'τπ]+)', text):
        decls.append((m, mm.group(1), mm.group(2)))
sigs = {}
for m, kw, n in decls:
    sig = signature_in(mods[m], n, kw)[0]
    b = split(sig)[0]
    sigs[n] = (m, binders(b))
def names_of(n): return [re.match(r'^[({]\s*([^:]+?)\s*:', g).group(1) for g in sigs[n][1]]
report(f'τ_unique binders: {names_of("τ_unique")} (expected V₁ V₂ as separate visited sets, C₁, C₂; no premise)',
       sigs['τ_unique'][1] == ['{σ : SymbolField}', '{V₁ V₂ : Cell → Bool}', '{o : Parity}', '(C₁ : Certificate σ V₁ o)', '(C₂ : Certificate σ V₂ o)'])
report(f'cell_reach binders: {names_of("cell_reach")} (expected Q, h0, hstep, c — no connectivity premise)',
       names_of('cell_reach') == ['Q', 'h0', 'hstep', 'c'])
lu = sigs['labels_unique'][1]
report('labels_unique: no binder is a connectivity or label-equality premise (only the four label properties and the two origin values)',
       not any(re.search(r'CurveConnected|Adjacent|Connected|τ₁ = τ₂|τ₁ \w+ = τ₂|τ₂ \w+ = τ₁', g) for g in lu) and len(lu) == 11)
item3 = [n for n, (m, bs) in sigs.items() if m == 'AdmissibleChange' and any('Certificate' in g for g in bs)]
report(f'item 3: every certificate binder of AdmissibleChange is a Certificate σ V o (or of the changed field) with an arbitrary o: {sorted(item3)}',
       all(re.fullmatch(r'\(C\'? : Certificate .* o\)', g) for n in item3 for g in sigs[n][1] if 'Certificate' in g)
       and not any(re.search(r'Certificate .* [01]\)$', g) for n in item3 for g in sigs[n][1]))
report(f'simultaneous_change binders: {names_of("simultaneous_change")} (expected σ, V, o, C, δ, hδ)',
       names_of('simultaneous_change') == ['σ', 'V', 'o', 'C', 'δ', 'hδ'])
construction = ['simultaneous_change', 'stageRecord_changedField', 'changedCertificate', 'changed_cross_consistent',
                'changed_arc_constant', 'changed_cell_equation', 'changed_origin', 'changed_unvisited', 'changedCertificate_τ']
bad_c = sorted(n for n in construction if any(re.search(r'stageRecord|Certificate \(changedField', g) for g in sigs[n][1]))
report(f'the construction assumes no record equality and no certificate of the changed field: {bad_c}', not bad_c)
conv = ['classification_converse', 'delta_admissible', 'delta_zero_gamma', 'delta_zero_next_gamma_off', 'delta_zero_next_gamma',
        'delta_zero_fossil_off', 'delta_zero_companion', 'converse_certificate_τ']
report('the converse: (C : Certificate σ V 1) and (C\' : Certificate σ\' V 1) exactly, in each of ' + ', '.join(conv),
       all('(C : Certificate σ V 1)' in sigs[n][1] and '(C\' : Certificate σ\' V 1)' in sigs[n][1] for n in conv))
report('the classification: (C : Certificate σ V 1) and σ\' only',
       sigs['classification_iff'][1] == ['{σ : SymbolField}', '{V : Cell → Bool}', '(C : Certificate σ V 1)', '(σ\' : SymbolField)'])
full_rot = '(hrot : ∀ x, rotorOf (σ\' x) = rotorOf (σ x))'
hrot_users = sorted(n for n, (m, bs) in sigs.items() if any(g.startswith('(hrot :') for g in bs))
report(f'the rotor hypothesis is the FULL rotor equality (∀ x, no footprint) wherever it occurs: {hrot_users}',
       all(g == full_rot for n in hrot_users for g in sigs[n][1] if g.startswith('(hrot :')))
report('the record hypothesis is stageRecord σ V = stageRecord σ\' V wherever it occurs',
       all(g == '(hrec : stageRecord σ V = stageRecord σ\' V)' for n, (m, bs) in sigs.items() for g in bs if g.startswith('(hrec :')))
gen = ['converse_field', 'converse_labels']
report('converse_field and converse_labels are stated for any two certificates (any visited sets and origin labels): '
       'the origin-label-1 restriction enters only through admissibility',
       all('(C : Certificate σ V o)' in sigs[n][1] and '(C\' : Certificate σ\' V\' o\')' in sigs[n][1] for n in gen))
forbid = r'lapIter|BlockAligned|FiniteRotorSupport|ReflInvariant|historyParity|\bW\b|returnTime|RealisesArcs|ValidContext|CurveCache|Correct\b|Correct '
bad = sorted(n for n, (m, bs) in sigs.items() if any(re.search(forbid, g) for g in bs))
varlines = [l for t in mods.values() for l in t.splitlines() if l.startswith('variable') and re.search(forbid, l)]
report(f'no binder (nor section variable) of the three modules mentions lapIter, BlockAligned, FiniteRotorSupport, ReflInvariant, '
       f'historyParity, W, returnTime, RealisesArcs, ValidContext, CurveCache or a correctness predicate: {bad}', not bad and not varlines)
print('declarations checked for hypotheses:', len(sigs))
print('ALL CORRESPONDENCE CHECKS PASSED' if ok else 'SOME CORRESPONDENCE CHECK FAILED')
sys.exit(0 if ok else 1)
