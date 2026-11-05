"""Textual correspondence checks of the m6-reflection-changes statements (reads repository files only).

All paths are relative to ONE root, the environment variable CORRESPONDENCE_ROOT (default: the repository), so a
negative control can run this same script on a scratch copy of the data. As in
docs/m6_certificate_uniqueness_evidence/statement_correspondence_check.py, the script returns a nonzero exit status
when any check fails: it ends with sys.exit(0 if ok else 1).

1. The commission's required conclusions appear literally in the printed statements (the regenerated
   docs/m6_reflection_changes_evidence/theorem_statements.txt; whitespace normalised, the qualifying prefixes
   "TurmiteLean.Parity." and "TurmiteLean." dropped): label reflection for an arbitrary origin label with no
   visited-set hypothesis, the reflection criterion and its reflectEntry form (with the base certificate kept),
   the reflected admissible change, the three cell classes, the specialised classification iff, closure under
   addition, the geometric separation for any configuration, reflected anchor-freeness, the paired change (its
   reflection invariance, admissibility, the values under distinctness, off the union and in the self-mirror case),
   the symmetric certified alternative, its labels on components meeting the line, the single-component exclusion,
   the actual-return theorems (admissibility, the field identity, reflection invariance, the zero on MeetsLine, the
   bundles), and the emitted-request theorems with their hin binder and the answer theorem.
2. Sources: the witness classes elided by the printer; the paired change as commissioned; the derivations named by
   the commission (labels_unique with the reflected cell equation and origin condition; the reviewed axis_zero with
   the origin component handled separately; the transports derived from the supplied equalities; the request
   hypotheses derived from the reviewed request localisation and certified twin).
3. Hypothesis discipline (binder groups of the sources): no binder (nor section variable) of ReflectionLabels.lean or
   SymmetricPair.lean mentions an actual-return name; item 4 keeps both starts, both absolute indices and the
   oddness hypotheses explicit; AnswerCorrect occurs only in the answer theorem; full rotor equality wherever a
   rotor hypothesis occurs; label reflection takes no visited-set hypothesis; the geometric separation takes an
   arbitrary configuration and no reflection invariance; no conclusion identifies a constructed field with a stage
   field (the only stage-field identity is returns_field's, between the two GIVEN returns, restated in the two
   bundles)."""
import os, re, sys
from pathlib import Path
root = Path(os.environ.get('CORRESPONDENCE_ROOT', '/Users/liamwelsh/Claude/turmite-lean'))
modules = ('ReflectionLabels', 'SymmetricPair', 'ReflectionReturns')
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
P = blocks(root/'docs/m6_reflection_changes_evidence/theorem_statements.txt')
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
HIN = '(traceDX R o ov a ctx c fuel).input = some (req, v) →'
FIELD_I = 'changedField (lapIter i σ₀) (pairChange (lapIter i σ₀) req.entry)'
print('1. the commission\'s required conclusions in the printed statements:')
lits = [
    # item 2: label reflection, the criterion, the reflected change, the cell classes, the classification
    ('Certificate.τ_reflect', 'label reflection: an arbitrary origin label o, NO visited-set hypothesis (the whole statement)',
     None),
    ('Certificate.τ_reflect', 'label reflection: the conclusion', 'C.τ (reflectHalfEdge q) = C.τ q'),
    ('Certificate.τ_reflectEntry', 'label reflection on the entry-preserving representative', 'C.τ (reflectEntry q) = C.τ q'),
    ('reflInvariant_changedField_iff', 'the reflection criterion (arbitrary o)',
     '(ReflInvariant (changedField σ δ) ↔ ∀ (q : LatticeHalfEdge), δ (reflectHalfEdge q) = δ q)'),
    ('reflInvariant_changedField_iff', 'the criterion keeps the base certificate premise and admissibility',
     'ReflInvariant σ → ∀ (C : Certificate σ V o), AdmissibleChange σ V δ →'),
    ('reflInvariant_changedField_iff_entry', 'the criterion, reflectEntry form',
     '(ReflInvariant (changedField σ δ) ↔ ∀ (q : LatticeHalfEdge), δ (reflectEntry q) = δ q)'),
    ('reflectEntry_invariant_iff', 'the two forms are equivalent by cross consistency',
     '(∀ (p : LatticeHalfEdge), δ (cross p) = δ p) → ((∀ (q : LatticeHalfEdge), δ (reflectEntry q) = δ q) ↔ ∀ (q : LatticeHalfEdge), δ (reflectHalfEdge q) = δ q)'),
    ('AdmissibleChange.reflect', 'reflecting an admissible change preserves admissibility',
     'ReflInvariant σ → VisitedReflInvariant V → AdmissibleChange σ V δ → AdmissibleChange σ V fun q => δ (reflectHalfEdge q)'),
    ('gammaCell_reflect', 'the current origin-curve cells are mirrored', 'GammaCell σ (reflectCell x) ↔ GammaCell σ x'),
    ('gammaCell_lap_reflect', 'the next origin-curve cells are mirrored',
     'GammaCell (lapSymbols σ) (reflectCell x) ↔ GammaCell (lapSymbols σ) x'),
    ('companionCell_lap_reflect', 'the next-stage companion cells are mirrored',
     'CompanionCell (lapSymbols σ) (reflectCell x) ↔ CompanionCell (lapSymbols σ) x'),
    ('reflection_classification_iff', 'the classification iff at origin label 1, specialised to reflection-invariant alternatives',
     '∀ {σ : SymbolField} {V : Cell → Bool}, ReflInvariant σ → ∀ (C : Certificate σ V 1) (σ\' : SymbolField), ReflInvariant σ\' ∧ Nonempty (Certificate σ\' V 1) ∧ (∀ (x : Cell), rotorOf (σ\' x) = rotorOf (σ x)) ∧ stageRecord σ V = stageRecord σ\' V ↔ ∃ δ, AdmissibleChange σ V δ ∧ (∀ (q : LatticeHalfEdge), δ (reflectHalfEdge q) = δ q) ∧ σ\' = changedField σ δ'),
    ('reflection_classification_converse', 'the converse bundle adds reflection invariance of δ := C.τ + C\'.τ',
     '(∀ (q : LatticeHalfEdge), C.τ (reflectHalfEdge q) + C\'.τ (reflectHalfEdge q) = C.τ q + C\'.τ q)'),
    ('reflection_compatible_add', 'simultaneous changes on several mirror orbits: closure under addition',
     '(AdmissibleChange σ V fun q => δ q + δ\' q) ∧ ∀ (q : LatticeHalfEdge), δ (reflectHalfEdge q) + δ\' (reflectHalfEdge q) = δ q + δ\' q'),
    # item 3: the geometric separation, the reflected component, the pair, the alternative, the exclusion
    ('not_connected_reflect_of_not_meetsLine', 'the geometric separation, any configuration (the whole statement)',
     None),
    ('not_connected_reflectEntry_of_not_meetsLine', 'the separation for the entry-preserving image',
     '¬MeetsLine T p → ¬T.CurveConnected p (reflectEntry p)'),
    ('aboveLine_iff_of_connected_not_meetsLine', 'half-plane preservation along a connection avoiding the line',
     '∀ (T : Configuration) {p q : LatticeHalfEdge}, T.CurveConnected p q → ¬MeetsLine T p → (AboveLine q ↔ AboveLine p)'),
    ('aboveLine_reflect', 'the raw reflection exchanges the half-planes', 'AboveLine (reflectHalfEdge p) ↔ ¬AboveLine p'),
    ('StageAnchorFree.reflect', 'anchor-freeness of the reflected component',
     'ReflInvariant σ → VisitedReflInvariant V → StageAnchorFree σ V p → StageAnchorFree σ V (reflectHalfEdge p)'),
    ('pairChange_reflect', 'the paired change is reflection-invariant', 'pairChange σ p (reflectHalfEdge q) = pairChange σ p q'),
    ('pairChange_admissible', 'the paired change is admissible',
     'ReflInvariant σ → VisitedReflInvariant V → StageAnchorFree σ V p → AdmissibleChange σ V (pairChange σ p)'),
    ('pairChange_self', 'under distinctness: 1 at p', '¬(tiling σ).CurveConnected p (reflectHalfEdge p) → pairChange σ p p = 1'),
    ('pairChange_reflect_self', 'under distinctness: 1 at the raw image',
     '¬(tiling σ).CurveConnected p (reflectHalfEdge p) → pairChange σ p (reflectHalfEdge p) = 1'),
    ('pairChange_of_connected', 'under distinctness: 1 on the component of p',
     '¬(tiling σ).CurveConnected p (reflectHalfEdge p) → ∀ {q : LatticeHalfEdge}, (tiling σ).CurveConnected p q → pairChange σ p q = 1'),
    ('pairChange_of_connected_reflect', 'under distinctness: 1 on the mirror component',
     '¬(tiling σ).CurveConnected p (reflectHalfEdge p) → ∀ {q : LatticeHalfEdge}, (tiling σ).CurveConnected (reflectHalfEdge p) q → pairChange σ p q = 1'),
    ('pairChange_off', 'off the union of the two components: 0',
     '¬(tiling σ).CurveConnected p q → ¬(tiling σ).CurveConnected (reflectHalfEdge p) q → pairChange σ p q = 0'),
    ('pairChange_self_mirror', 'the self-mirror case cancels (zero, not a flip)',
     '(tiling σ).CurveConnected p (reflectHalfEdge p) → ∀ (q : LatticeHalfEdge), pairChange σ p q = 0'),
    ('changedField_pairChange_self_mirror', 'the self-mirror case gives σ itself',
     '(tiling σ).CurveConnected p (reflectHalfEdge p) → changedField σ (pairChange σ p) = σ'),
    ('symmetric_alternative', 'the alternative is reflection-invariant', 'ReflInvariant (changedField σ (pairChange σ p))'),
    ('symmetric_alternative', 'the same full rotor field', '(∀ (x : Cell), rotorOf (changedField σ (pairChange σ p) x) = rotorOf (σ x))'),
    ('symmetric_alternative', 'the same tiling', 'tiling (changedField σ (pairChange σ p)) = tiling σ'),
    ('symmetric_alternative', 'the same complete stored record (and visited set V)',
     'stageRecord (changedField σ (pairChange σ p)) V = stageRecord σ V'),
    ('symmetric_alternative', 'the label formula at every half-edge',
     '(∃ C\', (∀ (q : LatticeHalfEdge), C\'.τ q = C.τ q + pairChange σ p q) ∧ C\'.τ p = C.τ p + 1 ∧ C\'.τ (reflectHalfEdge p) = C.τ (reflectHalfEdge p) + 1 ∧'),
    ('symmetric_alternative', 'unchanged off the union', '¬(tiling σ).CurveConnected p q → ¬(tiling σ).CurveConnected (reflectHalfEdge p) q → C\'.τ q = C.τ q'),
    ('symmetric_alternative', 'a symbol field different from σ', 'changedField σ (pairChange σ p) ≠ σ'),
    ('symmetric_alternative', 'its hypotheses (σ, V reflection-invariant, a certificate, StageAnchorFree, distinctness)',
     'ReflInvariant σ → VisitedReflInvariant V → ∀ (C : Certificate σ V o), StageAnchorFree σ V p → ¬(tiling σ).CurveConnected p (reflectHalfEdge p) →'),
    ('pairChange_zero_of_meetsLine', 'a component avoiding the line: the paired change vanishes on every component meeting it',
     'ReflInvariant σ → ¬MeetsLine (tiling σ) p → ∀ (q : LatticeHalfEdge), MeetsLine (tiling σ) q → pairChange σ p q = 0'),
    ('symmetric_alternative_of_not_meetsLine', 'the alternative keeps the labels on components meeting the line',
     '∀ (q : LatticeHalfEdge), MeetsLine (tiling σ) q → C\'.τ q = C.τ q'),
    ('toggleComponent_not_reflInvariant', 'the single-component twin is not reflection-invariant',
     'ReflInvariant σ → ∀ (C : Certificate σ V o), StageAnchorFree σ V p → ¬(tiling σ).CurveConnected p (reflectHalfEdge p) → ¬ReflInvariant (toggleComponent σ p)'),
    ('toggleComponent_not_reflInvariant_of_not_meetsLine', 'the exclusion for a component avoiding the line',
     '¬MeetsLine (tiling σ) p → ¬ReflInvariant (toggleComponent σ p)'),
    # item 4: two actual returns with equal stored data
    ('returns_delta_admissible', 'the difference of the actual history labels is admissible',
     'AdmissibleChange (lapIter i σ₀) (visitedIter i σ₀ emptyVisited) fun q => historyParity σ₀ hb i q + historyParity σ₀\' hb\' j q'),
    ('returns_delta_admissible', 'both starts, both absolute indices, oddness and the three supplied equalities',
     '∀ (σ₀ σ₀\' : SymbolField) (hb : BlockAligned σ₀) (hb\' : BlockAligned σ₀\') (i j : Nat), i % 2 = 1 → j % 2 = 1 → visitedIter i σ₀ emptyVisited = visitedIter j σ₀\' emptyVisited → (∀ (x : Cell), rotorOf (lapIter j σ₀\' x) = rotorOf (lapIter i σ₀ x)) → stageRecord (lapIter i σ₀) (visitedIter i σ₀ emptyVisited) = stageRecord (lapIter j σ₀\') (visitedIter j σ₀\' emptyVisited) →'),
    ('returns_field', 'the second stage field is exactly the changed first field',
     'lapIter j σ₀\' = changedField (lapIter i σ₀) fun q => historyParity σ₀ hb i q + historyParity σ₀\' hb\' j q'),
    ('returns_delta_reflect', 'the change is reflection-invariant',
     'historyParity σ₀ hb i (reflectHalfEdge q) + historyParity σ₀\' hb\' j (reflectHalfEdge q) = historyParity σ₀ hb i q + historyParity σ₀\' hb\' j q'),
    ('returns_delta_zero_of_meetsLine', 'the change vanishes on components meeting the mirror line',
     'MeetsLine (tiling (lapIter i σ₀)) q → historyParity σ₀ hb i q + historyParity σ₀\' hb\' j q = 0'),
    ('actual_returns_classification', 'the bundle: the field identity between the two given returns',
     '(lapIter j σ₀\' = changedField (lapIter i σ₀) fun q => historyParity σ₀ hb i q + historyParity σ₀\' hb\' j q)'),
    ('actual_returns_classification', 'the bundle: the zero on MeetsLine',
     '(∀ (q : LatticeHalfEdge), MeetsLine (tiling (lapIter i σ₀)) q → historyParity σ₀ hb i q + historyParity σ₀\' hb\' j q = 0)'),
    ('blank_returns_classification', 'the same-blank-start specialisation, as a conditional',
     '∀ (i j : Nat), i % 2 = 1 → j % 2 = 1 → visitedIter i blank emptyVisited = visitedIter j blank emptyVisited →'),
    # item 4: the emitted request
    ('traceDX_input_pair_distinct', 'the request component is distinct from its mirror (hin binder)',
     HIN + ' ¬(tiling (lapIter i σ₀)).CurveConnected req.entry (reflectHalfEdge req.entry)'),
    ('traceDX_input_pair_admissible', 'the paired change of the request component is admissible (hin binder)',
     HIN + ' AdmissibleChange (lapIter i σ₀) (visitedIter i σ₀ emptyVisited) (pairChange (lapIter i σ₀) req.entry)'),
    ('traceDX_input_symmetric_alternative', 'the symmetric alternative of an emitted request: invariant, record R (hin binder)',
     HIN + ' ReflInvariant (' + FIELD_I + ') ∧ stageRecord (' + FIELD_I + ') (visitedIter i σ₀ emptyVisited) = R ∧'),
    ('traceDX_input_symmetric_alternative', 'its labels: the actual crossing parity plus the paired change; unchanged on the line',
     '(∃ C\', (∀ (q : LatticeHalfEdge), C\'.τ q = historyParity σ₀ hb i q + pairChange (lapIter i σ₀) req.entry q) ∧ C\'.τ req.entry = historyParity σ₀ hb i req.entry + 1 ∧ C\'.τ (reflectHalfEdge req.entry) = historyParity σ₀ hb i (reflectHalfEdge req.entry) + 1 ∧ ∀ (q : LatticeHalfEdge), MeetsLine (tiling (lapIter i σ₀)) q → C\'.τ q = historyParity σ₀ hb i q)'),
    ('traceDX_input_symmetric_alternative', 'a field different from the actual stage field', FIELD_I + ' ≠ lapIter i σ₀'),
    ('traceDX_input_symmetric_alternative', 'σ₀, i and hi explicit', '∀ {R : StoredArcState} {σ₀ : SymbolField} {i : Nat}, RealisesArcs R σ₀ i → ∀ (hb : BlockAligned σ₀), ReflInvariant σ₀ → i % 2 = 1 →'),
    ('traceDX_input_symmetric_alternative_stage', 'the stage form (hin binder)', HIN + ' ReflInvariant (' + FIELD_I + ')'),
    ('traceDX_input_single_twin_not_reflInvariant', 'the single-component twin of the request is excluded (hin binder)',
     HIN + ' ¬ReflInvariant (toggleComponent (lapIter i σ₀) req.entry)'),
    ('traceDX_input_symmetric_answer', 'the recorded answer meets a label only under AnswerCorrect',
     HIN + ' AnswerCorrect σ₀ hb i req v → ∃ C\', (∀ (q : LatticeHalfEdge), C\'.τ q = historyParity σ₀ hb i q + pairChange (lapIter i σ₀) req.entry q) ∧ C\'.τ req.entry = v + 1'),
    ('blank_traceDX_input_symmetric_alternative', 'the blank specialisation (hin binder)',
     HIN + ' ReflInvariant (changedField (lapIter i blank) (pairChange (lapIter i blank) req.entry))'),
    ('blank_traceDX_input_single_twin_not_reflInvariant', 'the blank exclusion (hin binder)',
     HIN + ' ¬ReflInvariant (toggleComponent (lapIter i blank) req.entry)'),
]
exact = {
    'Certificate.τ_reflect': '∀ {σ : SymbolField} {V : Cell → Bool} {o : Parity}, ReflInvariant σ → ∀ (C : Certificate σ V o) (q : LatticeHalfEdge), C.τ (reflectHalfEdge q) = C.τ q',
    'not_connected_reflect_of_not_meetsLine': '∀ (T : Configuration) (p : LatticeHalfEdge), ¬MeetsLine T p → ¬T.CurveConnected p (reflectHalfEdge p)',
}
for n, label, lit in lits:
    if lit is None:
        report(f'{n}: {label}: "{exact[n]}"', PS.get(n) == exact[n])
    else:
        report(f'{n}: {label}: "{lit}"', n in PS and lit in PS[n])
print('2. sources: the elided witness classes, the definition, the derivations:')
report('symmetric_alternative: ∃ C\' : Certificate (changedField σ (pairChange σ p)) V o (the same visited set V, the same arbitrary o)',
       '∃ C\' : Certificate (changedField σ (pairChange σ p)) V o,' in concl('symmetric_alternative'))
report('traceDX_input_symmetric_alternative: ∃ C\' : Certificate (…) (visitedIter i σ₀ emptyVisited) 1',
       '∃ C\' : Certificate (' + FIELD_I + ') (visitedIter i σ₀ emptyVisited) 1,' in concl('traceDX_input_symmetric_alternative'))
report('traceDX_input_symmetric_alternative_stage: ∃ C\' : Certificate (…) (visitedIter i σ₀ emptyVisited) (originIter i 0)',
       '∃ C\' : Certificate (' + FIELD_I + ') (visitedIter i σ₀ emptyVisited) (originIter i 0),' in concl('traceDX_input_symmetric_alternative_stage'))
report('pairChange: memInd σ p q + memInd σ (reflectHalfEdge p) q, the reviewed membership indicators',
       body('pairChange', 'noncomputable def') == ':= fun q => memInd σ p q + memInd σ (reflectHalfEdge p) q')
tb = body('Certificate.τ_reflect')
report('τ_reflect: the reflected cell equation via Certificate.cell_equation_arcs at the image cell, the reflected origin condition via '
       'reflectHalfEdge_axis, then the reviewed labels_unique',
       all(u in tb for u in ['C.cell_equation_arcs (reflectCell x)', 'rw [reflectHalfEdge_axis, C.cross_consistent, C.origin_label]',
                              'labels_unique (τ₁ := fun p => C.τ (reflectHalfEdge p))']))
report('symmetric_alternative: the field differs from σ by changedField_injective against the zero change',
       'changedField_injective C hδ (admissible_zero σ V)' in body('symmetric_alternative'))
report('pairChange_admissible: AdmissibleChange.add of the two reviewed indicators (the mirror via StageAnchorFree.reflect)',
       body('pairChange_admissible') == ':= AdmissibleChange.add (memInd_admissible hK) (memInd_admissible (StageAnchorFree.reflect hρ hV hK))')
zb = body('returns_delta_zero_of_meetsLine')
report('returns_delta_zero_of_meetsLine: the reviewed axis_zero at both returns off the origin component; gamma_label on it',
       all(u in zb for u in ['by_cases hg : OnGamma (lapIter i σ₀) q', '(oddCertificate σ₀ hb i hi).gamma_label hg',
                              '(oddCertificate σ₀\' hb\' j hj).gamma_label hg\'', 'axis_zero σ₀ hb hρ i q hg hq',
                              'axis_zero σ₀\' hb\' hρ\' j q hg\' hq\'']))
ab = body('returns_delta_admissible')
report('returns_delta_admissible: the certificate and record transports derived from hV (castVisited hV.symm, congrArg)',
       all(u in ab for u in ['(oddCertificate σ₀\' hb\' j hj).castVisited hV.symm', 'congrArg (stageRecord (lapIter j σ₀\')) hV.symm',
                              'delta_admissible (oddCertificate σ₀ hb i hi)']))
report('Certificate.castVisited: only the unvisited clause is transported, along congrFun h',
       body('Certificate.castVisited', 'def') == ':= { C with unvisited_zero := fun x hx s => C.unvisited_zero x ((congrFun h x).trans hx) s }')
sb = body('traceDX_input_symmetric_alternative_stage')
report('the request alternative derives the item-3 hypotheses from the reviewed localisation and certified twin',
       all(u in sb for u in ['lapIter_reflect i σ₀ hρ', 'visitedIter_reflect i σ₀ emptyVisited hρ emptyVisited_reflInvariant',
                              'traceDX_input_stageAnchorFree hR hb o ho ov hov a ctx c fuel req v hin',
                              'traceDX_input_not_meetsLine hR hb o ho ov a ctx c fuel req v hin', 'twin_visOracle hb ov hov']))
report('traceDX_input_not_meetsLine: the reviewed traceDX_input_certificate, notLine at k = 0',
       body('traceDX_input_not_meetsLine') == ':= (traceDX_input_certificate hR hb o ho ov a ctx c fuel req v hin).2.notLine 0 (Nat.zero_le 3)')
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
forbid = (r'BlockAligned|FiniteRotorSupport|lapIter|visitedIter|\bW\b|returnTime|historyParity|RealisesArcs|traceDX|'
          r'[A-Za-z]Correct\b|ValidContext|CurveCache')
bad = sorted(n for n, (m, bs) in sigs.items() if m in ('ReflectionLabels', 'SymmetricPair') and any(re.search(forbid, g) for g in bs))
varlines = [l for m in ('ReflectionLabels', 'SymmetricPair') for l in mods[m].splitlines() if l.startswith('variable') and re.search(forbid, l)]
anywhere = [m for m in ('ReflectionLabels', 'SymmetricPair') if re.search(forbid, mods[m])]
report(f'no binder (nor section variable) of ReflectionLabels.lean or SymmetricPair.lean mentions BlockAligned, FiniteRotorSupport, '
       f'lapIter, visitedIter, W, returnTime, historyParity, RealisesArcs, traceDX, a correctness predicate, ValidContext or '
       f'CurveCache: {bad}; nor does any other text of those modules: {anywhere}', not bad and not varlines and not anywhere)
report(f'label reflection binders: {names_of("Certificate.τ_reflect")} (σ, V, o implicit and arbitrary; hρ; C; q — no visited-set hypothesis)',
       sigs['Certificate.τ_reflect'][1] == ['{σ : SymbolField}', '{V : Cell → Bool}', '{o : Parity}', '(hρ : ReflInvariant σ)',
                                             '(C : Certificate σ V o)', '(q : LatticeHalfEdge)'])
report('the criterion keeps the base certificate premise C : Certificate σ V o (arbitrary o) in both forms',
       all('(C : Certificate σ V o)' in sigs[n][1] for n in ('reflInvariant_changedField_iff', 'reflInvariant_changedField_iff_entry')))
report(f'the specialised classification: {names_of("reflection_classification_iff")} — (C : Certificate σ V 1) exactly',
       sigs['reflection_classification_iff'][1] == ['{σ : SymbolField}', '{V : Cell → Bool}', '(hρ : ReflInvariant σ)',
                                                     '(C : Certificate σ V 1)', '(σ\' : SymbolField)'])
vis = sorted(n for n, (m, bs) in sigs.items() if any('VisitedReflInvariant' in g for g in bs))
report(f'VisitedReflInvariant occurs only where a visited-set clause needs it: {vis}',
       set(vis) == {'AdmissibleChange.reflect', 'StageAnchorFree.reflect', 'pairChange_admissible', 'symmetric_alternative',
                    'symmetric_alternative_labels_on_line', 'symmetric_alternative_of_not_meetsLine'})
geo = ['aboveLine_reflect', 'aboveLine_internal', 'aboveLine_cross_of_not_onMirrorLine', 'aboveLine_iff_of_connected_not_meetsLine',
       'not_connected_reflect_of_not_meetsLine', 'not_connected_reflectEntry_of_not_meetsLine', 'onMirrorLine_reflect']
report('the geometric separation is pure geometry: no ReflInvariant binder in ' + ', '.join(geo),
       not any('ReflInvariant' in g for n in geo for g in sigs[n][1]))
returns = ['returns_delta_admissible', 'returns_field', 'returns_delta_reflect', 'returns_delta_zero_of_meetsLine',
           'actual_returns_classification']
report('item 4 keeps both starts and both absolute indices explicit: (σ₀ σ₀\' : SymbolField) and (i j : Nat) in ' + ', '.join(returns),
       all('(σ₀ σ₀\' : SymbolField)' in sigs[n][1] and '(i j : Nat)' in sigs[n][1] for n in returns))
odd = ['returns_delta_admissible', 'returns_delta_zero_of_meetsLine', 'actual_returns_classification', 'blank_returns_classification']
report('the odd-return hypotheses hi, hj are explicit where the odd-return certificates are used: ' + ', '.join(odd),
       all('(hi : i % 2 = 1)' in sigs[n][1] and '(hj : j % 2 = 1)' in sigs[n][1] for n in odd))
req = [n for n, (m, bs) in sigs.items() if m == 'ReflectionReturns' and any(g.startswith('(hin :') for g in bs)]
report(f'every request theorem carries the start σ₀ (or blank) and the absolute index i as binders: {sorted(req)}',
       all(any(g in ('{σ₀ : SymbolField}',) for g in sigs[n][1]) or 'blank' in n for n in req)
       and all(any(g in ('{i : Nat}', '(i : Nat)') for g in sigs[n][1]) for n in req))
label1 = ['traceDX_input_symmetric_alternative', 'traceDX_input_symmetric_answer', 'blank_traceDX_input_symmetric_alternative',
          'blank_semantic_request_symmetric_alternative']
report('hi : i % 2 = 1 is a binder exactly where the origin label 1 is concluded: ' + ', '.join(label1),
       all('(hi : i % 2 = 1)' in sigs[n][1] for n in label1) and
       not any('(hi : i % 2 = 1)' in sigs[n][1] for n in ('traceDX_input_symmetric_alternative_stage',
                                                       'traceDX_input_single_twin_not_reflInvariant',
                                                       'traceDX_input_pair_admissible', 'traceDX_input_pair_distinct')))
ans = sorted(n for n, (m, bs) in sigs.items() if any('AnswerCorrect' in g for g in bs))
ans_lines = [i for i, l in enumerate(mods['ReflectionReturns'].splitlines()) if 'AnswerCorrect' in l]
_, j0 = signature_in(mods['ReflectionReturns'], 'traceDX_input_symmetric_answer')
start = mods['ReflectionReturns'].rfind('/--', 0, j0); stop = mods['ReflectionReturns'].find('\n\n', j0)
inside = all(start <= sum(len(x) + 1 for x in mods['ReflectionReturns'].splitlines()[:i]) < stop for i in ans_lines)
report(f'AnswerCorrect occurs only in the answer theorem (binders: {ans}; every source line mentioning it lies in that '
       f'declaration or its docstring: {inside})', ans == ['traceDX_input_symmetric_answer'] and inside and
       not any('AnswerCorrect' in t for m, t in mods.items() if m != 'ReflectionReturns'))
rot = sorted({g for n, (m, bs) in sigs.items() for g in bs if g.startswith('(hrot :')})
report(f'the rotor hypotheses are FULL rotor equalities (∀ x, no footprint): {rot}',
       rot == sorted(['(hrot : ∀ x, rotorOf (lapIter j σ₀\' x) = rotorOf (lapIter i σ₀ x))',
                      '(hrot : ∀ x, rotorOf (lapIter j blank x) = rotorOf (lapIter i blank x))',
                      '(hrot : ∀ x, rotorOf (σ\' x) = rotorOf (σ x))']))
ident = sorted(n for n, s in PS.items() if n in {d for _, _, d in decls} and
               (re.search(r'lapIter [^ ]+ [^ ]+ = changedField', s) or re.search(r'changedField \([^≠]*\) = lapIter', s)))
report(f'no conclusion identifies a constructed field with a stage field, apart from returns_field\'s identity between the two GIVEN '
       f'returns, restated in the two bundles: {ident}',
       ident == ['actual_returns_classification', 'blank_returns_classification', 'returns_field'])
print('declarations checked for hypotheses:', len(sigs))
print('ALL CORRESPONDENCE CHECKS PASSED' if ok else 'SOME CORRESPONDENCE CHECK FAILED')
sys.exit(0 if ok else 1)
