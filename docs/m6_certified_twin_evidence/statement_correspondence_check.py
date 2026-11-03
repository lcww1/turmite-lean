"""Textual correspondence checks of the m6-certified-twin statements (reads repository files only).

1. The commission's required conclusions appear literally in the printed statements (the regenerated
   docs/m6_certified_twin_evidence/theorem_statements.txt; whitespace normalised, the qualifying prefixes
   "TurmiteLean.Parity." and "TurmiteLean." dropped): the label law at EVERY half-edge, the record equality, the
   bridge, the twin's record = R, the rotor and visitedness answers, the complement label at req.entry, v + 1 under
   AnswerCorrect.
2. Sources: the certificate classes of the existential witnesses (which the printer elides) — Certificate
   (toggleComponent σ p) V o for an arbitrary o in certified_twin; originIter i 0 in the request forms, 1 in the odd
   form; the bundle traceDX_input_twin conjoins exactly the four component conclusions.
3. Definitions as proposed in §9 of docs/m6_current_data_determination_report.md: the bodies of flip0, toggleOn,
   OneArcOn, toggleComponent, stageRecord and StageAnchorFree equal those of the §9 probe (whitespace normalised).
4. Blank forms: blank_traceDX_input_twin is traceDX_input_twin with σ₀ := blank, hb := blank_blockAligned (printed
   and source); blank_semantic_request_twin has the blank conclusion and premise with R, o, ov := the semantic
   record and the actual oracles, and no binder mentions RealisesArcs, RotorOracleCorrect or VisOracleCorrect.
5. Hypothesis discipline (binder groups of the sources): certified_twin takes exactly σ, V, o, C, p and hK
   (StageAnchorFree) — no origin-exclusion, unvisited-zero or record-equality premise; VisOracleCorrect exactly in
   the request theorems, twin_visOracle and the blank bundle; "% 2 = 1" exactly in the odd form; AnswerCorrect
   exactly in traceDX_input_twin_answer; ReflInvariant, ValidContext, CurveCache.Sound, AnswersCorrectOn, VecCorrect,
   CompCorrect in no binder; no binder of ComponentToggle or StageRecord mentions lapIter, BlockAligned,
   historyParity, W, returnTime or a correctness predicate."""
import re
from pathlib import Path
root = Path('/Users/liamwelsh/Claude/turmite-lean')
modules = ('StageRecord', 'ComponentToggle', 'CertifiedTwin')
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
P = blocks(root/'docs/m6_certified_twin_evidence/theorem_statements.txt')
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
concl = lambda n: split(signature(n))[1]
print('1. the commission\'s required conclusions in the printed statements:')
lits = [('toggledCertificate_τ', 'the label law at EVERY half-edge', '(toggledCertificate C hK).τ q = C.τ q + memInd σ p q'),
        ('certified_twin', 'the label law at every half-edge, inside Lemma B', '(∀ (q : LatticeHalfEdge), C\'.τ q = C.τ q + memInd σ p q)'),
        ('certified_twin', 'the record equality, inside Lemma B', 'stageRecord (toggleComponent σ p) V = stageRecord σ V'),
        ('certified_twin', 'equal rotor fields, inside Lemma B', '(∀ (x : Cell), rotorOf (toggleComponent σ p x) = rotorOf (σ x))'),
        ('certified_twin', 'equal tilings, inside Lemma B', 'tiling (toggleComponent σ p) = tiling σ'),
        ('certified_twin', 'an arbitrary origin label o', '(o : Parity) (C : Certificate σ V o)'),
        ('stageRecord_toggle', 'the record equality', 'stageRecord (toggleComponent σ p) V = stageRecord σ V'),
        ('observeArcs_eq_stageRecord', 'the bridge', 'observeArcs σ₀ i = stageRecord (lapIter i σ₀) (visitedIter i σ₀ emptyVisited)'),
        ('traceDX_input_twin_record', 'the twin\'s record is R', 'stageRecord (toggleComponent (lapIter i σ₀) req.entry) (visitedIter i σ₀ emptyVisited) = R'),
        ('twin_rotorOracle', 'the rotor answers', 'o x = rotorOf (toggleComponent (lapIter i σ₀) p x.val)'),
        ('twin_visOracle', 'the visitedness answers', 'ov u = visitedIter i σ₀ emptyVisited u.val'),
        ('traceDX_input_twin', 'the bundle: rotor answers at req.entry', '(∀ (x : { c // ¬R.Material c }), o x = rotorOf (toggleComponent (lapIter i σ₀) req.entry x.val))'),
        ('traceDX_input_twin', 'the bundle: visitedness answers', '(∀ (u : { u // ¬R.erase.NDom u }), ov u = visitedIter i σ₀ emptyVisited u.val)'),
        ('traceDX_input_twin_certificate', 'the complement label at req.entry', 'C\'.τ req.entry = historyParity σ₀ hb i req.entry + 1'),
        ('traceDX_input_twin_certificate', 'the label law at every half-edge, request form', '(∀ (q : LatticeHalfEdge), C\'.τ q = historyParity σ₀ hb i q + memInd (lapIter i σ₀) req.entry q)'),
        ('traceDX_input_twin_certificate_odd', 'the complement label at req.entry, odd form', 'C\'.τ req.entry = historyParity σ₀ hb i req.entry + 1'),
        ('traceDX_input_twin', 'the bundle: the complement label at req.entry', 'C\'.τ req.entry = historyParity σ₀ hb i req.entry + 1'),
        ('traceDX_input_twin_answer', 'v meets the label only under AnswerCorrect', 'AnswerCorrect σ₀ hb i req v → ∃ C\', C\'.τ req.entry = v + 1')]
for n, label, lit in lits:
    report(f'{n}: {label}: "{lit}"', lit in PS[n])
print('2. sources: the certificate classes and the bundle:')
report('certified_twin: ∃ C\' : Certificate (toggleComponent σ p) V o (the same arbitrary o)',
       '∃ C\' : Certificate (toggleComponent σ p) V o,' in concl('certified_twin'))
report('toggledCertificate : Certificate (toggleComponent σ p) V o',
       split(signature('toggledCertificate', 'noncomputable def'))[1] == 'Certificate (toggleComponent σ p) V o')
cls0 = '∃ C\' : Certificate (toggleComponent (lapIter i σ₀) req.entry) (visitedIter i σ₀ emptyVisited) (originIter i 0),'
cls1 = '∃ C\' : Certificate (toggleComponent (lapIter i σ₀) req.entry) (visitedIter i σ₀ emptyVisited) 1,'
for n in ('traceDX_input_twin_certificate', 'traceDX_input_twin_answer', 'traceDX_input_twin'):
    report(f'{n}: the witness is a Certificate of the twin with the actual visited set and origin label originIter i 0',
           cls0 in concl(n))
report('traceDX_input_twin_certificate_odd: the witness has origin label 1 and otherwise the conclusion of '
       'traceDX_input_twin_certificate', concl('traceDX_input_twin_certificate_odd') == concl('traceDX_input_twin_certificate').replace(cls0, cls1))
rotor_req = re.sub(r'\bp\b', 'req.entry', concl('twin_rotorOracle'))
vis_R = concl('twin_visOracle').replace('S', 'R.erase')
expect_bundle = (concl('traceDX_input_twin_record') + ' ∧ (∀ x : {c : Cell // ¬ R.Material c}, ' + rotor_req + ') ∧ '
                 + '(∀ u : {u : Cell // ¬ R.erase.NDom u}, ' + vis_R + ') ∧ ' + concl('traceDX_input_twin_certificate'))
report('traceDX_input_twin: its conclusion is twin_record ∧ (∀ x, twin_rotorOracle [p := req.entry]) ∧ '
       '(∀ u, twin_visOracle [S := R.erase]) ∧ twin_certificate', concl('traceDX_input_twin') == expect_bundle)
print('3. definitions as proposed in §9 of the current-data report:')
report_text = (root/'docs/m6_current_data_determination_report.md').read_text(encoding='utf-8')
probe = report_text.split('```lean\n', 1)[1].split('\n```', 1)[0]
def body(text, keyword, name):
    m = re.search(r'(?m)^' + keyword + r' ' + re.escape(name) + r'\b', text)
    assert m, (keyword, name)
    rest = text[m.start():]
    end = re.search(r'\n\n|\n/-', rest)
    return norm(rest[:end.start()] if end else rest)
for kw, name in [('def', 'flip0'), ('noncomputable def', 'toggleOn'), ('def', 'OneArcOn'),
                 ('noncomputable def', 'toggleComponent'), ('noncomputable def', 'stageRecord'), ('def', 'StageAnchorFree')]:
    a, b = body(src, kw, name), body(probe, kw, name)
    report(f'{kw} {name}: the module definition is the §9 probe\'s, character for character after whitespace '
           f'normalisation ({len(a)} characters)', a == b)
print('4. blank forms:')
def blankify_printed(t):
    imp = '{σ₀ : TurmiteLean.Parity.SymbolField} '
    alone, grouped = '∀ (hb : TurmiteLean.Parity.BlockAligned σ₀), ', '(hb : TurmiteLean.Parity.BlockAligned σ₀) '
    assert t.count(imp) == 1, t[:200]
    t = t.replace(imp, '')
    if t.count(alone) == 1:
        t = t.replace(alone, '')
    else:
        assert t.count(grouped) == 1, t[:300]
        t = t.replace(grouped, '')
    t = t.replace('σ₀', 'TurmiteLean.Parity.blank')
    return re.sub(r'\bhb\b', 'TurmiteLean.Parity.blank_blockAligned', t)
def blankify_source(t):
    assert t.count('(hb : BlockAligned σ₀) ') == 1, t[:200]
    t = t.replace('(hb : BlockAligned σ₀) ', '').replace('σ₀', 'blank')
    return re.sub(r'\bhb\b', 'blank_blockAligned', t)
report('blank_traceDX_input_twin == traceDX_input_twin with {σ₀ : SymbolField} and (hb : BlockAligned σ₀) removed, '
       'σ₀ := blank, hb := blank_blockAligned (printed statements)',
       P['blank_traceDX_input_twin'] == blankify_printed(P['traceDX_input_twin']))
report('the same on the module sources', signature('blank_traceDX_input_twin') == blankify_source(signature('traceDX_input_twin')))
R_sem = 'observeArcs blank i'
o_sem = 'actualRotorOracle blank blank_blockAligned i (observeArcs blank i)'
ov_sem = 'actualVisOracle blank blank_blockAligned i (observeArcs blank i).erase'
sb, sc = split(signature('blank_semantic_request_twin')); bb, bc = split(signature('blank_traceDX_input_twin'))
exp_c = bc.replace('= R ∧', '= ' + R_sem + ' ∧').replace('¬ R.Material', '¬ (' + R_sem + ').Material') \
    .replace('¬ R.erase.NDom', '¬ (' + R_sem + ').erase.NDom').replace(', o x =', ', ' + o_sem + ' x =') \
    .replace(', ov u =', ', ' + ov_sem + ' u =')
report('blank_semantic_request_twin: its conclusion is that of blank_traceDX_input_twin with R, o, ov := the semantic '
       'record and the actual oracles', norm(sc) == norm(exp_c))
hin_s = [g for g in binders(sb) if g.startswith('(hin :')]; hin_b = [g for g in binders(bb) if g.startswith('(hin :')]
expect = hin_b[0].replace('traceDX R o ov ', f'traceDX ({R_sem}) ({o_sem}) ({ov_sem}) ')
report('blank_semantic_request_twin: its request premise is that of blank_traceDX_input_twin with R, o, ov := the '
       'semantic record and the actual oracles', len(hin_s) == 1 and len(hin_b) == 1 and norm(hin_s[0]) == norm(expect))
bad = [g for g in binders(sb) if re.search(r'RealisesArcs|RotorOracleCorrect|VisOracleCorrect', g)]
report('blank_semantic_request_twin: no binder mentions RealisesArcs, RotorOracleCorrect or VisOracleCorrect', not bad)
extra = [g for g in binders(sb) if g.startswith('(h') and not g.startswith('(hin :')]
report('blank_semantic_request_twin: the emitted request is its only hypothesis', not extra)
print('5. hypothesis discipline (binder groups of the sources):')
decls = []
for m, text in mods.items():
    for mm in re.finditer(r'(?m)^(theorem|noncomputable def|def) ([\w.\'τ]+)', text):
        decls.append((m, mm.group(1), mm.group(2)))
sigs = {}
for m, kw, n in decls:
    sig = signature_in(mods[m], n, kw)[0]
    b = split(sig)[0] if kw == 'theorem' else sig
    sigs[n] = (m, binders(b))
def having(pat):
    return sorted(n for n, (m, bs) in sigs.items() if any(re.search(pat, g) for g in bs))
ct_b = [re.match(r'^[({]\s*([^:]+?)\s*:', g).group(1) for g in sigs['certified_twin'][1]]
report(f'certified_twin binders: {ct_b} (expected σ, V, o, C, p, hK — no origin-exclusion, unvisited-zero or record '
       'premise)', ct_b == ['σ', 'V', 'o', 'C', 'p', 'hK'] and
       any(g == '(hK : StageAnchorFree σ V p)' for g in sigs['certified_twin'][1]))
vis_expected = sorted(['traceDX_input_stageAnchorFree', 'traceDX_input_twin_record', 'traceDX_input_twin_certificate',
                       'traceDX_input_twin_certificate_odd', 'traceDX_input_twin_answer', 'traceDX_input_twin',
                       'twin_visOracle', 'blank_traceDX_input_twin'])
report(f'VisOracleCorrect exactly in {having(r"VisOracleCorrect")}', having(r'VisOracleCorrect') == vis_expected)
report(f'"% 2 = 1" exactly in {having(r"% 2 = 1")}', having(r'% 2 = 1') == ['traceDX_input_twin_certificate_odd'])
report(f'AnswerCorrect exactly in {having(r"\bAnswerCorrect\b")}', having(r'\bAnswerCorrect\b') == ['traceDX_input_twin_answer'])
none_pat = r'ReflInvariant|ValidContext|CurveCache\.Sound|AnswersCorrectOn|VecCorrect|CompCorrect'
report(f'ReflInvariant, ValidContext, CurveCache.Sound, AnswersCorrectOn, VecCorrect, CompCorrect in no binder: {having(none_pat)}',
       having(none_pat) == [])
cert_level = sorted(n for n, (m, bs) in sigs.items() if m in ('StageRecord', 'ComponentToggle')
                    and any(re.search(r'lapIter|BlockAligned|historyParity|\bW\b|returnTime|Correct|RealisesArcs', g) for g in bs))
report(f'no binder of StageRecord or ComponentToggle mentions lapIter, BlockAligned, historyParity, W, returnTime or a '
       f'correctness/realisation predicate: {cert_level}',
       cert_level == [])
print('declarations checked for hypotheses:', len(sigs))
print('ALL CORRESPONDENCE CHECKS PASSED' if ok else 'SOME CORRESPONDENCE CHECK FAILED')
