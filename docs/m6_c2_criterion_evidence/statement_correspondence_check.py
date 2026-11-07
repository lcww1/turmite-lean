"""Correspondence checks of the m6-c2-criterion statements (reads repository files only).

This mechanical check SUPPLEMENTS, and does not replace, the reading of the theorem statements and proofs in
docs/m6_c2_criterion_report.md: it confirms that the printed statements of the verifier run and the sources say what
the report says they say. It ends with sys.exit(0 if ok else 1): a failed check gives a nonzero exit status.

All paths are relative to ONE root, the environment variable CORRESPONDENCE_ROOT (default: the repository), so the
negative controls can run this same script on scratch copies of the data.

Data: the printed statements docs/m6_c2_criterion_evidence/theorem_statements.txt, the prior evidence's printed
statements docs/m6_finite_observations_evidence/theorem_statements.txt (for the reviewed blocks), the conformance probe
output docs/m6_c2_criterion_evidence/appendix_c_conformance.txt (Lean's own printing of the copied Appendix C
expressions), Appendix C of docs/m6_finite_reduction_audit_report.md (lines 505-509 and 512-521, read from the file),
the four new modules TurmiteLean/Parity/{StageCongruence,CandidateCriterion,CriterionFinite,CriterionObservation}.lean
and docs/m6_current_data_determination_report.md.

Normalisation of printed statements (PS): whitespace runs become one space; the qualifying prefixes
"TurmiteLean.Parity." and "TurmiteLean." are dropped. Section (a) compares with Appendix C in two ways: (a1) EXACTLY,
the printed statement against Lean's printing of the Appendix C expression copied from the audit report (both printed
by the same printer, so binder sugar and parenthesisation agree); (a2) coarsely, the RAW Appendix C text against the
printed statement after dropping the `#check (`...`)` wrapper, the prefixes, all whitespace and all parentheses (the
printer omits redundant ones; grouping is pinned by (a1) and by the type-level conformance probe), and the binder type
of the subtype sugar ({c : Cell // ...} printed { c // ... }).

(a) Appendix C; (b) no additional hypothesis (exact printed statements of the whole reverse chain; every premise of
every chain lemma is one of hR, ho, hV and the four comparisons, in that order; no candidate-realisation,
candidate-oracle, global-rotor, record-equality, j = i or oddness premise before a conclusion); (c) the
dependent-domain proof order, read in the SOURCE (step order 1-8, each step's citations, the π step citing the
Π-domain step before the π comparison, blankness only in step 1); (d) timestamps; (e) the finite-list theorems;
(f) the completed-observation corollary; (g) the reviewed blocks byte-identical to the prior evidence's; (h) the
append-only determination report; (i) scope sentences, imports, no placeholder or evaluator."""
import hashlib, os, re, sys
from pathlib import Path
root = Path(os.environ.get('CORRESPONDENCE_ROOT', '/Users/liamwelsh/Claude/turmite-lean'))
modules = ('StageCongruence', 'CandidateCriterion', 'CriterionFinite', 'CriterionObservation')
mods = {m: (root/f'TurmiteLean/Parity/{m}.lean').read_text(encoding='utf-8') for m in modules}
src = '\n'.join(mods.values())
norm = lambda t: re.sub(r'\s+', ' ', t).strip()
strip = lambda t: t.replace('TurmiteLean.Parity.', '').replace('TurmiteLean.', '')
ok = True; npass = 0; nfail = 0
def report(label, cond):
    global ok, npass, nfail
    print(f'{"PASS" if cond else "FAIL"}  {label}')
    ok &= bool(cond)
    if cond: npass += 1
    else: nfail += 1
def raw_blocks(path):
    out = {}; cur = None
    for line in path.read_text(encoding='utf-8').splitlines():
        m = re.match(r'^@?TurmiteLean\.Parity\.(\S+) :(.*)$', line)
        if m and not line.startswith(' '):
            cur = m.group(1); out[cur] = [line]
        else:
            out[cur].append(line)
    return out
EV = root/'docs/m6_c2_criterion_evidence'
RB = raw_blocks(EV/'theorem_statements.txt')
PS = {k: strip(norm(' '.join([re.match(r'^@?TurmiteLean\.Parity\.\S+ :(.*)$', v[0]).group(1)] + v[1:])))
      for k, v in RB.items()}
def body(name, keyword='theorem'):
    """The source text of a declaration: from its keyword line to the next blank line (docstrings excluded)."""
    m = re.search(r'(?m)^(?:noncomputable )?' + keyword + r' ' + re.escape(name) + r'(?=[\s(\[{:])', src)
    assert m, name
    rest = src[m.start():]
    end = re.search(r'\n\n', rest)
    return norm(rest[:end.start()] if end else rest)
def proof(name, keyword='theorem'):
    b = body(name, keyword)
    return b.split(':=', 1)[1] if ':=' in b else ''
def top_split(s):
    """Split a normalised statement at its top-level ' → ' (outside every bracket)."""
    depth = 0; parts = []; last = 0; i = 0
    while i < len(s):
        ch = s[i]
        if ch in '([{⟨': depth += 1
        elif ch in ')]}⟩': depth -= 1
        elif depth == 0 and s.startswith(' → ', i):
            parts.append(s[last:i]); last = i + 3; i += 3; continue
        i += 1
    parts.append(s[last:])
    return parts
def premises_conclusion(s, binder):
    """After the leading binder, the premises are the top-level arrow segments before the first segment that is itself
    an unparenthesised ∀ / ∃ (or before the last segment); the rest is the conclusion."""
    assert s.startswith(binder + ' '), s[:120]
    parts = top_split(s[len(binder) + 1:])
    k = next((n for n, p in enumerate(parts) if p.startswith('∀ ') or p.startswith('∃ ')), len(parts) - 1)
    return parts[:k], ' → '.join(parts[k:])
BIND = '∀ (i j : Nat) (R : StoredArcState) (o : { c // ¬R.Material c } → Rotor),'
HR = 'RealisesArcs R blank i'
HO = 'RotorOracleCorrect blank blank_blockAligned i R o'
HV = 'visitedIter j blank emptyVisited = visitedIter i blank emptyVisited'
C1 = '(∀ (x : Cell), visitedIter i blank emptyVisited x = true → R.rotorLookup o x = rotorOf (lapIter j blank x))'
C2 = '(∀ (x : Cell), visitCount (lapIter j blank) x = 1 → (R.F0 x ↔ Exchanged (lapIter j blank) x))'
C3 = '(∀ (x : Cell), visitCount (lapIter (j + 1) blank) x = 1 → (R.F1 x ↔ Exchanged (lapIter (j + 1) blank) x))'
C4 = ('(∀ (x : Cell), (observeArcs blank j).erase.PiDom x → ∀ (hx : R.erase.PiDom x), '
      'R.π ⟨x, hx⟩ = parity (lapIter j blank x))')
H = [HR, HO, HV, C1, C2, C3, C4]
HNAMES = ['hR', 'ho', 'hV', 'rotor comparison', 'F0 comparison', 'F1 comparison', 'π comparison']
RHS = f'{C1} ∧ {C2} ∧ {C3} ∧ {C4[1:-1]}'
def chain(k, concl): return BIND + ' ' + ' → '.join(H[:k] + [concl])
AUDIT = (root/'docs/m6_finite_reduction_audit_report.md').read_text(encoding='utf-8').split('\n')
APPX = {'stageRecord_congr': AUDIT[504:509], 'candidateCriterion': AUDIT[511:521]}
# ---------------------------------------------------------------------------------------------------------------
print('(a) Appendix C: the printed statements of stageRecord_congr and candidateCriterion are the L7\' and L7\'\' expressions')
for n, blk in APPX.items():
    report(f'{n}: Appendix C block read from the audit report starts with "open TurmiteLean TurmiteLean.Parity in" then "#check ("',
           blk[0] == 'open TurmiteLean TurmiteLean.Parity in' and blk[1].startswith('#check (') and blk[-1].endswith(')'))
conf = (EV/'appendix_c_conformance.txt').read_text(encoding='utf-8')
psrc = conf.split('===== probe source =====\n', 1)[1].split('===== lean output =====\n', 1)[0]
lout = conf.split('===== lean output =====\n', 1)[1].split('===== exit status =====\n', 1)[0]
lexit = conf.split('===== exit status =====\n', 1)[1].strip()
report(f'conformance probe exit status: {lexit!r} (expected exit=0)', lexit == 'exit=0')
report('conformance probe output: no error or warning line', not re.search(r'error|warning', lout))
for n, blk in APPX.items():
    report(f'conformance probe source contains the Appendix C block of {n} verbatim (as read from the audit report)',
           '\n'.join(blk) + '\n' in psrc)
    ex = ['example : ' + blk[1][len('#check '):]] + blk[2:-1] + [blk[-1] + ' :=', '  TurmiteLean.Parity.' + n]
    report(f'conformance probe: example typed by the Appendix C expression of {n}, proved by the BARE name',
           blk[0] + '\n' + '\n'.join(ex) + '\n' in psrc)
printed = []; cur = []
for line in lout.splitlines():
    if line.startswith("'TurmiteLean.Parity."):
        continue
    cur.append(line)
    if line.endswith(' : Prop'):
        printed.append(norm(' '.join(cur))[:-len(' : Prop')]); cur = []
report(f'conformance probe output: two printed propositions (got {len(printed)})', len(printed) == 2)
for n, pr in zip(APPX, printed):
    report(f'(a1) {n}: printed statement == Lean\'s printing of the copied Appendix C expression (exact)', PS.get(n) == pr)
def coarse(t):
    t = strip(t)
    t = re.sub(r'\s+', '', t)
    t = t.replace('(', '').replace(')', '')
    return re.sub(r'\{(\w+):[^/{}]*//', r'{\1//', t)
for n, blk in APPX.items():
    raw = '\n'.join(blk[1:])[len('#check ('):-1]
    report(f'(a2) {n}: raw Appendix C text == printed statement after the coarse normalisation', coarse(raw) == coarse(PS.get(n, '')))
for n in APPX:
    report(f'#print axioms of {n} in the probe: [propext, Classical.choice, Quot.sound]',
           f"'TurmiteLean.Parity.{n}' depends on axioms: [propext, Classical.choice, Quot.sound]" in lout)
# ---------------------------------------------------------------------------------------------------------------
print('(b) no additional hypothesis: exact printed statements; every premise of the reverse chain is one of the seven')
SC = ("∀ (σ σ' : SymbolField) (V : Cell → Bool), tiling σ' = tiling σ → Exchanged σ' = Exchanged σ → "
      "Exchanged (lapSymbols σ') = Exchanged (lapSymbols σ) → ")
exact_b = {
  'stageRecord_congr': SC + "(∀ (x : Cell), (stageRecord σ V).erase.PiDom x → parity (σ' x) = parity (σ x)) → stageRecord σ' V = stageRecord σ V",
  'stageRecord_congr_piDom': SC + "∀ (x : Cell), (stageRecord σ' V).erase.PiDom x ↔ (stageRecord σ V).erase.PiDom x",
  'candidateCriterion': BIND + ' ' + ' → '.join(H[:3]) + ' → (RealisesArcs R blank j ∧ RotorOracleCorrect blank blank_blockAligned j R o ↔ ' + RHS + ')',
  'criterion_forward': BIND + ' RealisesArcs R blank j → RotorOracleCorrect blank blank_blockAligned j R o → ' + RHS,
}
CHAIN = [  # (name, number of the seven hypotheses taken, conclusion)  — in the commission's order
  ('criterion_rotor_eq', 4, '∀ (x : Cell), rotorOf (lapIter j blank x) = rotorOf (lapIter i blank x)'),
  ('criterion_tiling_eq', 4, 'tiling (lapIter j blank) = tiling (lapIter i blank)'),
  ('criterion_visitCount_eq', 4, 'visitCount (lapIter j blank) = visitCount (lapIter i blank)'),
  ('criterion_onGamma_eq', 4, 'OnGamma (lapIter j blank) = OnGamma (lapIter i blank)'),
  ('criterion_exchanged_eq', 5, 'Exchanged (lapIter j blank) = Exchanged (lapIter i blank)'),
  ('criterion_tiling_lap_eq', 5, 'tiling (lapSymbols (lapIter j blank)) = tiling (lapSymbols (lapIter i blank))'),
  ('criterion_tiling_succ_eq', 5, 'tiling (lapIter (j + 1) blank) = tiling (lapIter (i + 1) blank)'),
  ('criterion_visitCount_lap_eq', 5, 'visitCount (lapSymbols (lapIter j blank)) = visitCount (lapSymbols (lapIter i blank))'),
  ('criterion_visitCount_succ_eq', 5, 'visitCount (lapIter (j + 1) blank) = visitCount (lapIter (i + 1) blank)'),
  ('criterion_exchanged_succ_eq', 6, 'Exchanged (lapIter (j + 1) blank) = Exchanged (lapIter (i + 1) blank)'),
  ('criterion_exchanged_lap_eq', 6, 'Exchanged (lapSymbols (lapIter j blank)) = Exchanged (lapSymbols (lapIter i blank))'),
  ('criterion_arcs_eq', 6, '(observeArcs blank j).arcs0 = (observeArcs blank i).arcs0 ∧ (observeArcs blank j).arcsAtt = '
   '(observeArcs blank i).arcsAtt ∧ (observeArcs blank j).arcs1 = (observeArcs blank i).arcs1 ∧ '
   '(observeArcs blank j).arcsFos = (observeArcs blank i).arcsFos'),
  ('criterion_piDom_iff', 6, '∀ (x : Cell), (observeArcs blank j).erase.PiDom x ↔ (observeArcs blank i).erase.PiDom x'),
  ('criterion_piDom_iff_record', 6, '∀ (x : Cell), (observeArcs blank j).erase.PiDom x ↔ R.erase.PiDom x'),
  ('criterion_parity_eq', 7, '∀ (x : Cell), (stageRecord (lapIter i blank) (visitedIter i blank emptyVisited)).erase.PiDom x → '
   'parity (lapIter j blank x) = parity (lapIter i blank x)'),
  ('criterion_stageRecord_eq', 7, 'stageRecord (lapIter j blank) (visitedIter i blank emptyVisited) = '
   'stageRecord (lapIter i blank) (visitedIter i blank emptyVisited)'),
  ('criterion_observeArcs_eq', 7, 'observeArcs blank j = observeArcs blank i'),
  ('criterion_realises', 7, 'RealisesArcs R blank j'),
  ('criterion_rotorOracleCorrect', 4, 'RotorOracleCorrect blank blank_blockAligned j R o'),
  ('candidateCriterion_reverse', 7, 'RealisesArcs R blank j ∧ RotorOracleCorrect blank blank_blockAligned j R o'),
]
for n, e in exact_b.items():
    report(f'{n}: printed statement exactly as expected', PS.get(n) == e)
FORBIDDEN = [(r'RealisesArcs R blank j\b', 'candidate realisation'),
             (r'RotorOracleCorrect blank blank_blockAligned j\b', 'candidate oracle correctness'),
             (r'VisOracleCorrect', 'a visitedness-oracle premise'),
             (r'rotorOf \(lapIter j blank x\) = rotorOf \(lapIter i blank x\)', 'global rotor-field equality'),
             (r'tiling \(lapIter j blank\) = tiling', 'tiling equality'),
             (r'Exchanged \(lapIter j blank\) = Exchanged', 'exchange-set equality'),
             (r'observeArcs blank j =|= observeArcs blank', 'record equality'),
             (r'stageRecord [^→]* = stageRecord', 'stage-record equality'), (r'\bR = ', 'record equality'),
             (r'\bj = i\b|\bi = j\b', 'j = i'), (r'% 2', 'an oddness premise')]
for n, k, concl in CHAIN:
    report(f'{n}: printed statement exactly the first {k} of (hR, ho, hV, rotor, F0, F1, π comparisons) and its conclusion',
           PS.get(n) == chain(k, concl))
    if n not in PS:
        report(f'{n}: printed', False); continue
    prem, con = premises_conclusion(PS[n], BIND)
    report(f'{n}: premises before the conclusion are exactly {HNAMES[:k]} ({len(prem)} found)', prem == H[:k])
    bad = [(p[:70], why) for p in prem for pat, why in FORBIDDEN if re.search(pat, p)]
    report(f'{n}: no illicit premise before the conclusion (candidate realisation/oracle, global rotor, record, j = i, oddness): {bad}', not bad)
prem, con = premises_conclusion(PS.get('candidateCriterion_reverse', BIND + ' x'), BIND)
report('candidateCriterion_reverse: the conclusion is exactly candidate realisation ∧ oracle correctness at j',
       con == 'RealisesArcs R blank j ∧ RotorOracleCorrect blank blank_blockAligned j R o')
prem, con = premises_conclusion(PS.get('candidateCriterion', BIND + ' x'), BIND)
report(f'candidateCriterion: exactly three premises hR, ho, hV ({len(prem)} found)', prem == H[:3])
prem, con = premises_conclusion(PS.get('stageRecord_congr', "∀ (σ σ' : SymbolField) (V : Cell → Bool), x"), "∀ (σ σ' : SymbolField) (V : Cell → Bool),")
report(f'stageRecord_congr: exactly four hypotheses ({len(prem)} found), no actual-return / blank / oddness / certificate / reflection one',
       len(prem) == 4 and not re.search(r'blank|lapIter|RealisesArcs|% 2|Certificate|Refl|BlockAligned|W ', ' '.join(prem)))
# ---------------------------------------------------------------------------------------------------------------
print('(c) the dependent-domain proof order, read in the source of CandidateCriterion.lean')
cc = mods['CandidateCriterion']
pos = []
for n, _, _ in CHAIN:
    m = re.search(r'(?m)^theorem ' + re.escape(n) + r' ', cc)
    pos.append(m.start() if m else -1)
report('the chain lemmas are declared in the commission\'s order (rotor fields → tilings/counts → exchange sets → next '
       'tilings/counts → next exchange sets → arc fields and Π-domains → parities on Π → congruence, bridge, characterisation, '
       'oracle correctness → the reverse package)', all(p >= 0 for p in pos) and pos == sorted(pos))
cites = {
  'criterion_rotor_eq': ['rotorLookup_correct', 'W_returnTime_symbols blank blank_blockAligned i', 'W_returnTime_visited blank blank_blockAligned i',
                         'W_returnTime_visited blank blank_blockAligned j, hV', 'unvisited_symbols_start blank', 'h1 x hx'],
  'criterion_tiling_eq': ['tiling_eq_of_rotor', 'criterion_rotor_eq'],
  'criterion_visitCount_eq': ['visitCount_eq_of_tiling', 'criterion_tiling_eq'],
  'criterion_onGamma_eq': ['onGamma_eq_of_tiling', 'criterion_tiling_eq'],
  'criterion_exchanged_eq': ['criterion_visitCount_eq', 'visitCount_cases (lapIter j blank)', 'not_exchanged_of_zero', 'exchanged_iff', 'h2 x hone', 'hR.F0'],
  'criterion_tiling_lap_eq': ['tiling_lap_eq_of', 'criterion_tiling_eq', 'criterion_exchanged_eq'],
  'criterion_tiling_succ_eq': ["lapIter_succ' j blank", "lapIter_succ' i blank", 'criterion_tiling_lap_eq'],
  'criterion_visitCount_lap_eq': ['visitCount_eq_of_tiling', 'criterion_tiling_lap_eq'],
  'criterion_visitCount_succ_eq': ['visitCount_eq_of_tiling', 'criterion_tiling_succ_eq'],
  'criterion_exchanged_succ_eq': ['criterion_visitCount_succ_eq', 'visitCount_cases (lapIter (j + 1) blank)', 'not_exchanged_of_zero', 'exchanged_iff', 'h3 x hone', 'hR.F1'],
  'criterion_exchanged_lap_eq': ["lapIter_succ' j blank", 'criterion_exchanged_succ_eq'],
  'criterion_arcs_eq': ['criterion_tiling_eq', 'criterion_exchanged_eq', 'criterion_tiling_succ_eq', 'criterion_exchanged_succ_eq',
                        'criterion_onGamma_eq', 'onCompanion_eq_of ht hE', 'onGamma_eq_of_tiling ht1', 'onCompanion_eq_of ht1 hE1'],
  'criterion_piDom_iff': ['criterion_arcs_eq', 'rw [e0, e1, eF]'],
  'criterion_piDom_iff_record': ['criterion_piDom_iff', 'piDom_iff'],
  'criterion_parity_eq': ['observeArcs_eq_stageRecord blank i', 'criterion_piDom_iff', 'hR.piDom_iff', 'h4 x hxj hxR', 'hR.π x hxR'],
  'criterion_stageRecord_eq': ['stageRecord_congr', 'criterion_tiling_eq', 'criterion_exchanged_eq', 'criterion_exchanged_lap_eq', 'criterion_parity_eq'],
  'criterion_observeArcs_eq': ['observeArcs_eq_stageRecord blank j', 'observeArcs_eq_stageRecord blank i', 'hV', 'criterion_stageRecord_eq'],
  'criterion_realises': ['realisesArcs_iff_eq', 'eq_observeArcs', 'criterion_observeArcs_eq'],
  'criterion_rotorOracleCorrect': ['ho c', 'W_returnTime_symbols', 'criterion_rotor_eq'],
  'candidateCriterion_reverse': ['criterion_realises', 'criterion_rotorOracleCorrect'],
  'candidateCriterion': ['criterion_forward', 'candidateCriterion_reverse'],
  'criterion_forward': ['rotorLookup_correct', 'hRj.F0', 'hRj.F1', 'hRj.π', 'W_returnTime_symbols blank blank_blockAligned j'],
}
for n, cs in cites.items():
    p = proof(n)
    missing = [c for c in cs if c not in p]
    report(f'{n}: its proof cites {cs}', not missing)
pp = proof('criterion_parity_eq')
report('the π step derives candidate-domain membership from step 6 (criterion_piDom_iff) BEFORE applying the π comparison h4',
       'criterion_piDom_iff' in pp and 'h4 x hxj' in pp and pp.index('criterion_piDom_iff') < pp.index('h4 x hxj'))
pa = proof('criterion_arcs_eq')
report('step 6 derives the arc fields from steps 2-5 only (no π comparison h4, no parity)', 'h4' not in pa and 'parity' not in pa)
ub = [n for n in re.findall(r'(?m)^theorem (\S+)', src) if 'unvisited_symbols_start' in proof(n)]
report(f'blankness (unvisited_symbols_start) enters exactly one proof, step 1: {ub}', ub == ['criterion_rotor_eq'])
p = proof('stageRecord_congr')
report("stageRecord_congr: through StoredArcState.mk_congr, the arc fields (onGamma_eq_of_tiling, onCompanion_eq_of, the lapped "
       "tiling by tiling_lap_eq_of) substituted before the π bullet (hπ)",
       'StoredArcState.mk_congr' in p and 'tiling_lap_eq_of h hE' in p and 'visitCount_eq_of_tiling' in p and
       all(t in p and p.index(t) < p.index('hπ x hx') for t in ('onGamma_eq_of_tiling h', 'onCompanion_eq_of h hE', 'onCompanion_eq_of h1 hE1')))
p = proof('stageRecord_congr_piDom')
report('stageRecord_congr_piDom: the Π-domains from the three arc fields alone (no parity hypothesis in the statement)',
       'rw [e0, e1, eF]' in p and 'parity' not in PS.get('stageRecord_congr_piDom', 'parity'))
decl_text = ' '.join(body(n) for n in re.findall(r'(?m)^theorem (\S+)', mods['CandidateCriterion']))
report('no j = i and no oddness anywhere in the declarations of CandidateCriterion.lean (statements and proofs)',
       not re.search(r'\bj = i\b|\bi = j\b|% 2', decl_text))
# ---------------------------------------------------------------------------------------------------------------
print('(d) timestamps: rotor and π comparisons at T_j; F0 at stage j; F1 and the fossil geometry at stage j + 1')
c = PS.get('candidateCriterion', '')
report('candidateCriterion: the rotor comparison reads lapIter j blank', 'R.rotorLookup o x = rotorOf (lapIter j blank x)' in c)
report('candidateCriterion: the F0 comparison at the cells passed once at stage j', 'visitCount (lapIter j blank) x = 1 → (R.F0 x ↔ Exchanged (lapIter j blank) x)' in c)
report('candidateCriterion: the F1 comparison at the cells passed once at stage j + 1 (lapIter (j + 1) blank)',
       'visitCount (lapIter (j + 1) blank) x = 1 → (R.F1 x ↔ Exchanged (lapIter (j + 1) blank) x)' in c)
report('candidateCriterion: the π comparison on (observeArcs blank j).erase.PiDom against parity (lapIter j blank x)',
       '(observeArcs blank j).erase.PiDom x → ∀ (hx : R.erase.PiDom x), R.π ⟨x, hx⟩ = parity (lapIter j blank x)' in c)
mine = [n for n in PS if n in set(re.findall(r'(?m)^(?:theorem|def) (\S+)', src))]
wrong = [n for n in mine if re.search(r'parity \(lapIter \(j \+ 1\)|R\.F1 x ↔ Exchanged \(lapIter j blank\)|R\.F0 x ↔ Exchanged \(lapIter \(j \+ 1\)', PS[n])]
report(f'no new statement reads π at j + 1, F1 at stage j or F0 at stage j + 1: {wrong}', not wrong)
report('step 6: the fossil arcs (arcsFos) of the candidate are compared in the tiling of the stage j + 1',
       'arcsOf (tiling (lapIter (j + 1) blank)) (OnCompanion (lapIter (j + 1) blank))' in body('criterion_arcs_eq'))
nsucc = {m: t.count("lapIter_succ'") for m, t in mods.items()}
report(f"lapIter_succ' is used for the next-stage timestamp in the sources: {nsucc}",
       nsucc['CandidateCriterion'] >= 4 and nsucc['CriterionFinite'] >= 1)
# ---------------------------------------------------------------------------------------------------------------
print('(e) the finite-list reformulation: exact presentations, the list form, invariance')
PRES = ['(∀ (x : Cell), visitedIter i blank emptyVisited x = true ↔ x ∈ L)',
        '(∀ (x : Cell), visitCount (lapIter j blank) x = 1 ↔ x ∈ L1)',
        '(∀ (x : Cell), visitCount (lapIter (j + 1) blank) x = 1 ↔ x ∈ L2)',
        '(∀ (x : Cell), (observeArcs blank j).erase.PiDom x ↔ x ∈ LPi)']
P4 = ' → '.join(PRES)
EXI = ' ∧ '.join(PRES[:3] + [PRES[3][1:-1]])
exact_e = {
  'exists_visited_list': '∀ (i : Nat), ∃ L, ∀ (x : Cell), visitedIter i blank emptyVisited x = true ↔ x ∈ L',
  'exists_nodup_visited_list': '∀ (i : Nat), ∃ L, L.Nodup ∧ ∀ (x : Cell), visitedIter i blank emptyVisited x = true ↔ x ∈ L',
  'exists_countOne_list': '∀ (j : Nat), ∃ L, ∀ (x : Cell), visitCount (lapIter j blank) x = 1 ↔ x ∈ L',
  'exists_countOne_next_list': '∀ (j : Nat), ∃ L, ∀ (x : Cell), visitCount (lapIter (j + 1) blank) x = 1 ↔ x ∈ L',
  'exists_piDom_list': '∀ (j : Nat), ∃ L, ∀ (x : Cell), (observeArcs blank j).erase.PiDom x ↔ x ∈ L',
  'piDom_companionCell_succ': '∀ (j : Nat) (x : Cell), (observeArcs blank j).erase.PiDom x → CompanionCell (lapIter (j + 1) blank) x',
  'exists_list_of_finitePorts': '∀ {P : Cell → Prop}, FinitePorts { x // P x } → ∃ L, ∀ (x : Cell), P x → x ∈ L',
  'exists_exact_list_of_cover': "∀ {P : Cell → Prop} (L : List Cell), (∀ (x : Cell), P x → x ∈ L) → ∃ L', ∀ (x : Cell), P x ↔ x ∈ L'",
  'CriterionLists': '(R : StoredArcState) → ({ c // ¬R.Material c } → Rotor) → Nat → List Cell → List Cell → List Cell → List Cell → Prop',
  'criterionLists_iff': '∀ (i j : Nat) (R : StoredArcState) (o : { c // ¬R.Material c } → Rotor) (L L1 L2 LPi : List Cell), '
                        + P4 + ' → (CriterionLists R o j L L1 L2 LPi ↔ ' + RHS + ')',
  'candidateCriterion_lists': BIND + ' ' + ' → '.join(H[:3]) + ' → ∀ (L L1 L2 LPi : List Cell), ' + P4 +
                              ' → (RealisesArcs R blank j ∧ RotorOracleCorrect blank blank_blockAligned j R o ↔ CriterionLists R o j L L1 L2 LPi)',
  'exists_criterion_lists': '∀ (i j : Nat), ∃ L L1 L2 LPi, ' + EXI,
  'candidateCriterion_exists_lists': BIND + ' ' + ' → '.join(H[:3]) + ' → ∃ L L1 L2 LPi, ' + ' ∧ '.join(PRES) +
                                     ' ∧ (RealisesArcs R blank j ∧ RotorOracleCorrect blank blank_blockAligned j R o ↔ CriterionLists R o j L L1 L2 LPi)',
  'criterionLists_congr': "∀ (R : StoredArcState) (o : { c // ¬R.Material c } → Rotor) (j : Nat) {L L' L1 L1' L2 L2' LPi LPi' : List Cell}, "
                          "(∀ (x : Cell), x ∈ L ↔ x ∈ L') → (∀ (x : Cell), x ∈ L1 ↔ x ∈ L1') → (∀ (x : Cell), x ∈ L2 ↔ x ∈ L2') → "
                          "(∀ (x : Cell), x ∈ LPi ↔ x ∈ LPi') → (CriterionLists R o j L L1 L2 LPi ↔ CriterionLists R o j L' L1' L2' LPi')",
  'criterionLists_perm': "∀ (R : StoredArcState) (o : { c // ¬R.Material c } → Rotor) (j : Nat) {L L' L1 L1' L2 L2' LPi LPi' : List Cell}, "
                         "L.Perm L' → L1.Perm L1' → L2.Perm L2' → LPi.Perm LPi' → (CriterionLists R o j L L1 L2 LPi ↔ CriterionLists R o j L' L1' L2' LPi')",
  'mem_cons_iff_of_mem': '∀ {y : Cell} {L : List Cell}, y ∈ L → ∀ (x : Cell), x ∈ y :: L ↔ x ∈ L',
}
DUPB = '∀ (R : StoredArcState) (o : { c // ¬R.Material c } → Rotor) (j : Nat) {y : Cell} {L L1 L2 LPi : List Cell}, '
for n, lst, args in [('criterionLists_dup', 'L', '(y :: L) L1 L2 LPi'), ('criterionLists_dup_countOne', 'L1', 'L (y :: L1) L2 LPi'),
                     ('criterionLists_dup_countOne_next', 'L2', 'L L1 (y :: L2) LPi'), ('criterionLists_dup_piDom', 'LPi', 'L L1 L2 (y :: LPi)')]:
    exact_e[n] = DUPB + f'y ∈ {lst} → (CriterionLists R o j {args} ↔ CriterionLists R o j L L1 L2 LPi)'
for n, e in exact_e.items():
    report(f'{n}: printed statement exactly as expected', PS.get(n) == e)
dl = body('CriterionLists', 'def')
report('CriterionLists: the four comparisons of L7\'\' over the four lists (rotor at T_j, F0 at j, F1 at j + 1, π at T_j)',
       all(t in dl for t in ['(∀ x ∈ L, R.rotorLookup o x = rotorOf (lapIter j blank x))', '(∀ x ∈ L1, (R.F0 x ↔ Exchanged (lapIter j blank) x))',
                             '(∀ x ∈ L2, (R.F1 x ↔ Exchanged (lapIter (j + 1) blank) x))',
                             '(∀ x ∈ LPi, ∀ hx : R.erase.PiDom x, R.π ⟨x, hx⟩ = parity (lapIter j blank x))']))
fc = {'exists_visited_list': ['visited_finite blank', 'W_returnTime_visited'],
      'exists_countOne_list': ['originCells_finite', 'finiteOrigin_iter j blank blank_blockAligned.finiteRotorSupport', 'exists_exact_list_of_cover'],
      'piDom_companionCell_succ': ["lapIter_succ' j blank", 'observeArcs_eq_stageRecord blank j', 'stageRecord_piDom'],
      'exists_piDom_list': ['companionCells_finite (lapIter (j + 1) blank)', 'finiteRotorSupport_iter (j + 1) blank blank_blockAligned.finiteRotorSupport',
                            'piDom_companionCell_succ', 'exists_exact_list_of_cover'],
      'exists_nodup_visited_list': ['exists_nodup_presentation'],
      'candidateCriterion_lists': ['candidateCriterion', 'criterionLists_iff'],
      'criterionLists_perm': ['mem_iff', 'criterionLists_congr'],
      'exists_exact_list_of_cover': ['L.filter', 'decide (P x)']}
for n, cs in fc.items():
    p = proof(n)
    report(f'{n}: its proof cites {cs}', all(c in p for c in cs))
report('Π is not assumed finite: exists_piDom_list has no hypothesis (finiteness is derived from the companion cells)',
       PS.get('exists_piDom_list', '').startswith('∀ (j : Nat), ∃ L,'))
oc = [(m, l) for m, t in mods.items() for l in t.splitlines() if 'open Classical' in l]
report(f'classical decidability scoped: exactly one "open Classical in", before exists_exact_list_of_cover in CriterionFinite: {oc}',
       oc == [('CriterionFinite', 'open Classical in')] and
       re.search(r'open Classical in\n/--.*?-/\ntheorem exists_exact_list_of_cover ', mods['CriterionFinite'], re.S) is not None)
# ---------------------------------------------------------------------------------------------------------------
print('(f) the completed-observation corollary: captured data, no new query or transcript')
OBSB = "∀ (i j : Nat) (R : StoredArcState) (o : { c // ¬R.Material c } → Rotor) (ov : { u // ¬R.erase.NDom u } → Bool) (fuel : Nat), "
AUTHI = 'RealisesArcs R blank i → RotorOracleCorrect blank blank_blockAligned i R o → VisOracleCorrect blank blank_blockAligned i R.erase ov → (exploration R ov fuel).queue = [] → '
ROT = '(∀ (p : Cell × Rotor), p ∈ (observation R o ov fuel).rotors → p.snd = rotorOf (lapIter j blank p.fst))'
E = '(exploration R ov fuel).positives'
HE = f'(∀ (x : Cell), visitedIter j blank emptyVisited x = true ↔ x ∈ {E})'
CMP = f'{ROT} ∧ {C2} ∧ {C3} ∧ {C4[1:-1]}'
exact_f = {
  'candidateCriterion_of_observation': OBSB + AUTHI + HE + ' → (RealisesArcs R blank j ∧ RotorOracleCorrect blank blank_blockAligned j R o ∧ '
                                       'VisOracleCorrect blank blank_blockAligned j R.erase ov ↔ ' + CMP + ')',
  'observation_positives_eq_visited': '∀ (i : Nat) (R : StoredArcState) (ov : { u // ¬R.erase.NDom u } → Bool) (fuel : Nat), RealisesArcs R blank i → '
                                      f'VisOracleCorrect blank blank_blockAligned i R.erase ov → (exploration R ov fuel).queue = [] → ∀ (x : Cell), visitedIter i blank emptyVisited x = true ↔ x ∈ {E}',
  'visitedIter_eq_of_positives': '∀ (i j : Nat) (R : StoredArcState) (ov : { u // ¬R.erase.NDom u } → Bool) (fuel : Nat), RealisesArcs R blank i → '
                                 'VisOracleCorrect blank blank_blockAligned i R.erase ov → (exploration R ov fuel).queue = [] → ' + HE +
                                 ' → visitedIter j blank emptyVisited = visitedIter i blank emptyVisited',
  'visOracleCorrect_of_visited_eq': '∀ (i j : Nat) (R : StoredArcState) (ov : { u // ¬R.erase.NDom u } → Bool), VisOracleCorrect blank blank_blockAligned i R.erase ov → '
                                    'visitedIter j blank emptyVisited = visitedIter i blank emptyVisited → VisOracleCorrect blank blank_blockAligned j R.erase ov',
  'rotors_comparison_iff': '∀ (j : Nat) (R : StoredArcState) (o : { c // ¬R.Material c } → Rotor) (ov : { u // ¬R.erase.NDom u } → Bool) (fuel : Nat), '
                           f'(exploration R ov fuel).queue = [] → ({ROT} ↔ ∀ (x : Cell), x ∈ {E} → R.rotorLookup o x = rotorOf (lapIter j blank x))',
  'rotors_comparison_iff_visited': OBSB + 'RealisesArcs R blank i → VisOracleCorrect blank blank_blockAligned i R.erase ov → (exploration R ov fuel).queue = [] → '
                                   f'({ROT} ↔ ∀ (x : Cell), visitedIter i blank emptyVisited x = true → R.rotorLookup o x = rotorOf (lapIter j blank x))',
  'blankLabelSet_iff_criterion': ("∀ (i : Nat) (R : StoredArcState) (o : { c // ¬R.Material c } → Rotor) (ov : { u // ¬R.erase.NDom u } → Bool) (fuel : Nat), "
                                  + AUTHI + '∀ (e : LatticeHalfEdge) (v : Parity), blankLabelSet R o ov e v ↔ ∃ j, j % 2 = 1 ∧ ' + HE + ' ∧ (' + CMP +
                                  ') ∧ historyParity blank blank_blockAligned j e = v'),
}
for n, e in exact_f.items():
    report(f'{n}: printed statement exactly as expected', PS.get(n) == e)
def top_iff_lhs(t):
    """The left-hand side of the top-level ↔ of a (possibly parenthesised) proposition."""
    t = t[1:-1] if t.startswith('(') and t.endswith(')') else t
    depth = 0
    for k, ch in enumerate(t):
        if ch in '([{⟨': depth += 1
        elif ch in ')]}⟩': depth -= 1
        elif depth == 0 and t.startswith(' ↔ ', k): return t[:k]
    return ''
_, con_obs = premises_conclusion(PS.get('candidateCriterion_of_observation', OBSB + 'x'), OBSB[:-1])
lhs = top_iff_lhs(con_obs)
print('   the left-hand side of the corollary:', lhs)
report('candidateCriterion_of_observation: the left-hand side has VisOracleCorrect … j R.erase ov (the full Λ package at j)',
       'VisOracleCorrect blank blank_blockAligned j R.erase ov' in lhs)
report('candidateCriterion_of_observation prints the captured rotors (observation R o ov fuel).rotors and the positives E',
       '(observation R o ov fuel).rotors' in PS.get('candidateCriterion_of_observation', '') and E in PS.get('candidateCriterion_of_observation', ''))
obs_names = ['observation_positives_eq_visited', 'visitedIter_eq_of_positives', 'visOracleCorrect_of_visited_eq', 'rotors_comparison_iff',
             'rotors_comparison_iff_visited', 'candidateCriterion_of_observation', 'blankLabelSet_iff_criterion']
qq = [n for n in obs_names if re.search(r'Query|transcript|AgreesWith|rotorQuestions', PS.get(n, ''))]
report(f'no Query, transcript, AgreesWith or rotorQuestions in the statements of item 5 (no new external query): {qq}', not qq)
foc = {'observation_positives_eq_visited': ['exploration_complete_of blank blank_blockAligned i R ov hR hov fuel hc', 'W_returnTime_visited'],
       'rotors_comparison_iff': ['observation_rotors_eq_of_complete R o ov fuel hc'],
       'visOracleCorrect_of_visited_eq': ['hov u', 'W_returnTime_visited blank blank_blockAligned i', 'W_returnTime_visited blank blank_blockAligned j', 'hV'],
       'candidateCriterion_of_observation': ['visitedIter_eq_of_positives', 'rotors_comparison_iff_visited', 'candidateCriterion i j R o hR ho hV',
                                             'visOracleCorrect_of_visited_eq'],
       'blankLabelSet_iff_criterion': ['observation_positives_eq_visited j R ov fuel hRj hovj hc', 'candidateCriterion_of_observation']}
for n, cs in foc.items():
    report(f'{n}: its proof cites {cs}', all(c in proof(n) for c in cs))
report('oddness enters only blankLabelSet_iff_criterion (Λ carries it): no % 2 in any other new statement',
       [n for n in mine if '% 2' in PS[n]] == ['blankLabelSet_iff_criterion'])
# ---------------------------------------------------------------------------------------------------------------
print('(g) the reviewed blocks are byte-identical to the prior evidence\'s printed statements')
prior = raw_blocks(root/'docs/m6_finite_observations_evidence/theorem_statements.txt')
reviewed = ['stageRecord', 'StoredArcState.mk_congr', 'observeArcs_eq_stageRecord', 'stageRecord_piDom', 'realisesArcs_iff_eq',
            'RealisesArcs.eq_observeArcs', 'RealisesArcs.piDom_iff', 'exchanged_iff', 'unvisited_symbols_start', 'tiling_eq_of_rotor',
            'onCompanion_eq_of', 'tiling_lap_eq_of', "lapIter_succ'", 'observed_oracles_eq', 'determination_equiv', 'blankLabelSet',
            'onGamma_eq_of_tiling', 'visitCount_eq_of_tiling', 'not_exchanged_of_zero', 'visitCount_cases', 'RealisesArcs.rotorLookup_correct',
            'RotorOracleCorrect', 'VisOracleCorrect', 'RealisesArcs', 'observeArcs', 'W_returnTime_symbols', 'W_returnTime_visited',
            'visited_finite', 'originCells_finite', 'finiteOrigin_iter', 'finiteRotorSupport_iter', 'companionCells_finite',
            'exists_nodup_presentation', 'exploration_complete_of', 'observation_rotors_eq_of_complete', 'observation', 'exploration']
for n in reviewed:
    report(f"the reviewed block {n} is byte-identical to the prior evidence's", RB.get(n) is not None and RB.get(n) == prior.get(n))
# ---------------------------------------------------------------------------------------------------------------
print('(h) the determination report: append-only, and what the appended section says')
D = (root/'docs/m6_current_data_determination_report.md').read_bytes()
report(f'the first 79777 bytes have the original sha256 06992bd1…b864 (whole file {len(D)} bytes)',
       hashlib.sha256(D[:79777]).hexdigest() == '06992bd11751546a585d9b41aaede8ab41f2486ad5e33c11e7a4f8dfd123b864')
app = D[79777:].decode('utf-8')
report('the appended text begins with a blank line and "## 15. Update (appended by the m6-c2-criterion milestone, 2026-11-07 GMT)"',
       app.startswith('\n## 15. Update (appended by the m6-c2-criterion milestone, 2026-11-07 GMT)\n'))
report('the appended text adds no other section heading', re.findall(r'(?m)^#+ ', app) == ['## '])
an = norm(app)
for t in ['`determination_equiv : DeterminedByData ↔ DeterminedByFiniteObservations`', '(a)_R ⇔ (b)_R', '`observed_oracles_eq`',
          '§4.3, "No converse is claimed", qualified for R', 'the converse (a)_R ⇒ (b)_R now holds',
          '§4.2 (b), "the gap between the two is exactly the unqueried cells", qualified for R', 'the unqueried cells leave no gap there',
          'Neither property has been proved true', 'has not been proved and remains OPEN', 'No label has been recovered',
          'no implication to achievement (c) has been formalised', 'The vacuity warning of §4.3 stands',
          'it is a mathematical operational model, not an executable representation of the record', 'U1 remains unresolved',
          'are reported in [m6_c2_criterion_report.md](m6_c2_criterion_report.md), not here']:
    report(f'appended section: "{t}"', t in an)
# ---------------------------------------------------------------------------------------------------------------
print('(i) scope sentences; imports; no evaluator, excluded name or placeholder')
hdr = {m: norm(t.split('-/', 1)[0]) for m, t in mods.items()}
scope = {
  'StageCongruence': ['Its statement is the Appendix C statement L7′ verbatim; no hypothesis is strengthened',
                      'the arc fields are substituted BEFORE N and π are compared', 'Equality of the records, or of their dependent domains, is never assumed',
                      'No actual-return, blankness, oddness, certificate or reflection hypothesis is used'],
  'CandidateCriterion': ['proves the Appendix C statement L7″ verbatim', 'none of the input hypotheses is used', 'Blankness enters here only',
                         'This precedes every use of the π comparison, so that comparison cannot hold vacuously',
                         'Not assumed in the reverse direction: candidate realisation, candidate oracle correctness, equality of the full rotor fields or of the records',
                         'No oddness hypothesis; j = i is not assumed'],
  'CriterionFinite': ['Π is NOT assumed finite, nor contained in the visited set', 'These are CLASSICAL EXISTENCE theorems',
                      'they are not an executable candidate-domain generator, and they resolve neither U1 (an executable representation of the record) nor U2',
                      'The indices i and j are semantic theorem parameters, not newly permitted inputs to a parity-recovery rule'],
  'CriterionObservation': ['This is a comparison theorem over CAPTURED data: no new external query and no new executed-transcript claim',
                           'the F0, F1 and π comparisons are reads of the stored record, separate from every external oracle question',
                           'the values inside `R.Material` recovered from the record', 'i and j are semantic theorem parameters'],
}
for m, ts in scope.items():
    for t in ts:
        report(f'{m} header: "{t}"', t in hdr[m])
report("no proof placeholder or unsafe construct in the new modules (the verifier's own word list)",
       not re.search(r'\b(sorry|admit|axiom|native_decide|unsafe|implemented_by)\b', src))
report('no #eval, example, if_pos / if_neg, simp, unfold, omega or decide tactic in the new modules',
       not re.search(r'#eval|^example\b|\bif_pos\b|\bif_neg\b|\bsimp\b|\bunfold\b|\bomega\b|by decide|<;> decide', src, re.M))
report('no excluded or adapter name used: visited2, Visited2, ForcedVisited, visTable, traceDX, ParityRequest, TracingD, CompletionD',
       not re.search(r'visited2|Visited2|ForcedVisited|visTable|traceDX|ParityRequest|TracingD|CompletionD', src))
report('no Classical.choose / choice / epsilon in the new sources', not re.search(r'Classical\.choose|Classical\.choice|Classical\.epsilon|\bchoose\b', src))
imps = {m: re.findall(r'(?m)^import (\S+)$', t) for m, t in mods.items()}
exp_imps = {'StageCongruence': ['TurmiteLean.Parity.ChangeClassification', 'TurmiteLean.Parity.StageRecord'],
            'CandidateCriterion': ['TurmiteLean.Parity.StageCongruence', 'TurmiteLean.Parity.SemanticState', 'TurmiteLean.Parity.VisitedSet',
                                   'TurmiteLean.Parity.Lookups', 'TurmiteLean.Parity.Returns'],
            'CriterionFinite': ['TurmiteLean.Parity.CandidateCriterion', 'TurmiteLean.Parity.LapPreservation', 'TurmiteLean.Parity.PrefixPresentation',
                                'TurmiteLean.Parity.FiniteProjection'],
            'CriterionObservation': ['TurmiteLean.Parity.CriterionFinite', 'TurmiteLean.Parity.ObservationCorrectness', 'TurmiteLean.Parity.BoundedLabels']}
report(f'imports exactly as designed, never TurmiteLean.Parity.All: {imps}', imps == exp_imps)
counts = {m: len(re.findall(r'(?m)^(?:noncomputable )?(?:theorem|def|inductive|structure|abbrev|instance) ', t)) for m, t in mods.items()}
print('declarations per module:', counts, 'total', sum(counts.values()))
report('51 declarations: StageCongruence 2, CandidateCriterion 22, CriterionFinite 20, CriterionObservation 7',
       counts == {'StageCongruence': 2, 'CandidateCriterion': 22, 'CriterionFinite': 20, 'CriterionObservation': 7})
print(f'tally: {npass} PASS, {nfail} FAIL')
print('ALL CORRESPONDENCE CHECKS PASSED' if ok else 'SOME CORRESPONDENCE CHECK FAILED')
sys.exit(0 if ok else 1)
