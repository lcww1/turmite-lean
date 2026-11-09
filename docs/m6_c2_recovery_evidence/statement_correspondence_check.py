"""Correspondence checks of the m6-c2-recovery statements (reads repository files only).

This mechanical check SUPPLEMENTS, and does not replace, the reading of the theorem statements and proofs in
docs/m6_c2_recovery_report.md: it confirms that the printed statements of the verifier run, the kernel dependency
audit and the sources say what the report says they say. It ends with sys.exit(0 if ok else 1): a failed check gives a
nonzero exit status.

All paths are relative to ONE root, the environment variable CORRESPONDENCE_ROOT (default: the repository), so the
negative controls can run this same script on scratch copies of the data. With CORRESPONDENCE_DRYRUN=1 (scratch dry
runs only) an absent new report is reported as pending instead of failing.

Data: the printed statements docs/m6_c2_recovery_evidence/theorem_statements.txt and the kernel dependency audit
docs/m6_c2_recovery_evidence/kernel_axiom_audit.txt of the verifier run; the prior evidence's
docs/m6_c2_labels_evidence/theorem_statements.txt and kernel_axiom_audit.txt (for the reviewed blocks; their sha256
are checked against the archive); the five new modules TurmiteLean/Parity/{C2Selector,C2Search,C2SearchAccount,
C2SearchCorrectness,C2RecoveryEquivalence}.lean; the reviewed sources (sha256 against the baseline 63e34609);
docs/m6_c2_labels_report.md (its 33,875-byte prefix and the appended correction); docs/m6_c2_recovery_report.md (scope
sentences).

Normalisation of printed statements (PS): whitespace runs become one space; the qualifying prefixes
"TurmiteLean.Parity." and "TurmiteLean." are dropped. The printer writes a structure value as
`{ fuel := k, readout := … }`, `q.1`/`q.2` as `q.fst`/`q.snd`, `l[n]'h` as `l[n]`, `∃ a ∈ X, P` as `∃ a, a ∈ X ∧ P`,
`∀ q ∈ X, P` as `∀ (q : Query), q ∈ X → P` and `q.AgreesWith R o' ov'` as `Query.AgreesWith R o' ov' q`. A source block
is the text of a declaration from its keyword line to the next blank line (its docstring, which precedes the keyword
line, is excluded); `code` is the source with every comment blanked.

The commission's audit list (item 7: "singleton-only selection, unconditional partial soundness versus
determination-dependent completeness, inclusive search bounds, first-completion stopping, absence of hidden
thresholds, actual multi-attempt transcripts, persistence, and both directions of the concrete recovery equivalence")
and the brief's §6 step 14: (a) operational purity; (b) singleton-only selection; (c) unconditional partial soundness
versus determination-dependent completeness; (d) inclusive search bounds; (e) first-completion stopping; (f) absence
of hidden thresholds; (g) actual multi-attempt transcripts; (h) persistence; (i) both directions of the equivalence;
(j) footprint determinism; (k) the reviewed blocks identical to the prior evidence's; (l) scope sentences; (m) no
evaluation, no placeholder, imports, declaration counts and the preserved labels-report prefix."""
import hashlib, os, re, sys
from pathlib import Path
root = Path(os.environ.get('CORRESPONDENCE_ROOT', '/Users/liamwelsh/Claude/turmite-lean'))
dryrun = os.environ.get('CORRESPONDENCE_DRYRUN') == '1'
modules = ('C2Selector', 'C2Search', 'C2SearchAccount', 'C2SearchCorrectness', 'C2RecoveryEquivalence')
mods = {m: (root/f'TurmiteLean/Parity/{m}.lean').read_text(encoding='utf-8') for m in modules}
src = '\n'.join(mods.values())
norm = lambda t: re.sub(r'\s+', ' ', t).strip()
strip = lambda t: t.replace('TurmiteLean.Parity.', '').replace('TurmiteLean.', '')
sha = lambda b: hashlib.sha256(b).hexdigest()
def comment_mask(text):
    mask = [False] * len(text); i = depth = 0
    while i < len(text):
        if text.startswith('/-', i):
            depth += 1; mask[i] = mask[i + 1] = True; i += 2; continue
        if depth > 0 and text.startswith('-/', i):
            depth -= 1; mask[i] = mask[i + 1] = True; i += 2; continue
        if depth > 0: mask[i] = True
        i += 1
    return mask
def uncomment(t):
    m = comment_mask(t)
    t = ''.join(' ' if f and c != '\n' else c for c, f in zip(t, m))
    return re.sub(r'--[^\n]*', '', t)
code = uncomment(src)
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
EV = root/'docs/m6_c2_recovery_evidence'; PRIOR = root/'docs/m6_c2_labels_evidence'
RB = raw_blocks(EV/'theorem_statements.txt'); PB = raw_blocks(PRIOR/'theorem_statements.txt')
def ps_of(blocks):
    return {k: strip(norm(' '.join([re.match(r'^@?TurmiteLean\.Parity\.\S+ :(.*)$', v[0]).group(1)] + v[1:])))
            for k, v in blocks.items()}
PS = ps_of(RB)
def audit(path):
    out = {}
    for l in path.read_text(encoding='utf-8').splitlines():
        m = re.match(r"^'(TurmiteLean\.Parity\.\S+)' (.*)$", l)
        assert m, l
        out[m.group(1)[len('TurmiteLean.Parity.'):]] = m.group(2)
    return out
KA = audit(EV/'kernel_axiom_audit.txt'); KP = audit(PRIOR/'kernel_axiom_audit.txt')
def block(name, text=None):
    text = src if text is None else text
    m = re.search(r"(?m)^(?:noncomputable )?(?:def|structure|inductive|theorem) " + re.escape(name) + r"(?=[\s(\[{:])", text)
    assert m, name
    rest = text[m.start():]
    e = re.search(r'\n\n', rest)
    return rest[:e.start()] if e else rest
def cblock(name):
    return block(name, code)
FREE = 'does not depend on any axioms'; PROP = 'depends on axioms: [propext]'
CLASSICAL = 'depends on axioms: [propext, Classical.choice, Quot.sound]'
FORB = re.compile(r'historyParity|returnTime|\bW\b|RealisesArcs|OracleCorrect|blankLabelSet|DeterminedBy|c2Compare|c2Observe|'
                  r'\bobservation\b|exploration|blankReplay\b|c2ReadsOf|rotorLookup|visitedLookup|Classical|choose|choice|'
                  r'Nat\.find|epsilon|\bmax\b|decide \(R\.|R\.|getD|get!|head!|\]!|\bdefault\b|\bstep\b|\brun\b|budget|'
                  r'(?<![\w.])[2-9][0-9]*(?![\w.])')
finite_src = ['C2LabelReadout.selectSingleton', 'C2Recovery', 'C2Recovery.answer', 'C2Recovery.transcript', 'C2Recovery.reads',
              'C2Recovery.readBound', 'C2SearchAttempt', 'C2SearchResult', 'C2SearchResult.attempts', 'C2SearchResult.isFound',
              'C2SearchResult.stopFuel', 'C2SearchResult.result', 'C2SearchResult.transcript', 'C2SearchResult.reads',
              'C2SearchResult.readBound']
generated = ['C2Recovery.mk', 'C2Recovery.readout', 'C2SearchAttempt.mk', 'C2SearchAttempt.fuel', 'C2SearchAttempt.readout',
             'C2SearchResult.exhausted', 'C2SearchResult.found']
boundary = ['c2Recover', 'c2LabelSearch']
statement_side = ['C2SearchResult.IsFound', 'C2EventualRecovery']
P_SIG = '(R : StoredArcState) → ({ c // ¬R.Material c } → Rotor) → ({ u // ¬R.erase.NDom u } → Bool) → LatticeHalfEdge → Nat → '
B5 = '∀ (R : StoredArcState) (o : { c // ¬R.Material c } → Rotor) (ov : { u // ¬R.erase.NDom u } → Bool) (e : LatticeHalfEdge)'
AUTH = ('RealisesArcs R blank i → RotorOracleCorrect blank blank_blockAligned i R o → '
        'VisOracleCorrect blank blank_blockAligned i R.erase ov →')
ATT = lambda n: f'List.map (fun k => {{ fuel := k, readout := c2LabelSurvey R o ov e k }}) (List.range ({n}))'
FOUNDH = f'{B5} (limit : Nat) (atts : List C2SearchAttempt) (f : Nat) (r : C2LabelReadout), c2LabelSearch R o ov e limit = C2SearchResult.found atts f r →'

print('== (a) operational purity: no semantic decision, no index, no threshold, no oracle or record read in a definition')
all_op = re.findall(r"(?m)^(?:noncomputable )?(?:def|structure|inductive) ([\w.']+)", src)
report(f'the def/structure/inductive declarations of the five modules are exactly the {len(finite_src)} finite-layer, '
       f'{len(boundary)} boundary and {len(statement_side)} statement-side ones', sorted(all_op) == sorted(finite_src + boundary + statement_side))
nc = re.findall(r"(?m)^noncomputable (?:def|structure|inductive) ([\w.']+)", src)
report(f'noncomputable exactly on the two boundary users {boundary} (found: {nc})', nc == boundary)
for n in finite_src + ['C2SearchResult.IsFound']:
    f = sorted(set(FORB.findall(block(n))))
    report(f'{n}: no forbidden token in its source block (found: {f or "none"})', not f)
sig, body = block('c2Recover').split(':=', 1)
report('c2Recover: its signature binds exactly R, o, ov, e and fuel (R occurs as a BINDER there, whitelisted for `R.`)',
       re.findall(r'\((\w+) :', sig) == ['R', 'o', 'ov', 'e', 'fuel'] and sorted(set(FORB.findall(sig)) - {'R.'}) == [])
report('c2Recover: its body is exactly `⟨c2LabelSurvey R o ov e fuel⟩` (the reviewed c2LabelSurvey invoked ONCE, its readout retained)',
       norm(body) == '⟨c2LabelSurvey R o ov e fuel⟩' and body.count('c2LabelSurvey') == 1 and not FORB.findall(body))
sb = block('c2LabelSearch').split('\n')
fa = next(i for i, l in enumerate(sb) if l.startswith('  |'))
ssig, sbody = '\n'.join(sb[:fa]), '\n'.join(sb[fa:])
report('c2LabelSearch: its signature binds exactly R, o, ov and e, and the search limit is the recursion argument (`: Nat → C2SearchResult`)',
       re.findall(r'\((\w+) :', ssig) == ['R', 'o', 'ov', 'e'] and norm(ssig).endswith(': Nat → C2SearchResult')
       and sorted(set(FORB.findall(ssig)) - {'R.'}) == [])
report(f'c2LabelSearch: no forbidden token in its body (found: {sorted(set(FORB.findall(sbody))) or "none"})', not FORB.findall(sbody))
report('no instance, no Decidable, no simp and no unfold in the code of the five modules',
       not re.search(r'(?m)^instance\b|\bDecidable\b|\bsimp\b|\bunfold\b', code))
for n in finite_src + boundary + statement_side:
    report(f'{n}: no decide in its block', 'decide' not in cblock(n))
dec_all = [m.start() for m in re.finditer(r'\bdecide\b', code)]
dec_tac = [p for p in dec_all if re.search(r'by\s*$', code[max(0, p - 4):p])]
report(f'every decide in the code is a proof tactic `by decide` on a closed goal (found {len(dec_tac)} of {len(dec_all)})',
       len(dec_tac) == len(dec_all))
EXP_SIG = {'c2Recover': P_SIG + 'C2Recovery', 'c2LabelSearch': P_SIG + 'C2SearchResult',
           'C2LabelReadout.selectSingleton': 'C2LabelReadout → Option Parity', 'C2Recovery.answer': 'C2Recovery → Option Parity',
           'C2Recovery.transcript': 'C2Recovery → List Query', 'C2Recovery.reads': 'C2Recovery → List (Nat × C2Read)',
           'C2Recovery.readBound': 'C2Recovery → Nat', 'C2SearchResult.attempts': 'C2SearchResult → List C2SearchAttempt',
           'C2SearchResult.isFound': 'C2SearchResult → Bool', 'C2SearchResult.IsFound': 'C2SearchResult → Prop',
           'C2SearchResult.stopFuel': 'C2SearchResult → Option Nat', 'C2SearchResult.result': 'C2SearchResult → Option C2LabelReadout',
           'C2SearchResult.transcript': 'C2SearchResult → List Query', 'C2SearchResult.reads': 'C2SearchResult → List (Nat × Nat × C2Read)',
           'C2SearchResult.readBound': 'C2SearchResult → Nat', 'C2EventualRecovery': 'Prop'}
for n, e in EXP_SIG.items():
    report(f'printed signature of {n} is exactly: {e} (no index, proof, oracle correctness, determination hypothesis or threshold)',
           PS.get(n) == e)
for n in finite_src + generated + ['C2SearchResult.IsFound']:
    report(f'kernel-audit line of {n}: {KA.get(n)} (expected: no axioms)', KA.get(n) == FREE)
for n in boundary:
    report(f'kernel-audit line of the boundary user {n}: {KA.get(n)} (expected: classical, through the reviewed c2LabelSurvey)', KA.get(n) == CLASSICAL)
report(f'kernel-audit line of the statement-side Prop C2EventualRecovery: {KA.get("C2EventualRecovery")} (classical through c2Recover and historyParity)',
       KA.get('C2EventualRecovery') == CLASSICAL)
report('c2LabelSurvey (the reviewed public readout, the only reviewed constant the two boundary users call): printed statement and '
       'kernel record identical to the prior evidence; classical',
       RB.get('c2LabelSurvey') == PB.get('c2LabelSurvey') and KA.get('c2LabelSurvey') == KP.get('c2LabelSurvey') == CLASSICAL)

print('== (b) singleton-only selection')
sel = norm(block('C2LabelReadout.selectSingleton'))
EXP_SEL = ('def C2LabelReadout.selectSingleton : C2LabelReadout → Option Parity | .incomplete _ => none | .complete _ _ [] => none '
           '| .complete _ _ [v] => some v | .complete _ _ (_ :: _ :: _) => none')
report('singleton-only selection: C2LabelReadout.selectSingleton\'s source is exactly the four exhaustive, non-overlapping arms '
       '`| .incomplete _ => none`, `| .complete _ _ [] => none`, `| .complete _ _ [v] => some v`, `| .complete _ _ (_ :: _ :: _) => none`',
       sel == EXP_SEL)
arms = [a.strip() for a in block('C2LabelReadout.selectSingleton').split('\n') if a.strip().startswith('|')]
some_arms = [a for a in arms if '=> some' in a]
report('singleton-only selection: exactly one arm returns a value, its pattern is the singleton `[v]`; no arm returning a value '
       'has a `::` pattern, and no head/getD/getLast/indexing occurs',
       some_arms == ['| .complete _ _ [v] => some v'] and not re.search(r'head|getD|getLast|\[0\]|get\?', block('C2LabelReadout.selectSingleton')))
EXP_B = {
    'selectSingleton_eq_some_iff': '∀ (r : C2LabelReadout) (v : Parity), r.selectSingleton = some v ↔ r.labels = some [v]',
    'selectSingleton_eq_none_iff': '∀ (r : C2LabelReadout), r.selectSingleton = none ↔ r.labels = none ∨ ∃ ls, r.labels = some ls ∧ ls.length ≠ 1',
    'selectSingleton_incomplete': '∀ (p : C2Population), (C2LabelReadout.incomplete p).selectSingleton = none',
    'selectSingleton_singleton': '∀ (p : C2Population) (cs : List (Nat × Parity)) (v : Parity), (C2LabelReadout.complete p cs [v]).selectSingleton = some v',
    'selectSingleton_nil': '∀ (p : C2Population) (cs : List (Nat × Parity)), (C2LabelReadout.complete p cs []).selectSingleton = none',
    'selectSingleton_cons_cons': '∀ (p : C2Population) (cs : List (Nat × Parity)) (a b : Parity) (rest : List Parity), (C2LabelReadout.complete p cs (a :: b :: rest)).selectSingleton = none',
    'c2Recover_answer_eq_some_iff': B5 + ' (fuel : Nat) (v : Parity), (c2Recover R o ov e fuel).answer = some v ↔ (c2LabelSurvey R o ov e fuel).labels = some [v]',
    'c2Recover_answer_none_cases': B5 + ' (fuel : Nat), (c2Recover R o ov e fuel).answer = none ↔ (c2LabelSurvey R o ov e fuel).labels = none ∨ (c2LabelSurvey R o ov e fuel).labels = some [] ∨ (c2LabelSurvey R o ov e fuel).labels = some [0, 1]',
    'c2Recover_answer_of_not_ready': B5 + ' (fuel : Nat), (c2Survey R o ov fuel).ready = false → (c2Recover R o ov e fuel).answer = none',
    'c2Recover_readout': B5 + ' (fuel : Nat), (c2Recover R o ov e fuel).readout = c2LabelSurvey R o ov e fuel',
    'c2Recover_answer_eq': B5 + ' (fuel : Nat), (c2Recover R o ov e fuel).answer = (c2LabelSurvey R o ov e fuel).selectSingleton'}
for n, e in EXP_B.items():
    report(f'singleton-only selection: printed {n} exactly as expected', PS.get(n) == e)
report('singleton-only selection: the three faces of none (incomplete, completed-empty, completed two-label) are the three '
       'disjuncts of the printed c2Recover_answer_none_cases, and a completed singleton [0] or [1] is not among them',
       PS.get('c2Recover_answer_none_cases', '').endswith('= none ∨ (c2LabelSurvey R o ov e fuel).labels = some [] ∨ (c2LabelSurvey R o ov e fuel).labels = some [0, 1]')
       and 'some [0]' not in PS.get('c2Recover_answer_none_cases', '').replace('some [0, 1]', ''))
report('singleton-only selection: C2Recovery.answer is the selector applied to the retained captured readout',
       norm(block('C2Recovery.answer')) == 'def C2Recovery.answer (s : C2Recovery) : Option Parity := s.readout.selectSingleton')
report('singleton-only selection: the recovery record retains the captured readout (one field `readout : C2LabelReadout`)',
       norm(block('C2Recovery')) == 'structure C2Recovery where readout : C2LabelReadout')

print('== (c) unconditional partial soundness versus determination-dependent completeness')
EXP_SOUND = ('∀ (i : Nat) (R : StoredArcState) (o : { c // ¬R.Material c } → Rotor) (ov : { u // ¬R.erase.NDom u } → Bool) '
             '(e : LatticeHalfEdge) (fuel : Nat), i % 2 = 1 → ' + AUTH + ' ∀ (v : Parity), (c2Recover R o ov e fuel).answer = some v → '
             'v = historyParity blank blank_blockAligned i e')
report('unconditional soundness: printed c2Recover_sound has exactly the hypotheses i % 2 = 1, RealisesArcs R blank i, '
       'RotorOracleCorrect …, VisOracleCorrect … and (c2Recover R o ov e fuel).answer = some v, at EVERY fuel, and concludes '
       'v = historyParity blank blank_blockAligned i e', PS.get('c2Recover_sound') == EXP_SOUND)
report('unconditional soundness: no DeterminedBy… anywhere in the printed c2Recover_sound, c2Recover_sound_compatible, '
       'c2LabelSearch_found_select_sound, c2LabelSearch_found_labels_ne_nil, c2LabelSearch_found_labels_cases',
       all('DeterminedBy' not in PS.get(n, 'DeterminedBy') for n in ('c2Recover_sound', 'c2Recover_sound_compatible',
           'c2LabelSearch_found_select_sound', 'c2LabelSearch_found_labels_ne_nil', 'c2LabelSearch_found_labels_cases')))
report('unconditional soundness: c2Recover_sound is proved from the reviewed c2LabelSurvey_singleton_own (whose printed statement '
       'is identical to the prior evidence and has no DeterminedBy hypothesis)',
       'c2LabelSurvey_singleton_own' in cblock('c2Recover_sound') and RB.get('c2LabelSurvey_singleton_own') == PB.get('c2LabelSurvey_singleton_own')
       and 'DeterminedBy' not in ' '.join(PB.get('c2LabelSurvey_singleton_own', ['DeterminedBy'])))
for n in ('determinedByData_c2Recover_eventually', 'determinedByData_c2LabelSearch_eventually', 'determinedByData_c2LabelSearch_selection'):
    report(f'determination-dependent completeness: printed {n} HAS DeterminedByData as its first hypothesis',
           PS.get(n, '').startswith('DeterminedByData → ∀ (i : Nat)'))
report('determination-dependent completeness: printed determinedByData_c2Recover_eventually concludes the eventual return of the '
       'actual label', PS.get('determinedByData_c2Recover_eventually', '').endswith(
           'i % 2 = 1 → ' + AUTH + ' ∃ N, ∀ (fuel : Nat), N ≤ fuel → (c2Recover R o ov e fuel).answer = some (historyParity blank blank_blockAligned i e)'))
dd = sorted(n for n in PS if n in set(re.findall(r"(?m)^(?:noncomputable )?(?:theorem|def) ([\w.']+)", src)) and 'DeterminedBy' in PS[n])
report(f'the new declarations whose printed statement mentions DeterminedBy… are exactly the conditional ones and the equivalence '
       f'({dd})', dd == sorted(['determinedByData_c2Recover_eventually', 'determinedByData_c2LabelSearch_eventually',
                                'determinedByData_c2LabelSearch_selection', 'determinedByData_imp_c2EventualRecovery',
                                'c2EventualRecovery_imp_determinedByData', 'determinedByData_iff_c2EventualRecovery',
                                'determinedByFiniteObservations_iff_c2EventualRecovery']))

print('== (d) inclusive search bounds')
report('inclusive bounds: c2LabelSearch is structural recursion on the search limit with exactly the arms `| 0 =>` and '
       '`| limit + 1 =>`, the recursive call `c2LabelSearch R o ov e limit` occurring once',
       [l.strip() for l in sb if re.match(r'^  \| ', l)] == ['| 0 =>', '| limit + 1 =>'] and sbody.count('c2LabelSearch R o ov e limit') == 1)
EXP_D = {
    'c2LabelSearch_found_le': FOUNDH + ' f ≤ limit',
    'c2LabelSearch_attempts_length_le': B5 + ' (limit : Nat), (c2LabelSearch R o ov e limit).attempts.length ≤ limit + 1',
    'c2LabelSearch_exhausted_iff': B5 + ' (limit : Nat), (∃ atts, c2LabelSearch R o ov e limit = C2SearchResult.exhausted atts) ↔ ∀ (k : Nat), k ≤ limit → (c2LabelSurvey R o ov e k).isComplete = false',
    'c2LabelSearch_found_of_complete': B5 + ' (limit k : Nat), k ≤ limit → (c2LabelSurvey R o ov e k).isComplete = true → ∃ atts f r, c2LabelSearch R o ov e limit = C2SearchResult.found atts f r ∧ f ≤ k',
    'c2LabelSearch_exhausted_attempts': B5 + ' (limit : Nat) (atts : List C2SearchAttempt), c2LabelSearch R o ov e limit = C2SearchResult.exhausted atts → atts.length = limit + 1 ∧ atts = ' + ATT('limit + 1'),
    'c2LabelSearch_zero_of_complete': B5 + ', (c2LabelSurvey R o ov e 0).isComplete = true → c2LabelSearch R o ov e 0 = C2SearchResult.found [{ fuel := 0, readout := c2LabelSurvey R o ov e 0 }] 0 (c2LabelSurvey R o ov e 0)',
    'c2LabelSearch_zero_of_incomplete': B5 + ', (c2LabelSurvey R o ov e 0).isComplete = false → c2LabelSearch R o ov e 0 = C2SearchResult.exhausted [{ fuel := 0, readout := c2LabelSurvey R o ov e 0 }]',
    'c2LabelSearch_zero_attempts': B5 + ', (c2LabelSearch R o ov e 0).attempts = [{ fuel := 0, readout := c2LabelSurvey R o ov e 0 }]',
    'c2LabelSearch_attempts_provenance': B5 + ' (limit : Nat) (a : C2SearchAttempt), a ∈ (c2LabelSearch R o ov e limit).attempts → a.readout = c2LabelSurvey R o ov e a.fuel',
    'c2LabelSearch_attempts_fuel': B5 + ' (limit k : Nat) (h : k < (c2LabelSearch R o ov e limit).attempts.length), (c2LabelSearch R o ov e limit).attempts[k].fuel = k',
    'c2LabelSearch_attempts_eq': B5 + ' (limit : Nat), (c2LabelSearch R o ov e limit).attempts = List.map (fun k => { fuel := k, readout := c2LabelSurvey R o ov e k }) (List.range (c2LabelSearch R o ov e limit).attempts.length)'}
for n, e in EXP_D.items():
    report(f'inclusive bounds / provenance: printed {n} exactly as expected', PS.get(n) == e)

print('== (e) first-completion stopping')
EXP_E = {
    'c2LabelSearch_found_least': FOUNDH + ' ∀ (k : Nat), k < f → (c2LabelSurvey R o ov e k).isComplete = false',
    'c2LabelSearch_found_complete': FOUNDH + ' (c2LabelSurvey R o ov e f).isComplete = true',
    'c2LabelSearch_found_readout': FOUNDH + ' r = c2LabelSurvey R o ov e f',
    'c2LabelSearch_found_attempts': FOUNDH + ' atts.length = f + 1 ∧ atts = ' + ATT('f + 1'),
    'c2LabelSearch_found_iff': (B5 + ' (limit : Nat) (atts : List C2SearchAttempt) (f : Nat) (r : C2LabelReadout), c2LabelSearch R o ov e limit = '
                                'C2SearchResult.found atts f r ↔ f ≤ limit ∧ (c2LabelSurvey R o ov e f).isComplete = true ∧ (∀ (k : Nat), '
                                'k < f → (c2LabelSurvey R o ov e k).isComplete = false) ∧ r = c2LabelSurvey R o ov e f ∧ atts = ' + ATT('f + 1')),
    'c2LabelSearch_closed_form': (B5 + ' (limit : Nat), (∀ (k : Nat), k ≤ limit → (c2LabelSurvey R o ov e k).isComplete = false) ∧ '
                                  'c2LabelSearch R o ov e limit = C2SearchResult.exhausted (' + ATT('limit + 1') + ') ∨ ∃ f, f ≤ limit ∧ '
                                  '(c2LabelSurvey R o ov e f).isComplete = true ∧ (∀ (k : Nat), k < f → (c2LabelSurvey R o ov e k).isComplete = false) ∧ '
                                  'c2LabelSearch R o ov e limit = C2SearchResult.found (' + ATT('f + 1') + ') f (c2LabelSurvey R o ov e f)'),
    'c2LabelSearch_isFound_iff': B5 + ' (limit : Nat), (c2LabelSearch R o ov e limit).isFound = true ↔ ∃ k, k ≤ limit ∧ (c2LabelSurvey R o ov e k).isComplete = true'}
for n, e in EXP_E.items():
    report(f'first-completion stopping: printed {n} exactly as expected', PS.get(n) == e)
conds = re.findall(r'\bif (.*?) then', sbody)
report(f'first-completion stopping: the only stopping test in c2LabelSearch is the Boolean completion test `r.isComplete = true` '
       f'(found: {conds}); the block reads no labels, selector, length or label predicate (ANY completed set stops)',
       conds == ['r.isComplete = true', 'r.isComplete = true'] and not re.search(r'labels|selectSingleton|length|HasLabel|IsComplete', sbody))

print('== (f) absence of hidden thresholds; no evaluation after the stop')
report('no hidden threshold: no Classical, choose, Nat.find, epsilon, max, numeral ≥ 2, historyParity, RealisesArcs, OracleCorrect, '
       'blankLabelSet or DeterminedBy in the operational blocks of c2Recover and c2LabelSearch (bodies) or of any finite-layer definition',
       not FORB.findall(sbody) and not FORB.findall(body) and all(not FORB.findall(block(n)) for n in finite_src))
found_arm = [l.strip() for l in sb if l.strip().startswith('| .found')]
report('no evaluation after the stop: c2LabelSearch\'s `.found` arm is exactly `| .found atts f r => .found atts f r` (it returns '
       'its three arguments; no c2LabelSurvey call in it)', found_arm == ['| .found atts f r => .found atts f r'])
report('c2LabelSurvey occurs exactly twice in c2LabelSearch: at trial fuel 0 in the `0` arm and at trial fuel `limit + 1` in the '
       '`.exhausted` arm', sbody.count('c2LabelSurvey') == 2 and sbody.count('c2LabelSurvey R o ov e 0') == 1
       and sbody.count('c2LabelSurvey R o ov e (limit + 1)') == 1
       and sbody.index('| .exhausted atts =>') < sbody.index('c2LabelSurvey R o ov e (limit + 1)'))
report('the existential witness of the reviewed c2LabelSurvey_eventually is used in a PROOF only: no definition mentions it, and '
       'c2LabelSearch_eventually_found obtains its result from the search (c2LabelSearch_found_of_complete, c2LabelSearch_found_mono)',
       all('c2LabelSurvey_eventually' not in cblock(n) for n in finite_src + boundary + statement_side)
       and all(x in cblock('c2LabelSearch_eventually_found') for x in ('c2LabelSurvey_eventually', 'c2LabelSearch_found_of_complete', 'c2LabelSearch_found_mono')))
report('printed c2LabelSearch_eventually_found: authentic input (RealisesArcs, both oracles correct), a limit L and ONE completed '
       'result returned at every limit at least L',
       PS.get('c2LabelSearch_eventually_found') == '∀ (i : Nat) (R : StoredArcState) (o : { c // ¬R.Material c } → Rotor) (ov : { u // ¬R.erase.NDom u } → Bool) (e : LatticeHalfEdge), '
       + AUTH + ' ∃ L atts f r, ∀ (limit : Nat), L ≤ limit → c2LabelSearch R o ov e limit = C2SearchResult.found atts f r')

print('== (g) actual multi-attempt transcripts')
report('multi-attempt transcripts: C2SearchResult.transcript\'s source is exactly `(s.attempts.map (fun a => a.readout.transcript)).flatten` '
       '(a flatten over ALL attempts, in order: not the result, not the last attempt)',
       norm(block('C2SearchResult.transcript')) == 'def C2SearchResult.transcript (s : C2SearchResult) : List Query := (s.attempts.map (fun a => a.readout.transcript)).flatten'
       and not re.search(r'result|getLast|stopFuel|\.found', cblock('C2SearchResult.transcript')))
report('multi-attempt read account: C2SearchResult.reads\'s source tags every comparison read by its trial fuel, keeping the '
       'candidate position and the local read: `s.attempts.flatMap (fun a => a.readout.reads.map (fun q => (a.fuel, q.1, q.2)))`',
       norm(block('C2SearchResult.reads')) == 'def C2SearchResult.reads (s : C2SearchResult) : List (Nat × Nat × C2Read) := s.attempts.flatMap (fun a => a.readout.reads.map (fun q => (a.fuel, q.1, q.2)))')
report('multi-attempt read bound: C2SearchResult.readBound sums the attempted readouts\' bounds',
       norm(block('C2SearchResult.readBound')) == 'def C2SearchResult.readBound (s : C2SearchResult) : Nat := (s.attempts.map (fun a => a.readout.readBound)).sum')
EXP_G = {
    'c2LabelSearch_transcript_eq': B5 + ' (limit : Nat), (c2LabelSearch R o ov e limit).transcript = (List.map (fun a => (observation R o ov a.fuel).transcript) (c2LabelSearch R o ov e limit).attempts).flatten',
    'mem_c2LabelSearch_transcript': B5 + ' (limit : Nat) (q : Query), q ∈ (c2LabelSearch R o ov e limit).transcript ↔ ∃ a, a ∈ (c2LabelSearch R o ov e limit).attempts ∧ q ∈ (observation R o ov a.fuel).transcript',
    'c2LabelSearch_transcript_lawful': B5 + ' (limit : Nat) (q : Query), q ∈ (c2LabelSearch R o ov e limit).transcript → Query.Lawful R q',
    'c2LabelSearch_transcript_agrees': B5 + ' (limit : Nat) (q : Query), q ∈ (c2LabelSearch R o ov e limit).transcript → Query.AgreesWith R o ov q',
    'c2LabelSearch_transcript_length': B5 + ' (limit : Nat), (c2LabelSearch R o ov e limit).transcript.length = (List.map (fun a => (observation R o ov a.fuel).transcript.length) (c2LabelSearch R o ov e limit).attempts).sum',
    'c2LabelSearch_transcript_length_le': B5 + ' (limit : Nat), (c2LabelSearch R o ov e limit).transcript.length ≤ (List.map (fun a => a.fuel + (exploration R ov a.fuel).positives.length) (c2LabelSearch R o ov e limit).attempts).sum',
    'observation_transcript_length_le': '∀ (R : StoredArcState) (o : { c // ¬R.Material c } → Rotor) (ov : { u // ¬R.erase.NDom u } → Bool) (fuel : Nat), (observation R o ov fuel).transcript.length ≤ fuel + (exploration R ov fuel).positives.length',
    'c2LabelSearch_transcript_succ_of_exhausted': B5 + ' (limit : Nat) (atts : List C2SearchAttempt), c2LabelSearch R o ov e limit = C2SearchResult.exhausted atts → (c2LabelSearch R o ov e (limit + 1)).transcript = (c2LabelSearch R o ov e limit).transcript ++ (c2LabelSurvey R o ov e (limit + 1)).transcript',
    'c2LabelSearch_transcript_succ_of_found': FOUNDH + ' (c2LabelSearch R o ov e (limit + 1)).transcript = (c2LabelSearch R o ov e limit).transcript',
    'c2LabelSearch_transcript_of_found': FOUNDH + ' (c2LabelSearch R o ov e limit).transcript = (List.map (fun k => (observation R o ov k).transcript) (List.range (f + 1))).flatten',
    'c2LabelSearch_reads_eq': B5 + ' (limit : Nat), (c2LabelSearch R o ov e limit).reads = List.flatMap (fun a => List.map (fun q => (a.fuel, q.fst, q.snd)) (c2Survey R o ov a.fuel).reads) (c2LabelSearch R o ov e limit).attempts',
    'c2LabelSearch_reads_length': B5 + ' (limit : Nat), (c2LabelSearch R o ov e limit).reads.length = (List.map (fun a => (c2Survey R o ov a.fuel).reads.length) (c2LabelSearch R o ov e limit).attempts).sum',
    'c2LabelSearch_readBound_eq': B5 + ' (limit : Nat), (c2LabelSearch R o ov e limit).readBound = (List.map (fun a => (c2Survey R o ov a.fuel).readBound) (c2LabelSearch R o ov e limit).attempts).sum',
    'c2LabelSearch_reads_length_le': B5 + ' (limit : Nat), (c2LabelSearch R o ov e limit).reads.length ≤ (c2LabelSearch R o ov e limit).readBound'}
for n, e in EXP_G.items():
    report(f'multi-attempt transcripts and accounts: printed {n} exactly as expected', PS.get(n) == e)
report('the per-attempt bound observation_transcript_length_le is proved from the reviewed account (observation_transcript_length, '
       'exploration_externalQuestions_le, exploration_lookups_le_fuel, observation_rotorQuestions_le), and the whole-search bound '
       'sums it over the attempts (c2_sum_map_le_sum_map); the single-observation bound is not claimed for the search',
       all(x in cblock('observation_transcript_length_le') for x in ('observation_transcript_length', 'exploration_externalQuestions_le',
           'exploration_lookups_le_fuel', 'observation_rotorQuestions_le'))
       and all(x in cblock('c2LabelSearch_transcript_length_le') for x in ('c2_sum_map_le_sum_map', 'observation_transcript_length_le')))

print('== (h) persistence')
EXP_H = {
    'c2Recover_persist': B5 + " (fuel fuel' : Nat) (v : Parity), (c2Recover R o ov e fuel).answer = some v → fuel ≤ fuel' → (c2Recover R o ov e fuel').answer = some v",
    'c2LabelSearch_found_mono': FOUNDH + " ∀ (limit' : Nat), limit ≤ limit' → c2LabelSearch R o ov e limit' = C2SearchResult.found atts f r",
    'c2LabelSearch_succ_of_found': FOUNDH + ' c2LabelSearch R o ov e (limit + 1) = C2SearchResult.found atts f r',
    'c2LabelSearch_found_stable': FOUNDH + " ∀ (fuel' : Nat), f ≤ fuel' → c2LabelSurvey R o ov e fuel' = r",
    'c2LabelSearch_found_select_stable': FOUNDH + " ∀ (v : Parity), r.selectSingleton = some v → ∀ (fuel' : Nat), f ≤ fuel' → (c2Recover R o ov e fuel').answer = some v"}
for n, e in EXP_H.items():
    report(f'persistence: printed {n} exactly as expected (the SAME atts, f and r where the search is concerned)', PS.get(n) == e)
report('persistence: c2Recover_persist derives readiness from the returned value (c2LabelReadout_ready_of_labels) and uses the '
       'reviewed stability c2LabelSurvey_stable; no authenticity hypothesis',
       all(x in cblock('c2Recover_persist') for x in ('c2LabelReadout_ready_of_labels', 'c2LabelSurvey_stable'))
       and not re.search(r'RealisesArcs|OracleCorrect', PS.get('c2Recover_persist', 'RealisesArcs')))
report('persistence: c2LabelSearch_found_mono is proved through c2LabelSearch_succ_of_found (each further limit returns the completed '
       'result unchanged)', 'c2LabelSearch_succ_of_found' in cblock('c2LabelSearch_found_mono'))

print('== (i) both directions of the concrete recovery equivalence')
EXP_REC = ('∀ (i : Nat) (R : StoredArcState) (o : { c // ¬R.Material c } → Rotor) (ov : { u // ¬R.erase.NDom u } → Bool) '
           '(e : LatticeHalfEdge), i % 2 = 1 → ' + AUTH + ' ∃ N, ∀ (fuel : Nat), N ≤ fuel → (c2Recover R o ov e fuel).answer = '
           'some (historyParity blank blank_blockAligned i e)')
EXP_I = {'determinedByData_iff_c2EventualRecovery': 'DeterminedByData ↔ C2EventualRecovery',
         'determinedByFiniteObservations_iff_c2EventualRecovery': 'DeterminedByFiniteObservations ↔ C2EventualRecovery',
         'determinedByData_imp_c2EventualRecovery': 'DeterminedByData → C2EventualRecovery',
         'c2EventualRecovery_imp_determinedByData': 'C2EventualRecovery → DeterminedByData',
         'c2EventualRecovery_iff': 'C2EventualRecovery ↔ ' + EXP_REC}
for n, e in EXP_I.items():
    report(f'both directions: printed {n} exactly: {e[:90]}{"…" if len(e) > 90 else ""}', PS.get(n) == e)
crs = norm(block('C2EventualRecovery'))
report('the concrete property: C2EventualRecovery\'s source body is the commission\'s sentence for the item-2 selector '
       '(every authentic odd blank-return situation, ∃ N, every fuel ≥ N returns some of the actual label)',
       crs == ('def C2EventualRecovery : Prop := ∀ (i : Nat) (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor) '
               '(ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (e : LatticeHalfEdge), i % 2 = 1 → RealisesArcs R blank i → '
               'RotorOracleCorrect blank blank_blockAligned i R o → VisOracleCorrect blank blank_blockAligned i R.erase ov → '
               '∃ N, ∀ fuel, N ≤ fuel → (c2Recover R o ov e fuel).answer = some (historyParity blank blank_blockAligned i e)'))
cv = cblock('c2EventualRecovery_imp_determinedByData')
report('converse: no equal-index assumption (no `j₁ = j₂` in the proof); the oracle functions are identified by funext; the common '
       'fuel `max N₁ N₂` is a proof witness and the rule\'s one answer there is both labels (Option.some.inj)',
       'j₁ = j₂' not in cv and 'j₂ = j₁' not in cv and cv.count('funext') == 2 and 'max N₁ N₂' in cv and 'Option.some.inj' in cv)
report('forward: determinedByData_imp_c2EventualRecovery is the reviewed eventual-singleton theorem through '
       'determinedByData_c2Recover_eventually (itself from determinedByData_eventually_singleton)',
       'determinedByData_c2Recover_eventually' in cblock('determinedByData_imp_c2EventualRecovery')
       and 'determinedByData_eventually_singleton' in cblock('determinedByData_c2Recover_eventually'))
report('the bridge: determinedByFiniteObservations_iff_c2EventualRecovery goes through the reviewed determination_equiv',
       'determination_equiv' in cblock('determinedByFiniteObservations_iff_c2EventualRecovery'))
for n in ('DeterminedByData', 'DeterminedByFiniteObservations', 'determination_equiv'):
    report(f'{n}: printed statement and kernel record identical to the prior evidence (unchanged)',
           n in RB and RB.get(n) == PB.get(n) and KA.get(n) == KP.get(n))

print('== (j) footprint determinism')
AG = lambda t: f"(∀ (q : Query), q ∈ {t}.transcript → Query.AgreesWith R o' ov' q) → "
B5d = "∀ (R : StoredArcState) (o o' : { c // ¬R.Material c } → Rotor) (ov ov' : { u // ¬R.erase.NDom u } → Bool) (e : LatticeHalfEdge)"
EXP_J = {'c2Recover_det': B5d + ' (fuel : Nat), ' + AG('(c2Recover R o ov e fuel)') + "c2Recover R o' ov' e fuel = c2Recover R o ov e fuel",
         'c2Recover_det_answer': B5d + ' (fuel : Nat), ' + AG('(c2Recover R o ov e fuel)') + "(c2Recover R o' ov' e fuel).answer = (c2Recover R o ov e fuel).answer",
         'c2LabelSearch_det': B5d + ' (limit : Nat), ' + AG('(c2LabelSearch R o ov e limit)') + "c2LabelSearch R o' ov' e limit = c2LabelSearch R o ov e limit"}
for n, e in EXP_J.items():
    report(f'footprint determinism: printed {n} exactly, with the single agreement hypothesis on its OWN recorded transcript', PS.get(n) == e)
dc = PS.get('c2LabelSearch_det_chain', '')
report('footprint determinism: printed c2LabelSearch_det_chain has the same single hypothesis (the WHOLE search transcript) and nine '
       'conjuncts (attempts, attempted readouts, stopping decisions, isFound, stopFuel, result, transcript, reads, readBound)',
       dc.startswith(B5d + ' (limit : Nat), ' + AG('(c2LabelSearch R o ov e limit)')) and dc.count(' ∧ ') == 8
       and all(x in dc for x in ('.attempts = (c2LabelSearch R o ov e limit).attempts', 'List.map C2SearchAttempt.readout',
                                 'List.map (fun a => a.readout.isComplete)', '.isFound = ', '.stopFuel = ', '.result = ',
                                 '.transcript = ', '.reads = ', '.readBound = ')))
report('footprint determinism: c2LabelSearch_det derives every equality from the hypothesis, attempt by attempt, through the reviewed '
       'c2LabelSurvey_det and the prefix fact c2LabelSearch_transcript_succ (no intermediate equality assumed: one hypothesis only)',
       all(x in cblock('c2LabelSearch_det') for x in ('c2LabelSurvey_det', 'c2LabelSearch_transcript_succ', 'induction limit'))
       and PS.get('c2LabelSearch_det', '').split('(limit : Nat), ', 1)[-1].startswith('(∀ (q : Query), ')
       and '→' not in PS.get('c2LabelSearch_det', '→').split('(limit : Nat), ', 1)[-1].split(') → ', 1)[-1])

print('== (k) the reviewed blocks, identical to the prior evidence')
reviewed = ['c2LabelSurvey', 'c2LabelReadout', 'C2LabelReadout', 'C2LabelReadout.isComplete', 'C2LabelReadout.IsComplete',
            'C2LabelReadout.labels', 'C2LabelReadout.transcript', 'C2LabelReadout.reads', 'C2LabelReadout.readBound',
            'C2LabelReadout.HasLabel', 'c2LabelSurvey_det', 'c2LabelSurvey_stable', 'c2LabelSurvey_hasLabel_iff',
            'c2LabelSurvey_own', 'c2LabelSurvey_labels_ne_nil', 'c2LabelSurvey_eventually', 'c2LabelSurvey_singleton',
            'c2LabelSurvey_singleton_own', 'determinedByData_eventually_singleton', 'c2LabelReadout_ready_of_labels',
            'c2LabelReadout_labels_some_iff', 'c2LabelReadout_isComplete_iff', 'c2LabelReadout_of_ready',
            'c2LabelReadout_of_not_ready', 'c2LabelSet_cases', 'c2LabelSet', 'c2Contributions', 'c2LabelSurvey_transcript',
            'c2LabelSurvey_reads', 'c2LabelSurvey_readBound', 'c2Survey', 'c2Survey_stable', 'c2Population_reads_length_le',
            'observation', 'observation_transcript_lawful', 'observation_transcript_agrees', 'observation_transcript_length',
            'observation_rotorQuestions_le', 'exploration_externalQuestions_le', 'exploration_lookups_le_fuel',
            'rotorSample_snd_length_le', 'Query', 'Query.Lawful', 'Query.AgreesWith', 'blankLabelSet', 'historyParity',
            'DeterminedByData', 'DeterminedByFiniteObservations', 'determination_equiv']
diff_stmt = [n for n in reviewed if n not in RB or RB[n] != PB.get(n)]
diff_rec = [n for n in reviewed if KA.get(n) is None or KA.get(n) != KP.get(n)]
report(f'the {len(reviewed)} reviewed blocks used here: printed statements byte-identical to the prior evidence (differences: {diff_stmt})', not diff_stmt)
report(f'the {len(reviewed)} reviewed blocks used here: kernel-audit lines identical to the prior evidence (differences: {diff_rec})', not diff_rec)
report('every prior printed statement and every prior kernel record is present unchanged (the inclusion check proves this too)',
       all(RB.get(k) == v for k, v in PB.items()) and all(KA.get(k) == v for k, v in KP.items()))
PRIOR_SHA = {'theorem_statements.txt': '523ae5d83a4839dc4b10df09f8497e32d243f9921d255ca19f59ab4f812c0844',
             'kernel_axiom_audit.txt': '4e1800c781cd103a5d8c27e492b8d2ea85252f25f3df9b731468b01a4febd8e9'}
for f, h in PRIOR_SHA.items():
    report(f'the archived prior evidence docs/m6_c2_labels_evidence/{f} is byte-identical to the archive (sha256 {h[:12]}…)',
           sha((PRIOR/f).read_bytes()) == h)
BASE = {'C2Labels.lean': '7490406ff8928de56fbdc8284ce4cae878b69f21271620706f0d043f5acbd9a2',
        'C2LabelHistory.lean': 'f89d6c28a6a1e72c691587eb405a977f088d1b023a51317207a061ffbf253125',
        'C2LabelCorrespondence.lean': '5f79c840eed32ab20f66cc2fe47e45453caf174275b553a837dfa16042a8d886',
        'C2LabelDetermination.lean': 'aea7e1bf5002166ef69891ebc8c4ae1b34497c3c807f18d1f263968aea39aece',
        'C2Population.lean': '34088030355fddf2b33981a87f52ef173b2e4ba35fdc51ff65bc3fff65b75fc7',
        'C2PopulationFuel.lean': 'e5562f043da426c78e67fa4cd8cde4c157b0fea52ef6cdbe4e58d77caf58c97c',
        'C2Coverage.lean': '9d58a1bc9c4dde5baaf0b847b23266d906d7539bd6e3079585ef47cd8adc5c51',
        'DeterminationEquivalence.lean': '9059929025f7ca6759025bdda4757608a08e0ba38ecd6d165238f5f1d45bc18a',
        'BoundedLabels.lean': 'ce75e531a533723654f329d9a90df7a562f10a9da9a023513db7a45dc76dfd9a',
        'Observation.lean': '244f685e313ff61c85d61c7db214cc42e073fe50449d09f4e578644c23478c90',
        'ObservationCorrectness.lean': '736be9d6f958d051ec8bd94167e978a6bc44cdd47da3c975475eea2efb7844cb',
        'ExplorationInvariants.lean': 'cab1ea5bb49a7b7dc8fedd73286e7cf7e8c322ea9a6c8c2cc21901c9d9c0fded',
        'TracingQueries.lean': '6a391fe7b00844c2c5ca063754764254cb7d67a667ae628bbd688e194740f95a'}
for f, h in BASE.items():
    p = root/'TurmiteLean/Parity'/f
    report(f'TurmiteLean/Parity/{f} byte-identical to the baseline 63e34609 (sha256 {h[:12]}…)', p.exists() and sha(p.read_bytes()) == h)

print('== (l) scope sentences in the module headers and in the report')
SCOPE = ['continued within their recorded scope', 'the established M1/M2 access contract is preserved and no new contract is introduced',
         'U1 remains unresolved', 'a mathematical operational model, not a claim of executable stored-record access',
         'resolving U1 is not needed to prove', 'Everything is symbolic', 'no concrete trajectory or candidate is evaluated',
         'the search is not executed', 'synthetic witness, Golly run, extraction', 'empirical validation', 'amendment of earlier commits',
         'Addendum 4', 'conditional on input authenticity', '`none` is not an authenticity rejection',
         'incompleteness, the completed-empty result and the completed two-label result',
         'neither readiness nor a labelled result is an authenticity test',
         'The trial fuel, the search limit, the number of attempts and elementary execution time are four different quantities',
         'no running-time bound', 'no executable implementation is claimed',
         'None of `DeterminedByData`, `DeterminedByFiniteObservations` and `C2EventualRecovery` is proved true or false',
         'neither a singleton nor a two-label occurrence on R is established',
         'executable or elementary-step reading of achievement (c)', 'Stop line', 'no execution of the search',
         'no universal determination or non-determination on R', 'no resolution of U1', 'no selector integrated into M6/M7',
         "no elimination of the transducer's residual inputs", 'no empirical execution']
for m in modules:
    hdr = norm(mods[m].split('-/', 1)[0])
    missing = [s for s in SCOPE if norm(s) not in hdr]
    report(f'{m}.lean: module header carries every scope sentence (missing: {missing})', not missing)
rp = root/'docs/m6_c2_recovery_report.md'
if rp.exists():
    rt = norm(rp.read_text(encoding='utf-8'))
    missing = [s for s in SCOPE if norm(s) not in rt]
    report(f'docs/m6_c2_recovery_report.md carries every scope sentence (missing: {missing})', not missing)
    for s in ('§0', '§A', '§B', '§C', '§D', '§E', 'observable stopping procedure', 'c2LabelSurvey_singleton_own',
              'determinedByData_iff_c2EventualRecovery', 'determinedByFiniteObservations_iff_c2EventualRecovery',
              'C2EventualRecovery', 'c2LabelSearch_det', 'c2Recover_sound', 'elementary', 'U1', 'U2', 'U3', 'N_S'):
        report(f'docs/m6_c2_recovery_report.md mentions {s!r}', s in rt)
elif dryrun:
    print('PENDING  docs/m6_c2_recovery_report.md not yet written (dry run)')
else:
    report('docs/m6_c2_recovery_report.md exists', False)

print('== (m) no evaluation, no placeholder, imports, declaration counts, the preserved labels-report prefix')
report('no #eval, #reduce, #print, example, sorry, admit, axiom, native_decide, unsafe or implemented_by in the five modules',
       not re.search(r'#eval|#reduce|#print|\bexample\b|\b(sorry|admit|axiom|native_decide|unsafe|implemented_by)\b', src))
report('no `Classical.` text and no Nat.find, Exists.choose or epsilon anywhere in the five modules',
       'Classical.' not in src and not re.search(r'Nat\.find|Exists\.choose|epsilon', src))
EXP_IMP = {'C2Selector': ['TurmiteLean.Parity.C2LabelDetermination'], 'C2Search': ['TurmiteLean.Parity.C2Selector'],
           'C2SearchAccount': ['TurmiteLean.Parity.C2Search'], 'C2SearchCorrectness': ['TurmiteLean.Parity.C2SearchAccount'],
           'C2RecoveryEquivalence': ['TurmiteLean.Parity.C2SearchCorrectness']}
for m in modules:
    imps = re.findall(r'(?m)^import (\S+)', mods[m])
    report(f'{m}.lean imports exactly {EXP_IMP[m]}', imps == EXP_IMP[m])
EXP_CNT = {'C2Selector': {'def': 6, 'structure': 1, 'theorem': 22}, 'C2Search': {'def': 6, 'inductive': 1, 'structure': 1, 'theorem': 26},
           'C2SearchAccount': {'def': 3, 'theorem': 21}, 'C2SearchCorrectness': {'theorem': 10},
           'C2RecoveryEquivalence': {'def': 1, 'theorem': 5}}
for m in modules:
    kinds = {}
    for k in re.findall(r"(?m)^(?:noncomputable )?(def|theorem|structure|inductive|abbrev|instance) ", mods[m]):
        kinds[k] = kinds.get(k, 0) + 1
    report(f'{m}.lean declaration counts {dict(sorted(kinds.items()))} (expected {dict(sorted(EXP_CNT[m].items()))})', kinds == EXP_CNT[m])
new_names = sorted(set(PS) - set(ps_of(PB)))
report(f'the printed statements add exactly the {sum(sum(v.values()) for v in EXP_CNT.values())} new declarations (found {len(new_names)})',
       len(new_names) == sum(sum(v.values()) for v in EXP_CNT.values()))
lr = (root/'docs/m6_c2_labels_report.md').read_bytes()
report('docs/m6_c2_labels_report.md: its first 33,875 bytes are the baseline report (sha256 4ce8b5a5…), and it is longer',
       len(lr) > 33875 and sha(lr[:33875]) == '4ce8b5a5558201d1b048865c52a67468dc84cfecf2ca2a11ed5d08c8b1efb3ee')
tail = lr[33875:].decode('utf-8')
blk = re.findall(r'\n```\n(.*?)\n```\n', tail, re.S)
report('docs/m6_c2_labels_report.md: the appended correction is labelled, quotes the withdrawn sentence, withdraws "correct only '
       'under (a)", quotes the printed c2LabelSurvey_singleton_own byte for byte from the prior evidence, says what determination '
       'is needed for and separates the five obligations',
       tail.startswith('\n## Correction (2026-11-09, appended by the m6-c2-recovery milestone): soundness versus completeness of a singleton selector\n')
       and 'The clause "correct only under (a)" is withdrawn' in tail
       and '(1) a rule f SELECTING a value is not defined — the readout returns the canonical set, and selecting from it is correct only under (a), which is not proved;' in norm(tail)
       and len(blk) == 1 and blk[0] == '\n'.join(PB.get('c2LabelSurvey_singleton_own', []))
       and 'Guaranteed recovery' in tail
       and all(x in norm(tail) for x in ('(i) the concrete selector', '(ii) an operational stopping mechanism',
                                         '(iii) the mathematical M1/M2 recovery contract of (c)', '(iv) elementary-step accounting',
                                         '(v) an executable record representation (U1)', 'none interchangeable with another',
                                         'Resolving U1 is not necessary merely to prove a theorem in the existing mathematical access model',
                                         'nothing in the archive was altered')))
print(f'{npass} passed, {nfail} failed')
print('ALL CORRESPONDENCE CHECKS PASSED' if ok else 'SOME CORRESPONDENCE CHECK FAILED')
sys.exit(0 if ok else 1)
