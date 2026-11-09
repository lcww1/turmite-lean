"""Correspondence checks of the m6-c2-labels statements (reads repository files only).

This mechanical check SUPPLEMENTS, and does not replace, the reading of the theorem statements and proofs in
docs/m6_c2_labels_report.md: it confirms that the printed statements of the verifier run, the kernel dependency
audit and the sources say what the report says they say. It ends with sys.exit(0 if ok else 1): a failed check gives a
nonzero exit status.

All paths are relative to ONE root, the environment variable CORRESPONDENCE_ROOT (default: the repository), so the
negative controls can run this same script on scratch copies of the data. With CORRESPONDENCE_DRYRUN=1 (scratch dry
runs only) an absent new report is reported as pending instead of failing.

Data: the printed statements docs/m6_c2_labels_evidence/theorem_statements.txt and the kernel dependency audit
docs/m6_c2_labels_evidence/kernel_axiom_audit.txt of the verifier run; the prior evidence's
docs/m6_c2_population_evidence/theorem_statements.txt and kernel_axiom_audit.txt (for the reviewed blocks; their
sha256 are checked against the archive); the four new modules TurmiteLean/Parity/{C2Labels,C2LabelHistory,
C2LabelCorrespondence,C2LabelDetermination}.lean; the reviewed sources (sha256 against the baseline b7a29a9e);
docs/m6_c2_population_report.md (its 27,131-byte prefix and the appended correction); docs/m6_c2_labels_report.md
(scope sentences).

Normalisation of printed statements (PS): whitespace runs become one space; the qualifying prefixes
"TurmiteLean.Parity." and "TurmiteLean." are dropped. The printer elides the proof argument of `returnTime`
(`blank_blockAligned.finiteRotorSupport`) as `⋯`, prints `c.1`/`c.2` as `c.fst`/`c.snd`, `l[n]'h` as `l[n]`,
`∃ h : P, ∃ j, Q` as `∃ h j, Q`, a `Fin` value as `↑v` and `¬ a ∈ l` as `¬a ∈ l`. A source block is the text of a
declaration from its keyword line to the next blank line (its docstring, which precedes the keyword line, is
excluded); `code` is the source with every comment blanked.

The commission's audit list (item 7: "raw-bit orientation, all-half-edge coverage, receipt provenance, the readiness
gate, empty versus incomplete results, both directions of Λ equality, actual-return witnesses for both labels,
unchanged transcripts and read accounts, and absence of semantic decisions in operational definitions") and the
brief's §6 step 14: (a) operational purity; (b) raw-bit orientation; (c) all-half-edge coverage; (d) receipt
provenance; (e) the readiness gate; (f) empty versus incomplete; (g) both directions of Λ; (h) actual-return
witnesses for both labels; (i) unchanged transcripts and read accounts; (j) determinism and stability; (k) the
reviewed blocks identical to the prior evidence's; (l) scope sentences; (m) no evaluation, no placeholder, imports,
declaration counts and the preserved report prefix."""
import hashlib, os, re, sys
from pathlib import Path
root = Path(os.environ.get('CORRESPONDENCE_ROOT', '/Users/liamwelsh/Claude/turmite-lean'))
dryrun = os.environ.get('CORRESPONDENCE_DRYRUN') == '1'
modules = ('C2Labels', 'C2LabelHistory', 'C2LabelCorrespondence', 'C2LabelDetermination')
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
EV = root/'docs/m6_c2_labels_evidence'; PRIOR = root/'docs/m6_c2_population_evidence'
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
FORB = re.compile(r'historyParity|returnTime|\bW\b|RealisesArcs|OracleCorrect|blankLabelSet|DeterminedByData|c2Compare|'
                  r'c2Observe|observation|exploration|blankReplay\b|tableFossilPipeline|c2ReadsOf|rotorLookup|rotorSample|'
                  r'visitedLookup|Classical|choose|choice|decide \(R\.|R\.|getD|get!|\]!|default|\bnot\b|!|bne|xor|'
                  r'\bstep\b|\brun\b|budget|\.fst\b|\.1\b')
finite = ['parityOfBit', 'C2Receipt.label', 'c2AcceptedLabels', 'c2LabelSet', 'C2LabelReadout', 'C2LabelReadout.population',
          'C2LabelReadout.transcript', 'C2LabelReadout.reads', 'C2LabelReadout.readBound', 'C2LabelReadout.isComplete',
          'C2LabelReadout.contributions', 'C2LabelReadout.labels', 'c2Contributions', 'c2LabelReadout']
boundary = ['c2LabelSurvey']
statement_side = ['C2LabelReadout.IsComplete', 'C2LabelReadout.HasLabel']
operational = finite + boundary
SIG_OBS = 'observationIncomplete'  # the constructor name of the reviewed population type, whitelisted

print('== (a) operational purity: no semantic decision, no replay, geometry, oracle or record read in a definition')
all_op = re.findall(r"(?m)^(?:noncomputable )?(?:def|structure|inductive) ([\w.']+)", src)
report(f'the def/inductive declarations of the four modules are exactly the {len(operational)} operational and '
       f'{len(statement_side)} statement-side ones', sorted(all_op) == sorted(operational + statement_side))
nc = re.findall(r"(?m)^noncomputable (?:def|structure|inductive) ([\w.']+)", src)
report(f'noncomputable exactly on the boundary user {boundary} (found: {nc})', nc == boundary)
for n in finite + statement_side:
    b = block(n)
    f = sorted(set(FORB.findall(b.replace(SIG_OBS, 'OBSINC'))))
    report(f'{n}: no forbidden token in its source block (found: {f or "none"}; the constructor name {SIG_OBS} whitelisted)', not f)
sb = block('c2LabelSurvey')
sig, body = sb.split(':=', 1)
report('c2LabelSurvey: its signature binds exactly R, o, ov, e and fuel (R occurs as a BINDER there, whitelisted for `R.`)',
       re.findall(r'\((\w+) :', sig) == ['R', 'o', 'ov', 'e', 'fuel'])
report('c2LabelSurvey: its body is exactly `c2LabelReadout (c2Survey R o ov fuel) e` (c2Survey invoked ONCE, its captured result read)',
       norm(body) == 'c2LabelReadout (c2Survey R o ov fuel) e' and body.count('c2Survey') == 1)
report('c2LabelSurvey: no forbidden token in its body', not FORB.findall(body))
lb = block('c2LabelSet')
report('c2LabelSet: its only decisions are the two whitelisted decidable equalities on Fin 2, `decide (q.2 = ⟨0, …⟩)` and '
       '`decide (q.2 = ⟨1, …⟩)` (no record decision)',
       lb.count('decide') == 2 and 'decide (q.2 = ⟨0, Nat.zero_lt_succ 1⟩)' in lb and 'decide (q.2 = ⟨1, Nat.lt_succ_self 1⟩)' in lb)
for n in operational + statement_side:
    if n != 'c2LabelSet':
        report(f'{n}: no decide in its block', 'decide' not in cblock(n))
report('no instance, no Decidable, no simp and no unfold in the code of the four modules',
       not re.search(r'(?m)^instance\b|\bDecidable\b|\bsimp\b|\bunfold\b', code))
dec_all = [m.start() for m in re.finditer(r'\bdecide\b', code)]
dec_fin = [p for p in dec_all if re.match(r'decide \(q\.2 = (⟨[01], [^⟩]*⟩|0|1|v)\)', code[p:])]
dec_tac = [p for p in dec_all if re.search(r'(by|<;>)\s*$', code[max(0, p - 6):p])]
report(f'every decide in the code is either the Fin 2 label test `decide (q.2 = …)` (in c2LabelSet and in the theorems that '
       f'restate it: {len(dec_fin)}) or a proof tactic `by decide`/`<;> decide` on a closed goal ({len(dec_tac)}); total {len(dec_all)}',
       len(dec_fin) + len(dec_tac) == len(dec_all) and not set(dec_fin) & set(dec_tac))
EXP_SIG = {'c2LabelReadout': 'C2Population → LatticeHalfEdge → C2LabelReadout',
           'c2LabelSurvey': '(R : StoredArcState) → ({ c // ¬R.Material c } → Rotor) → ({ u // ¬R.erase.NDom u } → Bool) → LatticeHalfEdge → Nat → C2LabelReadout',
           'c2Contributions': 'C2Population → LatticeHalfEdge → List (Nat × Parity)',
           'C2Receipt.label': '{D : List Cell} → C2Receipt D → LatticeHalfEdge → Parity',
           'parityOfBit': 'Bool → Parity', 'c2LabelSet': 'List (Nat × Parity) → List Parity'}
for n, e in EXP_SIG.items():
    report(f'printed signature of {n} is exactly: {e} (no R, index, oracle or proof enters the readout)' if n != 'c2LabelSurvey'
           else f'printed signature of {n} is exactly: {e}', PS.get(n) == e)
for n in finite + statement_side:
    report(f'kernel-audit line of {n}: {KA.get(n)} (expected: no axioms)', KA.get(n) == FREE)
report(f'kernel-audit line of the boundary user c2LabelSurvey: {KA.get("c2LabelSurvey")}', KA.get('c2LabelSurvey') == CLASSICAL)
report('blankReplayParity (the reviewed decoder): printed statement and kernel record identical to the prior evidence; no axioms',
       RB.get('blankReplayParity') == PB.get('blankReplayParity') and KA.get('blankReplayParity') == KP.get('blankReplayParity') == FREE)

print('== (b) raw-bit orientation')
pb = norm(block('parityOfBit'))
report('raw-bit orientation: parityOfBit\'s source is exactly the two arms `| false => ⟨0, Nat.zero_lt_succ 1⟩` and '
       '`| true => ⟨1, Nat.lt_succ_self 1⟩` (false to the value 0, true to the value 1)',
       pb == 'def parityOfBit : Bool → Parity | false => ⟨0, Nat.zero_lt_succ 1⟩ | true => ⟨1, Nat.lt_succ_self 1⟩')
report('raw-bit orientation: printed parityOfBit_false : parityOfBit false = 0 and parityOfBit_true : parityOfBit true = 1',
       PS.get('parityOfBit_false') == 'parityOfBit false = 0' and PS.get('parityOfBit_true') == 'parityOfBit true = 1')
report('raw-bit orientation: printed parityOfBit_val : ∀ (b : Bool), ↑(parityOfBit b) = b.toNat',
       PS.get('parityOfBit_val') == '∀ (b : Bool), ↑(parityOfBit b) = b.toNat')
report('raw-bit orientation: printed parityOfBit_eq_of_val : ∀ (b : Bool) (v : Parity), b.toNat = ↑v → parityOfBit b = v',
       PS.get('parityOfBit_eq_of_val') == '∀ (b : Bool) (v : Parity), b.toNat = ↑v → parityOfBit b = v')
report('raw-bit orientation: C2Receipt.label\'s source is exactly `parityOfBit (blankReplayParity r.candidate.2 e)` on the '
       'ORIGINAL snapshot r.candidate.2 (never .1/.fst)',
       norm(block('C2Receipt.label')) == 'def C2Receipt.label {D : List Cell} (r : C2Receipt D) (e : LatticeHalfEdge) : Parity := '
       'parityOfBit (blankReplayParity r.candidate.2 e)')
report('raw-bit orientation: printed C2Receipt.label_eq : r.label e = parityOfBit (blankReplayParity r.candidate.snd e)',
       PS.get('C2Receipt.label_eq') == '∀ {D : List Cell} (r : C2Receipt D) (e : LatticeHalfEdge), r.label e = parityOfBit (blankReplayParity r.candidate.snd e)')
comp = re.compile(r'!|\bnot\b|bne|xor|1 -|- 1')
report('no complement token (!, not, bne, xor, 1 -, - 1) in any operational block',
       not any(comp.search(cblock(n)) for n in operational + statement_side))
report('the bit path (parityOfBit, C2Receipt.label, c2LabelSet) contains no + or - at all; `+ 1` occurs only as the '
       'position counter `(i + 1)` of c2AcceptedLabels',
       not any(re.search(r'[+\-]', cblock(n).replace('++', '')) for n in ('parityOfBit', 'C2Receipt.label', 'c2LabelSet'))
       and all('+ 1' not in cblock(n) for n in operational + statement_side if n != 'c2AcceptedLabels')
       and cblock('c2AcceptedLabels').count('+ 1') == 1 and 'c2AcceptedLabels e (i + 1) rest' in cblock('c2AcceptedLabels'))
report('no node-(7)/node-(11) formula or origin-label adjustment in the code (no Node7, Node11, origin, adjust)',
       not re.search(r'Node7|Node11|origin|adjust', code))

print('== (c) all-half-edge coverage')
EXP_HIST = ('∀ (D₀ : List Cell) (c : Nat × BlankReplayState (dedupCells D₀)), c ∈ (blankReplay D₀).candidates → ∃ j, '
            'j % 2 = 1 ∧ c.fst = returnTime blank ⋯ j ∧ ∀ (e : LatticeHalfEdge), parityOfBit (blankReplayParity c.snd e) = '
            'historyParity blank blank_blockAligned j e')
ph = PS.get('c2Candidate_label_history', '')
head, sep, tail_h = ph.partition('∀ (e : LatticeHalfEdge), ')
prem = head.split('∃ j,')[0]
report('all half-edges: printed c2Candidate_label_history is exactly the commission\'s statement: one odd j identified by '
       'the captured time and, for EVERY half-edge e, the decoded label equals historyParity blank blank_blockAligned j e',
       ph == EXP_HIST)
report('all half-edges: no hypothesis before the binder ∀ (e : LatticeHalfEdge) mentions e.cell, ∈ D₀, visited or a '
       'domain-membership condition (the only premise is the candidate membership)',
       bool(sep) and not re.search(r'e\.cell|∈ D₀|visited|∈ dedupCells', prem)
       and [p.strip() for p in prem.split('(dedupCells D₀)), ', 1)[-1].split('→') if p.strip()] == ['c ∈ (blankReplay D₀).candidates'])
report('all half-edges: nothing between ∀ (e : LatticeHalfEdge) and the label equation (no premise on e)',
       '→' not in tail_h and tail_h.startswith('parityOfBit (blankReplayParity c.snd e) = '))
EXP_CASES = {
    'c2Label_own_endpoint': '∀ {D : List Cell} (st : BlankReplayState D) (e : LatticeHalfEdge) (h : e.cell ∈ D), parityOfBit (blankReplayParity st e) = parityOfBit (st.parities ⟨e.cell, h⟩ e.side)',
    'c2Label_opposite_endpoint': '∀ {D : List Cell} (st : BlankReplayState D) (e : LatticeHalfEdge), ¬e.cell ∈ D → ∀ (h\' : (cross e).cell ∈ D), parityOfBit (blankReplayParity st e) = parityOfBit (st.parities ⟨(cross e).cell, h\'⟩ (cross e).side)',
    'c2Label_neither_endpoint': '∀ {D : List Cell} (st : BlankReplayState D) (e : LatticeHalfEdge), ¬e.cell ∈ D → ¬(cross e).cell ∈ D → parityOfBit (blankReplayParity st e) = 0'}
for n, e in EXP_CASES.items():
    report(f'the decoder case {n}: printed statement exactly as expected', PS.get(n) == e)
for n, lem in (('c2Label_own_endpoint', 'blankReplayParity_of_mem'), ('c2Label_opposite_endpoint', 'blankReplayParity_of_cross_mem'),
               ('c2Label_neither_endpoint', 'blankReplayParity_of_not_mem')):
    report(f'{n}: proved from the reviewed {lem} (its justification), whose printed statement is identical to the prior evidence',
           lem in cblock(n) and RB.get(lem) == PB.get(lem) and lem in RB)
report('c2Candidate_label_history: proved from the reviewed replay soundness and parity correspondence '
       'blankReplay_candidate_sound_general (unchanged) and the bridge parityOfBit_eq_of_val',
       'blankReplay_candidate_sound_general' in cblock('c2Candidate_label_history') and 'parityOfBit_eq_of_val' in cblock('c2Candidate_label_history')
       and RB.get('blankReplay_candidate_sound_general') == PB.get('blankReplay_candidate_sound_general'))
pn = PS.get('c2Candidate_label_history_neither', '')
report('c2Candidate_label_history_neither: printed with the neither-endpoint premises AFTER the binder ∀ (e : LatticeHalfEdge) and conclusion = 0',
       pn.endswith('∀ (e : LatticeHalfEdge), ¬e.cell ∈ dedupCells D₀ → ¬(cross e).cell ∈ dedupCells D₀ → historyParity blank blank_blockAligned j e = 0'))
pr = PS.get('c2Survey_receipt_label', '')
report('c2Survey_receipt_label: concludes, for EVERY half-edge, r.label e = historyParity blank blank_blockAligned j e, with j odd, '
       'identified by r.candidate.fst = returnTime blank ⋯ j and the full package at j',
       pr.endswith('∃ j, j % 2 = 1 ∧ r.candidate.fst = returnTime blank ⋯ j ∧ RealisesArcs R blank j ∧ RotorOracleCorrect blank blank_blockAligned j R o ∧ VisOracleCorrect blank blank_blockAligned j R.erase ov ∧ ∀ (e : LatticeHalfEdge), r.label e = historyParity blank blank_blockAligned j e')
       and 'r.outcome.IsAccepted →' in pr)
pp = PS.get('c2Survey_position_label', '')
report('c2Survey_position_label: concludes, for EVERY half-edge, the decoded label of the n-th candidate equals the actual label at its j',
       pp.endswith('∀ (e : LatticeHalfEdge), parityOfBit (blankReplayParity (blankReplay (exploration R ov fuel).positives).candidates[n].snd e) = historyParity blank blank_blockAligned j e'))
for n in ('c2Survey_receipt_label', 'c2Survey_position_label'):
    b = cblock(n)
    report(f'{n}: the index of the compatibility theorem and the index of the replay soundness are identified through the '
           f'captured-time equations and returnTime_inj (no assumed equality of indices in its signature)',
           'returnTime_inj' in b and 'c2Candidate_label_history' in b and not re.search(r'j₁ = j₂|j = j\'', b.split(':= by', 1)[0]))
report('c2Survey_receipt_label: compatibility derived from acceptance through the reviewed c2Survey_receipt_compatibility '
       '(printed statement identical to the prior evidence)',
       'c2Survey_receipt_compatibility' in cblock('c2Survey_receipt_label')
       and RB.get('c2Survey_receipt_compatibility') == PB.get('c2Survey_receipt_compatibility'))

print('== (d) receipt provenance')
ab = norm(block('c2AcceptedLabels'))
report('c2AcceptedLabels: its source tags each ACCEPTED receipt with its position, `[(i, r.label e)]`, and recurses with (i + 1)',
       ab == 'def c2AcceptedLabels {D : List Cell} (e : LatticeHalfEdge) : Nat → List (C2Receipt D) → List (Nat × Parity) '
             '| _, [] => [] | i, r :: rest => (if r.outcome.isAcceptedB then [(i, r.label e)] else []) ++ c2AcceptedLabels e (i + 1) rest')
report('c2AcceptedLabels: no indexing operator, getElem, get or default in its block (no index is looked up)',
       not re.search(r"\w\[|\]'|getElem|\.get\b|getD|default|!", cblock('c2AcceptedLabels')))
report('no deduplication, filtering, sorting or reordering of receipts in any operational block',
       not any(re.search(r'dedup|filter|sort|eraseDups|reverse|insert', cblock(n)) for n in operational + statement_side))
report('printed mem_c2AcceptedLabels: ∃ m h, n = i + m ∧ rs[m].outcome.IsAccepted ∧ v = rs[m].label e (the bound derived from the receipt list)',
       PS.get('mem_c2AcceptedLabels') == '∀ {D : List Cell} (e : LatticeHalfEdge) (i : Nat) (rs : List (C2Receipt D)) (n : Nat) (v : Parity), (n, v) ∈ c2AcceptedLabels e i rs ↔ ∃ m h, n = i + m ∧ rs[m].outcome.IsAccepted ∧ v = rs[m].label e')
report('printed c2Contributions_positions : List.map Prod.fst (c2Contributions p e) = p.acceptedPositions (the provenance '
       'positions ARE the reviewed accepted positions)',
       PS.get('c2Contributions_positions') == '∀ (p : C2Population) (e : LatticeHalfEdge), List.map Prod.fst (c2Contributions p e) = p.acceptedPositions')
report('printed c2AcceptedLabels_map_fst : List.map Prod.fst (c2AcceptedLabels e i rs) = c2AcceptedPositions i (List.map C2Receipt.outcome rs)',
       PS.get('c2AcceptedLabels_map_fst', '').endswith('List.map Prod.fst (c2AcceptedLabels e i rs) = c2AcceptedPositions i (List.map C2Receipt.outcome rs)'))
report('printed mem_c2Contributions: ∃ m h, n = m ∧ rs[m].outcome.IsAccepted ∧ v = rs[m].label e',
       PS.get('mem_c2Contributions', '').endswith('(n, v) ∈ c2Contributions (C2Population.assembled obs rs) e ↔ ∃ m h, n = m ∧ rs[m].outcome.IsAccepted ∧ v = rs[m].label e'))
report('c2Contributions: its source is a match on the population, the assembled arm `c2AcceptedLabels e 0 rs`',
       norm(block('c2Contributions')) == 'def c2Contributions (p : C2Population) (e : LatticeHalfEdge) : List (Nat × Parity) := '
       'match p with | .observationIncomplete _ => [] | .assembled _ rs => c2AcceptedLabels e 0 rs')

print('== (e) the readiness gate')
report('the readiness gate: c2LabelReadout\'s source is exactly `if p.ready = true then C2LabelReadout.complete p '
       '(c2Contributions p e) (c2LabelSet (c2Contributions p e)) else C2LabelReadout.incomplete p` (the reviewed C2Population.ready)',
       norm(block('c2LabelReadout')) == 'def c2LabelReadout (p : C2Population) (e : LatticeHalfEdge) : C2LabelReadout := '
       'if p.ready = true then C2LabelReadout.complete p (c2Contributions p e) (c2LabelSet (c2Contributions p e)) '
       'else C2LabelReadout.incomplete p')
report('the readiness gate: printed c2LabelReadout_of_not_ready concludes `= C2LabelReadout.incomplete p`',
       PS.get('c2LabelReadout_of_not_ready') == '∀ (p : C2Population) (e : LatticeHalfEdge), p.ready = false → c2LabelReadout p e = C2LabelReadout.incomplete p')
report('the readiness gate: printed c2LabelReadout_of_ready concludes `= C2LabelReadout.complete p (c2Contributions p e) (c2LabelSet (c2Contributions p e))`',
       PS.get('c2LabelReadout_of_ready') == '∀ (p : C2Population) (e : LatticeHalfEdge), p.ready = true → c2LabelReadout p e = C2LabelReadout.complete p (c2Contributions p e) (c2LabelSet (c2Contributions p e))')
report('the readiness gate: printed c2LabelReadout_isComplete_iff is `(c2LabelReadout p e).IsComplete ↔ p.ready = true`',
       PS.get('c2LabelReadout_isComplete_iff') == '∀ (p : C2Population) (e : LatticeHalfEdge), (c2LabelReadout p e).IsComplete ↔ p.ready = true')
report('the readiness gate: printed c2LabelReadout_ready_of_labels (a labelled result is produced only by a ready population)',
       PS.get('c2LabelReadout_ready_of_labels') == '∀ (p : C2Population) (e : LatticeHalfEdge) (ls : List Parity), (c2LabelReadout p e).labels = some ls → p.ready = true')
report('the readiness gate: the reviewed C2Population.ready: printed statement and kernel record identical to the prior evidence',
       RB.get('C2Population.ready') == PB.get('C2Population.ready') and KA.get('C2Population.ready') == KP.get('C2Population.ready'))

print('== (f) empty versus incomplete')
ib = norm(block('C2LabelReadout'))
report('empty versus incomplete: the constructor C2LabelReadout.incomplete has exactly ONE field, the population (no list); '
       'complete carries the population, the tagged contributions and the labels',
       ib == 'inductive C2LabelReadout where | incomplete (p : C2Population) | complete (p : C2Population) (cs : List (Nat × Parity)) (ls : List Parity)')
report('empty versus incomplete: C2LabelReadout.labels maps incomplete to none (never some []) and complete to some ls',
       norm(block('C2LabelReadout.labels')) == 'def C2LabelReadout.labels : C2LabelReadout → Option (List Parity) | .incomplete _ => none | .complete _ _ ls => some ls')
report('empty versus incomplete: C2LabelReadout.contributions maps incomplete to none',
       norm(block('C2LabelReadout.contributions')) == 'def C2LabelReadout.contributions : C2LabelReadout → Option (List (Nat × Parity)) | .incomplete _ => none | .complete _ cs _ => some cs')
report('empty versus incomplete: C2LabelReadout.HasLabel is False on incomplete',
       norm(block('C2LabelReadout.HasLabel')) == 'def C2LabelReadout.HasLabel (r : C2LabelReadout) (v : Parity) : Prop := match r with | .incomplete _ => False | .complete _ _ ls => v ∈ ls')
report('empty versus incomplete: printed c2LabelReadout_labels_of_not_ready : … = none',
       PS.get('c2LabelReadout_labels_of_not_ready') == '∀ (p : C2Population) (e : LatticeHalfEdge), p.ready = false → (c2LabelReadout p e).labels = none')
report('empty versus incomplete: printed c2LabelSet_cases lists the four values [], [0], [1], [0, 1]',
       PS.get('c2LabelSet_cases') == '∀ (cs : List (Nat × Parity)), c2LabelSet cs = [] ∨ c2LabelSet cs = [0] ∨ c2LabelSet cs = [1] ∨ c2LabelSet cs = [0, 1]')
report('the completed-empty, completed-singleton and completed-two-label results are characterised (c2LabelSet_eq_nil_iff, '
       'c2LabelSet_eq_singleton_iff, c2LabelSet_eq_pair_iff), with no duplicate and at most two labels',
       PS.get('c2LabelSet_eq_nil_iff') == '∀ (cs : List (Nat × Parity)), c2LabelSet cs = [] ↔ ∀ (n : Nat) (v : Parity), ¬(n, v) ∈ cs'
       and PS.get('c2LabelSet_eq_singleton_iff') == '∀ (cs : List (Nat × Parity)) (v : Parity), c2LabelSet cs = [v] ↔ (∃ n, (n, v) ∈ cs) ∧ ∀ (n : Nat) (w : Parity), (n, w) ∈ cs → w = v'
       and PS.get('c2LabelSet_eq_pair_iff') == '∀ (cs : List (Nat × Parity)), c2LabelSet cs = [0, 1] ↔ (∃ n, (n, 0) ∈ cs) ∧ ∃ n, (n, 1) ∈ cs'
       and PS.get('c2LabelSet_nodup') == '∀ (cs : List (Nat × Parity)), (c2LabelSet cs).Nodup'
       and PS.get('c2LabelSet_length_le') == '∀ (cs : List (Nat × Parity)), (c2LabelSet cs).length ≤ 2')
report('no definition selects one label from [0, 1] (no head, getLast, min, max or indexing in an operational block)',
       not any(re.search(r'\bhead\b|getLast|\bmin\b|\bmax\b|\.head|\w\[', cblock(n)) for n in operational + statement_side))

print('== (g) both directions of Λ')
EXP_IFF = ('∀ (i : Nat) (R : StoredArcState) (o : { c // ¬R.Material c } → Rotor) (ov : { u // ¬R.erase.NDom u } → Bool) '
           '(e : LatticeHalfEdge) (fuel : Nat), RealisesArcs R blank i → RotorOracleCorrect blank blank_blockAligned i R o → '
           'VisOracleCorrect blank blank_blockAligned i R.erase ov → (c2Survey R o ov fuel).ready = true → ∀ (v : Parity), '
           '(c2LabelSurvey R o ov e fuel).HasLabel v ↔ blankLabelSet R o ov e v')
pi = PS.get('c2LabelSurvey_hasLabel_iff', '')
report('both directions of Λ: printed c2LabelSurvey_hasLabel_iff is exactly the ↔ `(c2LabelSurvey R o ov e fuel).HasLabel v ↔ '
       'blankLabelSet R o ov e v` with the hypotheses RealisesArcs, RotorOracleCorrect, VisOracleCorrect at i and readiness, '
       'and NOTHING ELSE (no completion premise, no bound, no index hypothesis on a witness)', pi == EXP_IFF)
prems = [p.strip() for p in pi.split('∀ (v : Parity),')[0].split('(fuel : Nat),', 1)[-1].split('→') if p.strip()]
report(f'both directions of Λ: the hypotheses are exactly hR, ho, hov, hready (found {prems})',
       prems == ['RealisesArcs R blank i', 'RotorOracleCorrect blank blank_blockAligned i R o',
                 'VisOracleCorrect blank blank_blockAligned i R.erase ov', '(c2Survey R o ov fuel).ready = true']
       and '(exploration R ov fuel).queue = []' not in pi)
hb = cblock('c2LabelSurvey_hasLabel_iff')
report('both directions of Λ: soundness through c2Survey_contribution_history (a contributing accepted receipt), completeness '
       'through the reviewed c2Survey_covers_compatible (an accepted representative of ANY witness), completion from readiness',
       'c2Survey_contribution_history' in hb and 'c2Survey_covers_compatible' in hb and 'c2Survey_ready_complete' in hb
       and 'constructor' in hb)
cb = cblock('c2Survey_contribution_history')
report('the soundness core c2Survey_contribution_history starts from the contributing accepted RECEIPT (c2Survey_of_complete, '
       'mem_c2Contributions, c2Survey_receipt_label)',
       all(t in cb for t in ('c2Survey_of_complete', 'mem_c2Contributions', 'c2Survey_receipt_label', 'c2Survey_ready_complete')))
report('Λ is never restricted: no bounded_labels_iff, blankLabelSet_iff_bounded, bounded_representative or projectedStateBound '
       'in the code of the four modules',
       not re.search(r'bounded_labels_iff|blankLabelSet_iff_bounded|bounded_representative|projectedStateBound', code))
report('blankLabelSet: printed statement and kernel record identical to the prior evidence (UNCHANGED Λ)',
       'blankLabelSet' in RB and RB['blankLabelSet'] == PB.get('blankLabelSet') and KA.get('blankLabelSet') == KP.get('blankLabelSet'))
BL = root/'TurmiteLean/Parity/BoundedLabels.lean'
report('BoundedLabels.lean byte-identical to the baseline b7a29a9e (sha256 ce75e531…)',
       sha(BL.read_bytes()) == 'ce75e531a533723654f329d9a90df7a562f10a9da9a023513db7a45dc76dfd9a')
report('printed c2LabelSurvey_labels_iff: under the same four hypotheses, ∃ cs ls, the readout is complete with ls and ∀ v, v ∈ ls ↔ blankLabelSet R o ov e v',
       PS.get('c2LabelSurvey_labels_iff', '').endswith('(c2Survey R o ov fuel).ready = true → ∃ cs ls, c2LabelSurvey R o ov e fuel = C2LabelReadout.complete (c2Survey R o ov fuel) cs ls ∧ ∀ (v : Parity), v ∈ ls ↔ blankLabelSet R o ov e v'))
po = PS.get('c2LabelSurvey_own', ''); pne = PS.get('c2LabelSurvey_labels_ne_nil', '')
report('the input\'s own label and nonemptiness: the oddness premise i % 2 = 1 explicit in c2LabelSurvey_own and c2LabelSurvey_labels_ne_nil',
       '(fuel : Nat), i % 2 = 1 → RealisesArcs R blank i →' in po and po.endswith('(c2LabelSurvey R o ov e fuel).HasLabel (historyParity blank blank_blockAligned i e)')
       and '(fuel : Nat), i % 2 = 1 → RealisesArcs R blank i →' in pne and pne.endswith('ls ≠ []'))

print('== (h) actual-return witnesses for both labels')
EXP_TWO = ('∀ (i : Nat) (R : StoredArcState) (o : { c // ¬R.Material c } → Rotor) (ov : { u // ¬R.erase.NDom u } → Bool) '
           '(e : LatticeHalfEdge) (fuel : Nat), RealisesArcs R blank i → RotorOracleCorrect blank blank_blockAligned i R o → '
           'VisOracleCorrect blank blank_blockAligned i R.erase ov → (c2LabelSurvey R o ov e fuel).labels = some [0, 1] → '
           '∃ j₀ j₁, j₀ % 2 = 1 ∧ j₁ % 2 = 1 ∧ RealisesArcs R blank j₀ ∧ RotorOracleCorrect blank blank_blockAligned j₀ R o ∧ '
           'VisOracleCorrect blank blank_blockAligned j₀ R.erase ov ∧ RealisesArcs R blank j₁ ∧ RotorOracleCorrect blank '
           'blank_blockAligned j₁ R o ∧ VisOracleCorrect blank blank_blockAligned j₁ R.erase ov ∧ historyParity blank '
           'blank_blockAligned j₀ e = 0 ∧ historyParity blank blank_blockAligned j₁ e = 1 ∧ historyParity blank '
           'blank_blockAligned j₀ e ≠ historyParity blank blank_blockAligned j₁ e')
pt = PS.get('c2LabelSurvey_two_labels', '')
report('actual-return witnesses for both labels: printed c2LabelSurvey_two_labels exactly as expected (two odd actual blank '
       'returns with the package, labels 0 and 1, different), with ONE R, ONE o and ONE ov', pt == EXP_TWO
       and not re.search(r"\bo'|\bov'|\bR'|o₁|o₂|ov₁|ov₂", pt))
pnd = PS.get('c2LabelSurvey_two_labels_not_determined', '')
report('c2LabelSurvey_two_labels_not_determined: retains the hypothesis `(c2LabelSurvey R o ov e fuel).labels = some [0, 1]` and concludes ¬DeterminedByData',
       '(c2LabelSurvey R o ov e fuel).labels = some [0, 1] → ¬DeterminedByData' in pnd and pnd.endswith('¬DeterminedByData'))
pds = PS.get('determinedByData_eventually_singleton', '')
report('determinedByData_eventually_singleton: DeterminedByData is a HYPOTHESIS (first premise), the oddness i % 2 = 1 explicit, '
       'eventual singleton with the actual label and stability',
       pds.startswith('DeterminedByData → ∀ (i : Nat) (R : StoredArcState)') and '(e : LatticeHalfEdge), i % 2 = 1 → RealisesArcs R blank i →' in pds
       and pds.endswith('∃ N, ∀ (fuel : Nat), N ≤ fuel → (c2LabelSurvey R o ov e fuel).labels = some [historyParity blank blank_blockAligned i e] ∧ c2LabelSurvey R o ov e fuel = c2LabelSurvey R o ov e N'))
psg = PS.get('c2LabelSurvey_singleton', '')
report('c2LabelSurvey_singleton: from the occurrence `= some [v]`, every compatible odd return j has historyParity … j e = v',
       psg.endswith('(c2LabelSurvey R o ov e fuel).labels = some [v] → ∀ (j : Nat), j % 2 = 1 → RealisesArcs R blank j → RotorOracleCorrect blank blank_blockAligned j R o → VisOracleCorrect blank blank_blockAligned j R.erase ov → historyParity blank blank_blockAligned j e = v'))
report('c2LabelSurvey_singleton_own: the oddness premise explicit; conclusion historyParity blank blank_blockAligned i e = v',
       PS.get('c2LabelSurvey_singleton_own', '').endswith('(c2LabelSurvey R o ov e fuel).labels = some [v] → historyParity blank blank_blockAligned i e = v')
       and '(fuel : Nat), i % 2 = 1 →' in PS.get('c2LabelSurvey_singleton_own', ''))
report('DeterminedByData: printed statement and kernel record identical to the prior evidence (unchanged)',
       'DeterminedByData' in RB and RB['DeterminedByData'] == PB.get('DeterminedByData') and KA.get('DeterminedByData') == KP.get('DeterminedByData'))
DE = root/'TurmiteLean/Parity/DeterminationEquivalence.lean'
report('DeterminationEquivalence.lean byte-identical to the baseline b7a29a9e (sha256 90599290…)',
       sha(DE.read_bytes()) == '9059929025f7ca6759025bdda4757608a08e0ba38ecd6d165238f5f1d45bc18a')
report('no theorem of the four modules concludes DeterminedByData (it is neither proved nor claimed) or a label occurrence on R without its hypothesis',
       not any(PS.get(n, '').endswith(' DeterminedByData') or PS.get(n, '') == 'DeterminedByData' for n in PS if n not in PB))

print('== (i) unchanged transcripts and read accounts')
EXP_I = {
    'c2LabelReadout_transcript': '∀ (p : C2Population) (e : LatticeHalfEdge), (c2LabelReadout p e).transcript = p.transcript',
    'c2LabelReadout_reads': '∀ (p : C2Population) (e : LatticeHalfEdge), (c2LabelReadout p e).reads = p.reads',
    'c2LabelReadout_readBound': '∀ (p : C2Population) (e : LatticeHalfEdge), (c2LabelReadout p e).readBound = p.readBound',
    'c2LabelReadout_population': '∀ (p : C2Population) (e : LatticeHalfEdge), (c2LabelReadout p e).population = p',
    'c2LabelSurvey_transcript': '∀ (R : StoredArcState) (o : { c // ¬R.Material c } → Rotor) (ov : { u // ¬R.erase.NDom u } → Bool) (e : LatticeHalfEdge) (fuel : Nat), (c2LabelSurvey R o ov e fuel).transcript = (observation R o ov fuel).transcript',
    'c2LabelSurvey_reads': '∀ (R : StoredArcState) (o : { c // ¬R.Material c } → Rotor) (ov : { u // ¬R.erase.NDom u } → Bool) (e : LatticeHalfEdge) (fuel : Nat), (c2LabelSurvey R o ov e fuel).reads = (c2Survey R o ov fuel).reads',
    'c2LabelSurvey_readBound': '∀ (R : StoredArcState) (o : { c // ¬R.Material c } → Rotor) (ov : { u // ¬R.erase.NDom u } → Bool) (e : LatticeHalfEdge) (fuel : Nat), (c2LabelSurvey R o ov e fuel).readBound = (c2Survey R o ov fuel).readBound',
    'c2LabelSurvey_population': '∀ (R : StoredArcState) (o : { c // ¬R.Material c } → Rotor) (ov : { u // ¬R.erase.NDom u } → Bool) (e : LatticeHalfEdge) (fuel : Nat), (c2LabelSurvey R o ov e fuel).population = c2Survey R o ov fuel'}
for n, e in EXP_I.items():
    report(f'unchanged transcripts and read accounts: printed {n} exactly as expected', PS.get(n) == e)
for n, proj in (('C2LabelReadout.transcript', 'List Query := r.population.transcript'), ('C2LabelReadout.reads', 'List (Nat × C2Read) := r.population.reads'),
                ('C2LabelReadout.readBound', 'Nat := r.population.readBound')):
    report(f'{n}: its source is the projection through .population (no ++, no flatMap)',
           norm(block(n)) == f'def {n} (r : C2LabelReadout) : {proj}' and '++' not in block(n) and 'flatMap' not in block(n))
report('C2LabelReadout.population: both constructors retain their population',
       norm(block('C2LabelReadout.population')) == 'def C2LabelReadout.population : C2LabelReadout → C2Population | .incomplete p => p | .complete p _ _ => p')

print('== (j) determinism and stability')
pdet = PS.get('c2LabelSurvey_det', '')
report('c2LabelSurvey_det: the single hypothesis ∀ (q : Query), q ∈ (observation R o ov fuel).transcript → Query.AgreesWith R o\' ov\' q, '
       'conclusion the whole readout equality, through the reviewed c2Survey_det',
       pdet == '∀ (R : StoredArcState) (o o\' : { c // ¬R.Material c } → Rotor) (ov ov\' : { u // ¬R.erase.NDom u } → Bool) (e : LatticeHalfEdge) (fuel : Nat), (∀ (q : Query), q ∈ (observation R o ov fuel).transcript → Query.AgreesWith R o\' ov\' q) → c2LabelSurvey R o\' ov\' e fuel = c2LabelSurvey R o ov e fuel'
       and 'c2Survey_det' in cblock('c2LabelSurvey_det') and RB.get('c2Survey_det') == PB.get('c2Survey_det'))
pch = PS.get('c2LabelSurvey_det_chain', '')
concl = pch.split('Query.AgreesWith R o\' ov\' q) → ', 1)[-1]
report('c2LabelSurvey_det_chain: one hypothesis; eight equalities (population, its readiness, completeness, contributions, labels, '
       'transcript, reads, read bound), each from c2LabelSurvey_det',
       pch.count('Query.AgreesWith') == 1 and len(concl.split(' ∧ ')) == 8
       and all(f'(c2LabelSurvey R o\' ov\' e fuel).{f} = (c2LabelSurvey R o ov e fuel).{f}' in concl
               for f in ('population', 'population.ready', 'isComplete', 'contributions', 'labels', 'transcript', 'reads', 'readBound')))
pst = PS.get('c2Survey_stable', '')
report('c2Survey_stable: hypotheses (c2Survey R o ov fuel).ready = true and fuel ≤ fuel\' only; derived from the reviewed '
       'c2Survey_observation_stable and c2Population_stable (the candidate list is not assumed fixed)',
       pst == '∀ (R : StoredArcState) (o : { c // ¬R.Material c } → Rotor) (ov : { u // ¬R.erase.NDom u } → Bool) (fuel fuel\' : Nat), (c2Survey R o ov fuel).ready = true → fuel ≤ fuel\' → c2Survey R o ov fuel\' = c2Survey R o ov fuel'
       and all(t in cblock('c2Survey_stable') for t in ('c2Survey_observation_stable', 'c2Population_stable', 'c2Survey_ready_complete')))
report('c2LabelSurvey_stable: the readout is unchanged by larger public fuel after readiness',
       PS.get('c2LabelSurvey_stable', '').endswith('(c2Survey R o ov fuel).ready = true → fuel ≤ fuel\' → c2LabelSurvey R o ov e fuel\' = c2LabelSurvey R o ov e fuel'))
pev = PS.get('c2LabelSurvey_eventually', '')
report('c2LabelSurvey_eventually: ∃ N, ∀ (fuel : Nat), N ≤ fuel → complete ∧ constant ∧ exactly Λ, at an authentic input, through the reviewed c2Survey_eventually_ready',
       pev.endswith('∃ N, ∀ (fuel : Nat), N ≤ fuel → (c2LabelSurvey R o ov e fuel).IsComplete ∧ c2LabelSurvey R o ov e fuel = c2LabelSurvey R o ov e N ∧ ∀ (v : Parity), (c2LabelSurvey R o ov e fuel).HasLabel v ↔ blankLabelSet R o ov e v')
       and 'c2Survey_eventually_ready' in cblock('c2LabelSurvey_eventually'))
nums = sorted({x for n in operational + statement_side for x in re.findall(r'(?<![\w.₀-₉])\d+(?![\w])', cblock(n))})
report(f'no definition carries a numeral budget or max (numerals in the operational blocks: {nums}; the Fin values and the position start/increment only)',
       set(nums) <= {'0', '1'} and not any(re.search(r'\bmax\b', cblock(n)) for n in operational + statement_side))

print('== (k) the reviewed blocks, identical to the prior evidence')
reviewed = ['c2Survey', 'c2Population', 'c2Receipts', 'C2Receipt', 'C2Receipt.candidate', 'C2Receipt.outcome', 'C2Population',
            'C2Population.ready', 'C2Population.acceptedPositions', 'c2AcceptedPositions', 'c2AcceptedPositions_cons',
            'C2Population.transcript', 'C2Population.reads', 'C2Population.readBound', 'C2Outcome.isAcceptedB',
            'C2Outcome.isAcceptedB_iff', 'c2Survey_det', 'c2Survey_covers_compatible', 'c2Survey_receipt_compatibility',
            'c2Survey_position_compatibility', 'c2Population_stable', 'c2Survey_observation_stable', 'c2Survey_eventually_ready',
            'c2Population_ready_iff', 'c2Population_mem_positions', 'c2Survey_of_complete', 'c2Survey_of_pending',
            'c2Survey_transcript', 'c2Survey_outcomes_length', 'c2Survey_outcome_eq', 'mem_c2Receipts', 'c2Receipts_length',
            'c2Receipts_getElem', 'blankReplayParity', 'blankReplayParity_of_mem', 'blankReplayParity_of_cross_mem',
            'blankReplayParity_of_not_mem', 'blankReplay', 'blankReplay_candidate_sound_general', 'tableOfSnapshot',
            'observation', 'observation_of_complete', 'observation_isComplete_iff', 'observation_stable',
            'observation_positives_state', 'returnTime_inj', 'historyParity', 'blankLabelSet', 'blankLabelSet_own',
            'DeterminedByData', 'RealisesArcs', 'RotorOracleCorrect', 'VisOracleCorrect', 'c2Compare', 'c2ReadsOf',
            'tableFossilPipeline']
fields = ['C2Receipt.candidate', 'C2Receipt.outcome']  # structure fields: kernel records only, no printed signature
diff_stmt = [n for n in reviewed if n not in fields and (n not in RB or RB[n] != PB.get(n))]
diff_rec = [n for n in reviewed if KA.get(n) is None or KA.get(n) != KP.get(n)]
report(f'the {len(reviewed) - len(fields)} reviewed blocks with a printed signature used here: printed statements byte-identical to the prior evidence (differences: {diff_stmt})', not diff_stmt)
report(f'the {len(reviewed)} reviewed blocks used here: kernel-audit lines identical to the prior evidence (differences: {diff_rec})', not diff_rec)
report('every prior printed statement and every prior kernel record is present unchanged (the inclusion check proves this too)',
       all(RB.get(k) == v for k, v in PB.items()) and all(KA.get(k) == v for k, v in KP.items()))
PRIOR_SHA = {'theorem_statements.txt': 'b46b7ed08b08ba7c942671b291a6639ff3cfbbc4c11231b62760c79538d8b357',
             'kernel_axiom_audit.txt': '6ee0163dcbd4c80bf70bef55048e1c6c80d6bfb730163b6d97ab646a71581df9'}
for f, h in PRIOR_SHA.items():
    report(f'the archived prior evidence docs/m6_c2_population_evidence/{f} is byte-identical to the archive (sha256 {h[:12]}…)',
           sha((PRIOR/f).read_bytes()) == h)
BASE = {'BlankReplayState.lean': 'efb13dbedcd66d50e2b553ae477ce92e1c0f2c4e8a4115a6efff74f1efa6295d',
        'BlankReplayCorrespondence.lean': '21951fe0646d778ee7ac854336d6e71fa95db15c08f0c5e451779a9357ac4755',
        'BlankReplayCoverage.lean': '8bc998c030794cfcbfa82473d29e49149fbe56272537ae4651335dda7659ef3b',
        'BlankReplayObservation.lean': '799d262fdfcecec896dd09f8805a7cc46d8250de8188defd25db58be421c0a83',
        'BoundedReturns.lean': '71805129937cf5c5055dec6cb40cb28de8fe920acca08a6fc2ee676274ab03b1',
        'C2Compare.lean': '4fa0aba756757072f9f48f3fe874224236720369baaf47c972b9c58024d7e13a',
        'C2ReadOrder.lean': 'd4c411553979fdf53631566efbbbb3cc5e010295b3cc665f8b3545e38c184aca',
        'C2Population.lean': '34088030355fddf2b33981a87f52ef173b2e4ba35fdc51ff65bc3fff65b75fc7',
        'C2PopulationFuel.lean': 'e5562f043da426c78e67fa4cd8cde4c157b0fea52ef6cdbe4e58d77caf58c97c',
        'C2Coverage.lean': '9d58a1bc9c4dde5baaf0b847b23266d906d7539bd6e3079585ef47cd8adc5c51',
        'DecisionDomains.lean': '357da8d632e4d7749661f1743ea3569724efd8e209715846535627eec05b511a',
        'Observation.lean': '244f685e313ff61c85d61c7db214cc42e073fe50449d09f4e578644c23478c90'}
for f, h in BASE.items():
    p = root/'TurmiteLean/Parity'/f
    report(f'TurmiteLean/Parity/{f} byte-identical to the baseline b7a29a9e (sha256 {h[:12]}…)', p.exists() and sha(p.read_bytes()) == h)

print('== (l) scope sentences in the module headers and in the report')
SCOPE = ['continued within their recorded scope', 'U1 remains unresolved', 'a mathematical operational model, not a claim of executable stored-record access',
         'Everything is symbolic', 'no concrete trajectory or candidate is evaluated', 'synthetic witness, Golly run, extraction',
         'empirical validation', 'amendment of earlier commits', 'Addendum 4', 'conditional on input authenticity',
         'neither readiness nor a labelled result is an authenticity test', 'a completed-empty result is not one either',
         'not elementary execution time', 'no practical running-time bound', '`DeterminedByData` is neither proved nor refuted',
         'neither a singleton nor a two-label occurrence on R is established', 'No achievement-(c) equivalence is claimed',
         'Stop line', 'no universal determination or non-determination on R', "no elimination of the transducer's residual inputs",
         'no recovery rule integrated into M6/M7', 'no resolution of U1', 'no empirical execution']
for m in modules:
    hdr = norm(mods[m].split('-/', 1)[0])
    missing = [s for s in SCOPE if norm(s) not in hdr]
    report(f'{m}.lean: module header carries every scope sentence (missing: {missing})', not missing)
rp = root/'docs/m6_c2_labels_report.md'
if rp.exists():
    rt = norm(rp.read_text(encoding='utf-8'))
    missing = [s for s in SCOPE if norm(s) not in rt]
    report(f'docs/m6_c2_labels_report.md carries every scope sentence (missing: {missing})', not missing)
    for s in ('§0', '§A', '§B', '§C', '§D', '§E', '§F', 'Theorem F', 'kernel-checked', 'recovery-contract', 'parityOfBit',
              'c2LabelSurvey_hasLabel_iff', 'c2Candidate_label_history', 'returnTime_inj', 'public fuel'):
        report(f'docs/m6_c2_labels_report.md mentions {s!r}', s in rt)
elif dryrun:
    print('PENDING  docs/m6_c2_labels_report.md not yet written (dry run)')
else:
    report('docs/m6_c2_labels_report.md exists', False)

print('== (m) no evaluation, no placeholder, imports, declaration counts, the preserved report prefix')
report('no #eval, #reduce, #print, example, sorry, admit, axiom, native_decide, unsafe or implemented_by in the four modules',
       not re.search(r'#eval|#reduce|#print|\bexample\b|\b(sorry|admit|axiom|native_decide|unsafe|implemented_by)\b', src))
report('no `Classical.` text anywhere in the four modules', 'Classical.' not in src)
EXP_IMP = {'C2Labels': ['TurmiteLean.Parity.C2Coverage'], 'C2LabelHistory': ['TurmiteLean.Parity.C2Labels'],
           'C2LabelCorrespondence': ['TurmiteLean.Parity.C2LabelHistory'],
           'C2LabelDetermination': ['TurmiteLean.Parity.C2LabelCorrespondence', 'TurmiteLean.Parity.DeterminationEquivalence']}
for m in modules:
    imps = re.findall(r'(?m)^import (\S+)', mods[m])
    report(f'{m}.lean imports exactly {EXP_IMP[m]}', imps == EXP_IMP[m])
EXP_CNT = {'C2Labels': {'inductive': 1, 'def': 16, 'theorem': 47}, 'C2LabelHistory': {'theorem': 11},
           'C2LabelCorrespondence': {'theorem': 8}, 'C2LabelDetermination': {'theorem': 5}}
for m in modules:
    kinds = {}
    for k in re.findall(r"(?m)^(?:noncomputable )?(def|theorem|structure|inductive|abbrev|instance) ", mods[m]):
        kinds[k] = kinds.get(k, 0) + 1
    report(f'{m}.lean declaration counts {dict(sorted(kinds.items()))} (expected {dict(sorted(EXP_CNT[m].items()))})',
           kinds == EXP_CNT[m])
new_names = sorted(set(PS) - set(ps_of(PB)))
report(f'the printed statements add exactly the {sum(sum(v.values()) for v in EXP_CNT.values())} new declarations (found {len(new_names)})',
       len(new_names) == sum(sum(v.values()) for v in EXP_CNT.values()))
pr_ = (root/'docs/m6_c2_population_report.md').read_bytes()
report('docs/m6_c2_population_report.md: its first 27,131 bytes are the baseline report (sha256 bdcd7e03…), and it is longer',
       len(pr_) > 27131 and sha(pr_[:27131]) == 'bdcd7e03150c775173ebc1a76be816c47cb3e530fc0360bd015a6c2f25f7c8c2')
tail = pr_[27131:].decode('utf-8')
report('docs/m6_c2_population_report.md: the appended correction is labelled and withdraws the universal "one Bash call per '
       'message" claim, records the exceptions (two messages, three and two read-only calls) and separates the orchestrating '
       'session\'s transcript finding from the checks reproduced here',
       tail.startswith('\n## Correction (2026-11-09, appended by the m6-c2-labels milestone): the anchoring claim "one Bash call per message"\n')
       and 'withdrawn' in tail and 'three and two' in norm(tail) and 'read-only' in tail
       and 'orchestrating' in tail and 'did not and cannot reproduce' in norm(tail))
print(f'{npass} passed, {nfail} failed')
print('ALL CORRESPONDENCE CHECKS PASSED' if ok else 'SOME CORRESPONDENCE CHECK FAILED')
sys.exit(0 if ok else 1)
