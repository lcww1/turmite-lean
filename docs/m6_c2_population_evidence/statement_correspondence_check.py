"""Correspondence checks of the m6-c2-population statements (reads repository files only).

This mechanical check SUPPLEMENTS, and does not replace, the reading of the theorem statements and proofs in
docs/m6_c2_population_report.md: it confirms that the printed statements of the verifier run, the kernel dependency
audit and the sources say what the report says they say. MEMBERSHIP IS NEVER ACCEPTED AS ORDER: the read-order check
(b) requires the printed conclusion to be an EQUATION of the whole account with the two-element list literal between
two appends, and fails on a membership conclusion. It ends with sys.exit(0 if ok else 1): a failed check gives a nonzero
exit status.

All paths are relative to ONE root, the environment variable CORRESPONDENCE_ROOT (default: the repository), so the
negative controls can run this same script on scratch copies of the data. With CORRESPONDENCE_DRYRUN=1 (scratch dry
runs only) an absent new report is reported as pending instead of failing.

Data: the printed statements docs/m6_c2_population_evidence/theorem_statements.txt and the kernel dependency audit
docs/m6_c2_population_evidence/kernel_axiom_audit.txt of the verifier run; the prior evidence's
docs/m6_c2_comparison_evidence/theorem_statements.txt and kernel_axiom_audit.txt (for the reviewed blocks; their sha256
are checked against the archive); the four new modules TurmiteLean/Parity/{C2ReadOrder,C2Population,C2PopulationFuel,
C2Coverage}.lean; the reviewed TurmiteLean/Parity/{C2Reads,C2Core,C2Compare,C2Correctness}.lean (sha256 against the
baseline; C2Core.lean through its comment-free text); docs/m6_c2_comparison_report.md (its 31,851-byte prefix and the
appended correction); and docs/m6_c2_population_report.md (scope sentences).

Normalisation of printed statements (PS): whitespace runs become one space; the qualifying prefixes
"TurmiteLean.Parity." and "TurmiteLean." are dropped. The printer elides the proof argument of `returnTime`
(`blank_blockAligned.finiteRotorSupport`) as `⋯`, prints `c.1`/`c.2` as `c.fst`/`c.snd`, `l[n]'h` as `l[n]`,
`∃ c ∈ X, P` as `∃ c, c ∈ X ∧ P`, `∃ h : P, ∃ j, Q` as `∃ h j, Q`, `HEq a b` as `a ≍ b`, and
`C2Outcome.IsAccepted out` as `out.IsAccepted`. A source block is the text of a declaration from its keyword line to the
next blank line (its docstring, which precedes the keyword line, is excluded; docstrings of constructors and fields
inside the block are included); `code` is the source with every comment blanked.

The commission's audit list (item 6: "the new order theorem's actual statement, receipt indexing, exhausted-observation
gate, incomplete-versus-rejected distinction, single external transcript, summed comparison account, eventual
readiness, and both directions of compatibility and representative coverage") and the brief's §6 step 14: (a)
operational purity and the reused boundary; (b) the order theorem; (c) receipt indexing; (d) the exhausted-observation
gate; (e) incomplete versus rejected; (f) the single external transcript; (g) the summed comparison account; (h) the
determinism chain; (i) eventual readiness; (j) both directions of compatibility and representative coverage; (k) the
reviewed blocks identical to the prior evidence's; (l) scope sentences; (m) no evaluation, no placeholder, imports,
declaration counts, the comment-only C2Core.lean edit and the preserved report prefix."""
import hashlib, os, re, sys
from pathlib import Path
root = Path(os.environ.get('CORRESPONDENCE_ROOT', '/Users/liamwelsh/Claude/turmite-lean'))
dryrun = os.environ.get('CORRESPONDENCE_DRYRUN') == '1'
modules = ('C2ReadOrder', 'C2Population', 'C2PopulationFuel', 'C2Coverage')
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
def stripped(t):
    return ''.join(c for c, f in zip(t, comment_mask(t)) if not f)
code = uncomment(src)
codes = {m: uncomment(t) for m, t in mods.items()}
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
EV = root/'docs/m6_c2_population_evidence'; PRIOR = root/'docs/m6_c2_comparison_evidence'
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
def has(name, frag):
    return frag in PS.get(name, '')
FREE = 'does not depend on any axioms'; PROP = 'depends on axioms: [propext]'
CLASSICAL = 'depends on axioms: [propext, Classical.choice, Quot.sound]'
FORB = re.compile(r'returnTime|lapIter|lapSymbols|visitedIter|visitCount|OnGamma|OnCompanion|GammaCell|CompanionCell|'
                  r'AttachedAt|\bExchanged\b|CurveConnected|\bLap\b|CurvePeriod|itinerary|stageRecord|observeArcs|'
                  r'RealisesArcs|OracleCorrect|CriterionLists|blankLabelSet|historyParity|blankReplayParity|'
                  r'blankReplayVisited|rotorLookup|rotorSample|lookupTileQ|visitedLookup|exploration|Certificate|\bW\b|'
                  r'\bstep\b|\brun\b|parities|heading|budget|c2Observe|Classical|choose|choice|decide \(R\.|R\.π|PiDom|'
                  r'\bfst\b|\.1\b')
finite = ['C2Receipt', 'C2Population', 'C2Population.observation', 'C2Population.transcript', 'C2Population.outcomes',
          'C2Outcome.isDefinitive', 'C2Outcome.isAcceptedB', 'C2Outcome.isRejectedB', 'C2Outcome.isIncompleteB',
          'C2Outcome.readBound', 'C2Population.ready', 'c2AcceptedPositions', 'C2Population.acceptedPositions',
          'c2PositionsOf', 'C2Population.rejectedPositions', 'C2Population.incompletePositions', 'c2TagReads',
          'C2Population.reads', 'C2Population.readBound']
boundary = ['c2Receipts', 'c2Population', 'c2Survey']
statement_side = ['C2Population.times', 'C2Population.tables']
operational = finite + boundary

print('== (a) operational purity and the reused boundary')
report('c2ReadsOf: printed statement identical to the prior evidence (the M1 boundary reused unchanged)',
       'c2ReadsOf' in RB and RB['c2ReadsOf'] == PB.get('c2ReadsOf'))
report('c2ReadsOf: kernel-audit line identical to the prior evidence and classical (the M1 boundary)',
       KA.get('c2ReadsOf') == KP.get('c2ReadsOf') == CLASSICAL)
BASE = {'TurmiteLean/Parity/C2Reads.lean': '7d14d4cdeba2ca1f04a61459c1b7f7ab1c1655de1a6f183b0405da681a853cec',
        'TurmiteLean/Parity/C2Compare.lean': '4fa0aba756757072f9f48f3fe874224236720369baaf47c972b9c58024d7e13a',
        'TurmiteLean/Parity/C2Correctness.lean': '37b552bf061c60031546972d0a2e89d2023a7471156c224e8c8ed8ca2dbcb09e'}
for rel, h in BASE.items():
    p = root/rel
    report(f'{rel} byte-identical to the baseline 99cb97d9 (sha256 {h[:12]}…)', p.exists() and sha(p.read_bytes()) == h)
all_op = re.findall(r"(?m)^(?:noncomputable )?(?:def|structure|inductive) ([\w.']+)", src)
report(f'the def/structure/inductive declarations of the four modules are exactly the {len(operational)} operational and '
       f'{len(statement_side)} statement-side (provenance) ones', sorted(all_op) == sorted(operational + statement_side))
nc = re.findall(r"(?m)^noncomputable (?:def|structure|inductive) ([\w.']+)", src)
report(f'noncomputable exactly on the three boundary users {boundary} (found: {nc})', sorted(nc) == sorted(boundary))
for n in operational + statement_side:
    b = cblock(n)
    f = sorted(set(FORB.findall(b)))
    if n == 'C2Population.times':
        report(f'{n} (PROVENANCE projection, whitelisted for the candidate time `.1`): no other forbidden token (found: {f})',
               set(f) <= {'.1'})
    else:
        report(f'{n}: no forbidden token in its source block (found: {f or "none"})', not f)
rb = cblock('c2Receipts')
report('c2Receipts: its block calls the reviewed blankReplay, c2Compare and tableOfSnapshot, reads the candidate state c.2 '
       'only, and never the time c.1/.fst or the parity rows',
       all(t in rb for t in ('blankReplay', 'c2Compare', 'tableOfSnapshot', 'c.2')) and not re.search(r'c\.1\b|\.fst|parities', rb))
report('c2Receipts: ONE c2Compare per generated candidate, on the SAME captured obs and the same fuel (a single map)',
       norm(rb.split(':=', 1)[1]) == '(blankReplay obs.state.positives).candidates.map (fun c => ⟨c, c2Compare R obs (tableOfSnapshot c.2) fuel⟩)')
sb = cblock('c2Survey')
report('c2Survey: its body is exactly c2Population R (observation R o ov fuel) fuel (the observer invoked once, one fuel)',
       norm(sb.split(':=', 1)[1]) == 'c2Population R (observation R o ov fuel) fuel')
for n in operational + statement_side:
    b = cblock(n)
    if n != 'c2Receipts':
        report(f'{n}: does not call c2Compare or blankReplay (only c2Receipts does)', 'c2Compare' not in b and 'blankReplay' not in b)
    if n != 'c2Survey':
        report(f'{n}: does not call the observer (only c2Survey does)', not re.search(r'\bobservation R\b', b))
report('c2Observe never occurs in the code of the four new modules (docstrings of C2Coverage.lean only)',
       'c2Observe' not in code and all('c2Observe' not in mods[m] for m in modules if m != 'C2Coverage'))
report('no instance, no decide, no Decidable in the code of the four new modules (Booleans are constructor matches)',
       not re.search(r'(?m)^instance\b|\bdecide\b|\bDecidable\b', code))
EXP_SIG = {'c2Population': 'StoredArcState → Observation → Nat → C2Population',
           'c2Survey': '(R : StoredArcState) → ({ c // ¬R.Material c } → Rotor) → ({ u // ¬R.erase.NDom u } → Bool) → Nat → C2Population',
           'c2Receipts': 'StoredArcState → (obs : Observation) → Nat → List (C2Receipt obs.state.positives)'}
for n, e in EXP_SIG.items():
    report(f'printed signature of {n} is exactly: {e}', PS.get(n) == e)
for n in finite + statement_side:
    report(f'kernel-audit line of {n}: {KA.get(n)}', KA.get(n) == FREE)
for n in boundary:
    report(f'kernel-audit line of the boundary user {n}: {KA.get(n)}', KA.get(n) == CLASSICAL)

print('== (b) the order theorem (membership is not order)')
EXP_ORDER = ('∀ (I : C2Reads) (k : Nat) (L : List Cell) (n : Nat) (x : Cell) (v : Parity), C2Read.pi n x v ∈ c2ReadsPi I k L → '
             '∃ pre post, c2ReadsPi I k L = pre ++ [C2Read.piDom n x true, C2Read.pi n x v] ++ post')
ps = PS.get('c2ReadsPi_pi_adjacent', '')
concl = ps.rsplit(' → ', 1)[-1]
report('c2ReadsPi_pi_adjacent: the conclusion is an EQUATION of the whole account, '
       '`∃ pre post, c2ReadsPi I k L = pre ++ [C2Read.piDom n x true, C2Read.pi n x v] ++ post` (membership is not order)',
       concl == '∃ pre post, c2ReadsPi I k L = pre ++ [C2Read.piDom n x true, C2Read.pi n x v] ++ post' and '∈' not in concl)
report('c2ReadsPi_pi_adjacent: printed statement exactly the commission\'s shape, hypothesis C2Read.pi n x v ∈ c2ReadsPi I k L',
       ps == EXP_ORDER)
report('c2ReadsPi_pi_adjacent: no distinctness, Nodup or decidable-equality hypothesis',
       not re.search(r'Nodup|distinct|DecidableEq|Pairwise', ps))
report('c2ReadsPi_pi_adjacent: its proof does not invoke the co-membership theorem c2ReadsPi_pi_guarded',
       'c2ReadsPi_pi_guarded' not in cblock('c2ReadsPi_pi_adjacent'))
for n, acct in (('c2Core_pi_adjacent', '(c2Core I rotors F r₁ F₁ r₂ pi).reads'), ('c2Compare_pi_adjacent', '(c2Compare R obs F fuel).reads')):
    p = PS.get(n, '')
    c = p.rsplit(' → ', 1)[-1]
    report(f'{n}: hypothesis C2Read.pi n x v ∈ {acct} and conclusion ∃ pre post, {acct} = pre ++ [C2Read.piDom n x true, '
           f'C2Read.pi n x v] ++ post (an equation, not a membership)',
           f'C2Read.pi n x v ∈ {acct} →' in p and c == f'∃ pre post, {acct} = pre ++ [C2Read.piDom n x true, C2Read.pi n x v] ++ post'
           and not re.search(r'Nodup|distinct|DecidableEq', p))
report('c2ReadsPi_pi_guarded: present with its OLD printed statement, identical to the prior evidence (kept unchanged)',
       'c2ReadsPi_pi_guarded' in RB and RB['c2ReadsPi_pi_guarded'] == PB.get('c2ReadsPi_pi_guarded'))
report('c2ReadsPi_pi_guarded: kernel record identical to the prior evidence',
       KA.get('c2ReadsPi_pi_guarded') == KP.get('c2ReadsPi_pi_guarded'))
report('c2Compare_pi_in_dom and c2Core_pi_in_dom conclude R.erase.PiDom x ∧ ∃ hx, R.π ⟨x, hx⟩ = v',
       all(PS.get(n, '').endswith('→ R.erase.PiDom x ∧ ∃ hx, R.π ⟨x, hx⟩ = v') for n in ('c2Compare_pi_in_dom', 'c2Core_pi_in_dom')))

print('== (c) receipt indexing')
rcpt = block('C2Receipt')
fields = re.findall(r'(?m)^  (\w+) :', rcpt)
report(f'C2Receipt has exactly the fields candidate and outcome (found {fields})', fields == ['candidate', 'outcome'])
report('C2Receipt.candidate is the ORIGINAL candidate type Nat × BlankReplayState (dedupCells D)',
       '  candidate : Nat × BlankReplayState (dedupCells D)' in rcpt)
report('c2Receipts_getElem: indexed with [n] on both sides, the n-th receipt is the n-th candidate with its own comparison',
       PS.get('c2Receipts_getElem', '').endswith('(c2Receipts R obs fuel)[n] = { candidate := (blankReplay obs.state.positives).candidates[n], '
       'outcome := c2Compare R obs (tableOfSnapshot (blankReplay obs.state.positives).candidates[n].snd) fuel }'))
report('c2Population_outcomes_getElem: the n-th outcome is the comparison of the n-th candidate ([n] on both sides)',
       PS.get('c2Population_outcomes_getElem', '').endswith('(c2Population R obs fuel).outcomes[n] = c2Compare R obs '
       '(tableOfSnapshot (blankReplay obs.state.positives).candidates[n].snd) fuel'))
report('c2Population_times_getElem: the n-th captured time is the n-th candidate\'s own time ([n] on both sides)',
       PS.get('c2Population_times_getElem', '').endswith('(c2Population R obs fuel).times[n] = (blankReplay obs.state.positives).candidates[n].fst'))
report('c2Receipts_candidates: List.map C2Receipt.candidate (c2Receipts R obs fuel) = (blankReplay obs.state.positives).candidates '
       '(the RAW candidate list: no deduplication)',
       PS.get('c2Receipts_candidates', '').endswith('List.map C2Receipt.candidate (c2Receipts R obs fuel) = (blankReplay obs.state.positives).candidates'))
report('c2Receipts_length: one receipt per generated candidate',
       PS.get('c2Receipts_length', '').endswith('(c2Receipts R obs fuel).length = (blankReplay obs.state.positives).candidates.length'))
report('c2Receipts: no deduplication, filtering, sorting or reordering in its block',
       not re.search(r'dedup|filter|eraseDups|sort|reverse|Nodup', rb))

print('== (d) the exhausted-observation gate')
pb = cblock('c2Population')
arms = re.split(r'\n  \| ', pb)
report('c2Population matches the observation FIRST', 'match obs with' in pb and pb.index('match obs with') < pb.index('| .exhausted'))
report('c2Population: the exhausted arm is exactly `| .exhausted s => .observationIncomplete s`',
       len(arms) == 3 and arms[1].strip() == '.exhausted s => .observationIncomplete s')
report('c2Population: c2Receipts, blankReplay and c2Compare occur only in the .completed arm',
       len(arms) == 3 and arms[2].startswith('.completed') and 'c2Receipts' in arms[2]
       and not re.search(r'c2Receipts|blankReplay|c2Compare', arms[0] + arms[1]))
ind = block('C2Population')
report('C2Population.observationIncomplete carries (s : ExploreState) and nothing else',
       re.search(r'(?m)^  \| observationIncomplete \(s : ExploreState\)\s*$', ind) is not None)
report('C2Population.assembled carries the observation and the receipts of its own positive list',
       re.search(r'(?m)^  \| assembled \(obs : Observation\) \(receipts : List \(C2Receipt obs\.state\.positives\)\)\s*$', ind) is not None)
report('c2Population_of_exhausted: c2Population R (Observation.exhausted s) fuel = C2Population.observationIncomplete s',
       PS.get('c2Population_of_exhausted', '').endswith('c2Population R (Observation.exhausted s) fuel = C2Population.observationIncomplete s'))
report('c2Population_reads_of_exhausted: (c2Population R (Observation.exhausted s) fuel).reads = []',
       PS.get('c2Population_reads_of_exhausted', '').endswith('(c2Population R (Observation.exhausted s) fuel).reads = []'))
report('c2Population_ready_of_exhausted: (c2Population R (Observation.exhausted s) fuel).ready = false',
       PS.get('c2Population_ready_of_exhausted', '').endswith('(c2Population R (Observation.exhausted s) fuel).ready = false'))
report('c2Survey_of_pending: a pending exploration gives C2Population.observationIncomplete (exploration R ov fuel)',
       PS.get('c2Survey_of_pending', '').endswith('(exploration R ov fuel).queue ≠ [] → c2Survey R o ov fuel = C2Population.observationIncomplete (exploration R ov fuel)'))

print('== (e) incomplete versus rejected')
db = cblock('C2Outcome.isDefinitive')
report('C2Outcome.isDefinitive: accepted and rejected map to true, the four incomplete constructors to false',
       re.search(r'\| \.accepted _ _ _ _ _ _ _ _ _ => true', db) and re.search(r'\| \.rejected _ _ _ _ _ _ _ _ _ => true', db)
       and all(re.search(r'\| \.' + c + r'[ _]* => false', db) for c in ('observationIncomplete', 'firstIncomplete', 'secondIncomplete', 'fossilsIncomplete'))
       and db.count('=> true') == 2 and db.count('=> false') == 4)
ib = cblock('C2Outcome.isIncompleteB'); jb = cblock('C2Outcome.isRejectedB')
report('C2Outcome.isIncompleteB is true exactly on the four incomplete constructors; C2Outcome.isRejectedB exactly on rejected',
       ib.count('=> true') == 4 and '| .accepted _ _ _ _ _ _ _ _ _ => false' in ib and '| .rejected _ _ _ _ _ _ _ _ _ => false' in ib
       and jb.count('=> true') == 1 and '| .rejected _ _ _ _ _ _ _ _ _ => true' in jb)
rdb = cblock('C2Population.ready')
report('C2Population.ready: false on observationIncomplete; rs.all (fun r => r.outcome.isDefinitive) on assembled',
       '| .observationIncomplete _ => false' in rdb and '| .assembled _ rs => rs.all (fun r => r.outcome.isDefinitive)' in rdb
       and rdb.count('=>') == 3)
report('c2Population_ready_iff: ready ↔ obs.IsComplete ∧ every outcome IsAccepted ∨ IsRejected',
       PS.get('c2Population_ready_iff', '').endswith('(c2Population R obs fuel).ready = true ↔ obs.IsComplete ∧ ∀ (out : C2Outcome), '
       'out ∈ (c2Population R obs fuel).outcomes → out.IsAccepted ∨ out.IsRejected'))
report('C2Outcome.isDefinitive_eq_false_iff: out.isDefinitive = false ↔ out.IsIncomplete',
       PS.get('C2Outcome.isDefinitive_eq_false_iff', '').endswith('out.isDefinitive = false ↔ out.IsIncomplete'))
report('c2Population_not_ready_of_incomplete: an incomplete outcome makes the population not ready',
       PS.get('c2Population_not_ready_of_incomplete', '').endswith('(∃ out, out ∈ (c2Population R obs fuel).outcomes ∧ out.IsIncomplete) → (c2Population R obs fuel).ready = false'))
report('c2Population_mem_positions: accepted, rejected and incomplete position lists are each exactly their own outcomes',
       all(f in PS.get('c2Population_mem_positions', '') for f in (
           '(n ∈ (c2Population R obs fuel).acceptedPositions ↔ (c2Population R obs fuel).outcomes[n].IsAccepted)',
           '(n ∈ (c2Population R obs fuel).rejectedPositions ↔ (c2Population R obs fuel).outcomes[n].IsRejected)',
           '(n ∈ (c2Population R obs fuel).incompletePositions ↔ (c2Population R obs fuel).outcomes[n].IsIncomplete)')))
report('c2Population_ready_iff_incomplete_nil: ready ↔ obs.IsComplete ∧ no incomplete position',
       PS.get('c2Population_ready_iff_incomplete_nil', '').endswith('(c2Population R obs fuel).ready = true ↔ obs.IsComplete ∧ (c2Population R obs fuel).incompletePositions = []'))
report('c2Population_ready_of_nil: a COMPLETED observation with no candidate is ready (hypothesis obs.IsComplete explicit)',
       PS.get('c2Population_ready_of_nil', '').startswith('∀ (R : StoredArcState) (obs : Observation) (fuel : Nat), obs.IsComplete → (blankReplay obs.state.positives).candidates = [] → (c2Population R obs fuel).ready = true ∧'))

print('== (f) the single external transcript')
tb = cblock('C2Population.transcript')
report('C2Population.transcript: exactly the projection p.observation.transcript (no ++, flatMap, foldr, map or C2Outcome.transcript)',
       norm(tb) == 'def C2Population.transcript (p : C2Population) : List Query := p.observation.transcript'
       and not re.search(r'\+\+|flatMap|foldr|\.map|C2Outcome\.transcript|outcomes', tb))
report('c2Survey_transcript: (c2Survey R o ov fuel).transcript = (observation R o ov fuel).transcript',
       PS.get('c2Survey_transcript', '').endswith('(c2Survey R o ov fuel).transcript = (observation R o ov fuel).transcript'))
report('c2Population_transcript: (c2Population R obs fuel).transcript = obs.transcript',
       PS.get('c2Population_transcript', '').endswith('(c2Population R obs fuel).transcript = obs.transcript'))
report('c2Survey: the observer `observation` is invoked exactly once and c2Observe never',
       len(re.findall(r'\bobservation R o ov fuel\b', sb)) == 1 and 'c2Observe' not in sb)

print('== (g) the summed comparison account')
report('C2Population.reads: exactly c2TagReads 0 p.outcomes',
       norm(cblock('C2Population.reads')) == 'def C2Population.reads (p : C2Population) : List (Nat × C2Read) := c2TagReads 0 p.outcomes')
trb = cblock('c2TagReads')
report('c2TagReads: tags each read with the candidate position and keeps the C2Read event (and its local position) unchanged',
       '| _, [] => []' in trb and '| i, out :: rest => out.reads.map (fun e => (i, e)) ++ c2TagReads (i + 1) rest' in trb)
report('C2Population.readBound: the sum of the per-candidate bounds',
       norm(cblock('C2Population.readBound')) == 'def C2Population.readBound (p : C2Population) : Nat := (p.outcomes.map C2Outcome.readBound).sum')
rbd = cblock('C2Outcome.readBound')
core_bound = PS.get('c2Core_reads_length_le', '')
report('C2Outcome.readBound: its definitive arms are the reviewed bound of c2Core_reads_length_le (|L1| + |L2| + 2·|Π|), 0 otherwise',
       rbd.count('=> (traceCountOne r₁).length + (traceCountOne r₂).length + 2 * pi.length') == 2 and rbd.count('=> 0') == 4
       and core_bound.endswith('≤ (traceCountOne r₁).length + (traceCountOne r₂).length + 2 * pi.length'))
report('mem_c2TagReads: (n, e) ∈ c2TagReads i outs ↔ ∃ m h, n = i + m ∧ e ∈ outs[m].reads',
       PS.get('mem_c2TagReads', '').endswith('(n, e) ∈ c2TagReads i outs ↔ ∃ m h, n = i + m ∧ e ∈ outs[m].reads'))
report('c2TagReads_cons_incomplete: an incomplete outcome contributes the empty account, its position consumed',
       PS.get('c2TagReads_cons_incomplete', '').endswith('out.IsIncomplete → c2TagReads i (out :: rest) = c2TagReads (i + 1) rest'))
report('c2TagReads_length: the account length is the List.sum of the per-candidate account lengths',
       PS.get('c2TagReads_length', '').endswith('(c2TagReads i outs).length = (List.map (fun out => out.reads.length) outs).sum'))
report('c2TagReads_map_snd: the untagged account is the ordered concatenation (flatMap) of the per-candidate accounts',
       PS.get('c2TagReads_map_snd', '').endswith('List.map Prod.snd (c2TagReads i outs) = List.flatMap C2Outcome.reads outs'))
report('c2Population_reads_concat: the account is c2TagReads 0 of the comparisons of the generated candidates, in order',
       '(c2Population R obs fuel).reads = c2TagReads 0 (List.map (fun c => c2Compare R obs (tableOfSnapshot c.snd) fuel) (blankReplay obs.state.positives).candidates)'
       in PS.get('c2Population_reads_concat', ''))
report('c2Population_reads_length_le: the account is bounded by C2Population.readBound',
       PS.get('c2Population_reads_length_le', '').endswith('(c2Population R obs fuel).reads.length ≤ (c2Population R obs fuel).readBound'))
report('c2Population_reads_pi_in_dom: a tagged guarded value read is inside R.erase.PiDom x with the stored value',
       PS.get('c2Population_reads_pi_in_dom', '').endswith('(n, C2Read.pi m x v) ∈ (c2Population R obs fuel).reads → R.erase.PiDom x ∧ ∃ hx, R.π ⟨x, hx⟩ = v'))
report("c2Population_reads_pi_adjacent_tagged: ∃ pre' post', reads = pre' ++ [(n, C2Read.piDom m x true), (n, C2Read.pi m x v)] ++ post'",
       PS.get('c2Population_reads_pi_adjacent_tagged', '').endswith("∃ pre' post', (c2Population R obs fuel).reads = pre' ++ [(n, C2Read.piDom m x true), (n, C2Read.pi m x v)] ++ post'"))
report('c2Population_reads_agrees: every recorded answer of the account agrees with c2ReadsOf R (the reused boundary)',
       PS.get('c2Population_reads_agrees', '').endswith('(n, e) ∈ (c2Population R obs fuel).reads → C2Read.AgreesWith (c2ReadsOf R) e'))
report('the observer accounting and the read account are kept apart (no definition mixes Query and C2Read)',
       'C2Read' not in tb and 'Query' not in cblock('C2Population.reads') and 'Query' not in trb)

print('== (h) the determinism chain')
dc = PS.get('c2Survey_det_chain', '')
H = "(∀ (q : Query), q ∈ (observation R o ov fuel).transcript → Query.AgreesWith R o' ov' q) → "
report('c2Survey_det_chain: the single hypothesis is agreement on the first execution\'s external transcript',
       H in dc and ' → ' not in dc.split(H, 1)[1]
       and dc.split(H, 1)[0] == "∀ (R : StoredArcState) (o o' : { c // ¬R.Material c } → Rotor) (ov ov' : { u // ¬R.erase.NDom u } → Bool) (fuel : Nat), ")
parts = ['observation R o\' ov\' fuel = observation R o ov fuel',
         "(exploration R ov' fuel).positives = (exploration R ov fuel).positives",
         "(blankReplay (exploration R ov' fuel).positives).candidates ≍ (blankReplay (exploration R ov fuel).positives).candidates",
         "List.map (fun c => (c.fst, tableOfSnapshot c.snd)) (blankReplay (exploration R ov' fuel).positives).candidates = List.map (fun c => (c.fst, tableOfSnapshot c.snd)) (blankReplay (exploration R ov fuel).positives).candidates",
         "(c2Survey R o' ov' fuel).outcomes = (c2Survey R o ov fuel).outcomes",
         "(c2Survey R o' ov' fuel).ready = (c2Survey R o ov fuel).ready",
         "(c2Survey R o' ov' fuel).acceptedPositions = (c2Survey R o ov fuel).acceptedPositions",
         "(c2Survey R o' ov' fuel).reads = (c2Survey R o ov fuel).reads"]
idx = [dc.find(p) for p in parts]
report('c2Survey_det_chain: the conjuncts in the commission\'s order: observations, positive lists, replay candidates (HEq and '
       'data), comparison outcomes, readiness, accepted positions, stored-read accounts', all(i >= 0 for i in idx) and idx == sorted(idx))
report('c2Survey_det_chain: the dependent transport is explicit: HEq (printed `≍`) in the candidates conjunct, `HEq` in the source',
       '≍' in dc and 'HEq (blankReplay' in block('c2Survey_det_chain'))
cdc = cblock('c2Survey_det_chain')
report('c2Survey_det_chain: the source has ONE hypothesis binder (h) and derives every conjunct by have-steps (no assumed equality)',
       len(re.findall(r'\((h\w*) :', cdc.split(':= by', 1)[0])) == 1 and cdc.count('have h₁') == 1 and 'observation_det' in cdc)

print('== (i) eventual readiness')
report('c2Population_exists_fuel: obs.IsComplete → ∃ N, ∀ (fuel : Nat), N ≤ fuel → (c2Population R obs fuel).ready = true',
       PS.get('c2Population_exists_fuel', '').endswith('obs.IsComplete → ∃ N, ∀ (fuel : Nat), N ≤ fuel → (c2Population R obs fuel).ready = true'))
report('c2Population_stable: a ready population is unchanged by larger geometry fuel',
       PS.get('c2Population_stable', '').endswith('(c2Population R obs fuel).ready = true → fuel ≤ fuel\' → c2Population R obs fuel\' = c2Population R obs fuel'))
er = PS.get('c2Survey_eventually_ready', '')
report('c2Survey_eventually_ready: hypotheses exactly RealisesArcs R blank i and VisOracleCorrect blank blank_blockAligned i R.erase ov',
       er == ('∀ (i : Nat) (R : StoredArcState) (o : { c // ¬R.Material c } → Rotor) (ov : { u // ¬R.erase.NDom u } → Bool), '
              'RealisesArcs R blank i → VisOracleCorrect blank blank_blockAligned i R.erase ov → ∃ N, ∀ (fuel : Nat), N ≤ fuel → '
              '(c2Survey R o ov fuel).ready = true ∧ c2Survey R o ov fuel = c2Survey R o ov N'))
report('c2Survey_observation_stable: the observation is stabilised first (the geometry fuel still varies)',
       PS.get('c2Survey_observation_stable', '').endswith('(exploration R ov n).queue = [] → ∀ (m : Nat), n ≤ m → c2Survey R o ov m = c2Population R (observation R o ov n) m'))
for n in boundary:
    b = cblock(n)
    report(f'{n}: no numeral budget and no max in its block; the fuel is passed unchanged',
           not re.search(r'(?<![.\w])\d+\b|\bmax\b', b) and 'fuel' in b)
report('no definition of the four modules contains max; numerals only as positions (0, i + 1) and the reviewed 2 · |Π| coefficient',
       not any(re.search(r'\bmax\b', cblock(n)) for n in operational + statement_side)
       and all(set(re.findall(r'(?<![.\w])\d+\b', cblock(n))) <= {'0', '1', '2'} for n in operational + statement_side)
       and all('2' not in re.findall(r'(?<![.\w])\d+\b', cblock(n)) for n in operational + statement_side if n != 'C2Outcome.readBound'))

print('== (j) both directions of compatibility and representative coverage')
PKG = 'RealisesArcs R blank j ∧ RotorOracleCorrect blank blank_blockAligned j R o ∧ VisOracleCorrect blank blank_blockAligned j R.erase ov'
AUTH = ('RealisesArcs R blank i → RotorOracleCorrect blank blank_blockAligned i R o → VisOracleCorrect blank blank_blockAligned '
        'i R.erase ov → (exploration R ov fuel).queue = [] →')
pc = PS.get('c2Survey_position_compatibility', '')
report('c2Survey_position_compatibility: ∃ h j, j odd ∧ the n-th candidate\'s captured time = returnTime blank ⋯ j, with '
       'IsAccepted ↔ package j AND IsRejected ↔ ¬package j',
       '∃ h j, j % 2 = 1 ∧ (blankReplay (exploration R ov fuel).positives).candidates[n].fst = returnTime blank ⋯ j ∧' in pc
       and f'((c2Survey R o ov fuel).outcomes[n].IsAccepted ↔ {PKG})' in pc and f'((c2Survey R o ov fuel).outcomes[n].IsRejected ↔ ¬({PKG}))' in pc)
rc = PS.get('c2Survey_receipt_compatibility', '')
report('c2Survey_receipt_compatibility: every definitive receipt: ∃ j, j odd ∧ r.candidate.fst = returnTime blank ⋯ j, both directions',
       '∃ j, j % 2 = 1 ∧ r.candidate.fst = returnTime blank ⋯ j ∧' in rc and f'(r.outcome.IsAccepted ↔ {PKG})' in rc
       and f'(r.outcome.IsRejected ↔ ¬({PKG}))' in rc and 'r ∈ c2Receipts R (observation R o ov fuel) fuel →' in rc)
cc = PS.get('c2Survey_candidate_compatibility', '')
report('c2Survey_candidate_compatibility: the same two directions for every definitive generated candidate',
       '∃ j, j % 2 = 1 ∧ c.fst = returnTime blank ⋯ j ∧' in cc and f'IsAccepted ↔ {PKG})' in cc and f'IsRejected ↔ ¬({PKG}))' in cc)
ap = PS.get('c2Survey_acceptedPositions_iff', '')
report('c2Survey_acceptedPositions_iff: under readiness, n ∈ acceptedPositions ↔ ∃ h j, j odd ∧ time = returnTime blank ⋯ j ∧ package j',
       ('(c2Survey R o ov fuel).ready = true → ∀ (n : Nat), n ∈ (c2Survey R o ov fuel).acceptedPositions ↔ ∃ h j, j % 2 = 1 ∧ '
        '(blankReplay (exploration R ov fuel).positives).candidates[n].fst = returnTime blank ⋯ j ∧ ' + PKG) in ap)
cv = PS.get('c2Survey_covers_compatible', '')
PKG2 = "RealisesArcs R blank j' ∧ RotorOracleCorrect blank blank_blockAligned j' R o ∧ VisOracleCorrect blank blank_blockAligned j' R.erase ov"
report('c2Survey_covers_compatible: hypotheses j odd and the package at j, readiness; conclusion an ACCEPTED representative '
       'n whose captured time identifies j\' (odd, package at j\'), with j\'s labels, symbols and visited set',
       ('(c2Survey R o ov fuel).ready = true → ∀ (j : Nat), j % 2 = 1 → RealisesArcs R blank j → RotorOracleCorrect blank '
        'blank_blockAligned j R o → VisOracleCorrect blank blank_blockAligned j R.erase ov → ∃ n h, n ∈ (c2Survey R o ov fuel).acceptedPositions ∧ '
        "∃ j', j' % 2 = 1 ∧ (blankReplay (exploration R ov fuel).positives).candidates[n].fst = returnTime blank ⋯ j' ∧ " + PKG2) in cv
       and "historyParity blank blank_blockAligned j' p = historyParity blank blank_blockAligned j p" in cv
       and 'blankReplaySymbols (blankReplay (exploration R ov fuel).positives).candidates[n].snd = (W blank (returnTime blank ⋯ j)).symbols' in cv
       and 'blankReplayVisited (blankReplay (exploration R ov fuel).positives).candidates[n].snd = (W blank (returnTime blank ⋯ j)).visited' in cv)
ne = PS.get('c2Survey_accepted_nonempty', '')
report('c2Survey_accepted_nonempty: the oddness premise i % 2 = 1 explicit; conclusion acceptedPositions ≠ []',
       ('(fuel : Nat), i % 2 = 1 → ' + AUTH + ' (c2Survey R o ov fuel).ready = true → (c2Survey R o ov fuel).acceptedPositions ≠ []') in ne)
item5 = ['c2Survey_candidate_compatibility', 'c2Survey_receipt_compatibility', 'c2Survey_position_compatibility',
         'c2Survey_acceptedPositions_iff', 'c2Survey_covers_compatible', 'c2Survey_accepted_nonempty']
report('the authenticity hypotheses RealisesArcs R blank i, RotorOracleCorrect … i R o, VisOracleCorrect … i R.erase ov and '
       '(exploration R ov fuel).queue = [] are present in every item-5 theorem', all(AUTH in PS.get(n, '') for n in item5))
def binders(name):
    """The explicit binders `(x : T)` of a theorem's source signature, up to the top-level `:` before its type."""
    head = cblock(name).split(':=', 1)[0]
    sig = head.split(name, 1)[1]
    out = []; depth = 0; cur = ''
    for ch in sig:
        if depth == 0 and ch == ':':
            break
        if ch == '(' and depth == 0:
            cur = ''; depth = 1; continue
        if ch in '({[':
            depth += 1
        elif ch in ')}]':
            depth -= 1
            if depth == 0:
                out.append(cur); continue
        if depth > 0: cur += ch
    return [norm(b) for b in out]
allowed = re.compile(r'^(i|j|n|fuel) : Nat$|^R : StoredArcState$|^o : \{c : Cell // ¬ R\.Material c\} → Rotor$|'
                     r'^ov : \{u : Cell // ¬ R\.erase\.NDom u\} → Bool$|^hR : RealisesArcs R blank i$|'
                     r'^ho : RotorOracleCorrect blank blank_blockAligned i R o$|'
                     r'^hov : VisOracleCorrect blank blank_blockAligned i R\.erase ov$|^hc : \(exploration R ov fuel\)\.queue = \[\]$|'
                     r'^hi : i % 2 = 1$|^hj : j % 2 = 1$|^hready : \(c2Survey R o ov fuel\)\.ready = true$|'
                     r'^hRj : RealisesArcs R blank j$|^hoj : RotorOracleCorrect blank blank_blockAligned j R o$|'
                     r'^hovj : VisOracleCorrect blank blank_blockAligned j R\.erase ov$|'
                     r'^c : Nat × BlankReplayState \(dedupCells \(exploration R ov fuel\)\.positives\)$|'
                     r'^hcm : c ∈ \(blankReplay \(exploration R ov fuel\)\.positives\)\.candidates$|'
                     r'^r : C2Receipt \(observation R o ov fuel\)\.state\.positives$|'
                     r'^hr : r ∈ c2Receipts R \(observation R o ov fuel\) fuel$|'
                     r'^hn : n < \(c2Survey R o ov fuel\)\.outcomes\.length$|'
                     r'^hdef : .*\.IsAccepted ∨ .*\.IsRejected$')
for n in item5:
    bs = binders(n)
    bad = [b for b in bs if not allowed.match(b)]
    report(f'{n}: every hypothesis binder is data, authenticity at i, completion, membership, definiteness, readiness or (for '
           f'the coverage theorem) the compatible j itself; nothing about candidate realisation, Π-domain or compatibility '
           f'(unexpected: {bad})', not bad and not any(re.search(r'observeArcs|PiDom|CriterionLists|tableFossilPipeline|'
                                                                r'DescribesOrigin|lapIter|stageRecord|candidates\[', b) for b in bs))
def docstring_of(name):
    i = src.index('\ntheorem ' + name + ' ')
    return src[:i].rsplit('/--', 1)[-1]
report('the coverage docstring says REPRESENTATIVE coverage, NOT an enumeration of compatible return indices',
       'NOT an enumeration of compatible return indices' in norm(docstring_of('c2Survey_covers_compatible')))
report('the nonemptiness docstring keeps the oddness premise explicit and claims nothing for even inputs or arbitrary records',
       'ODD input' in docstring_of('c2Survey_accepted_nonempty') and 'nothing is claimed for an even' in norm(docstring_of('c2Survey_accepted_nonempty')))

print('== (k) the reviewed blocks, identical to the prior evidence')
reviewed = ['c2ReadsOf', 'C2Read', 'c2PiReadsAt', 'c2ReadsPi', 'mem_c2ReadsPi', 'c2ReadsPi_pi_some', 'c2ReadsPi_pi_in_dom',
            'c2ReadsPi_pi_guarded', 'c2ReadsPi_piDom_decision', 'c2Core', 'c2Core_reads', 'c2Core_reads_mem', 'c2Core_reads_length_le',
            'c2Core_reads_agrees', 'C2Outcome', 'C2Outcome.reads', 'C2Outcome.transcript', 'C2Outcome.IsIncomplete',
            'C2Outcome.IsAccepted', 'C2Outcome.IsRejected', 'C2Outcome.reads_of_isIncomplete', 'C2Outcome.isIncomplete_iff',
            'C2Outcome.not_accepted_and_rejected', 'c2Compare', 'c2Compare_of_exhausted', 'c2Compare_transcript',
            'c2Compare_reads_of_incomplete', 'c2Compare_definitive_iff', 'c2Compare_accepted_spec', 'c2Compare_rejected_spec',
            'c2Compare_exists_fuel', 'c2Compare_stable', 'c2Observe', 'c2Observe_det_chain', 'c2_compatibility', 'c2_accepted_iff',
            'c2_rejected_iff', 'Observation', 'Observation.state', 'Observation.transcript', 'Observation.IsComplete', 'observation',
            'observation_of_complete', 'observation_of_pending', 'observation_state', 'observation_positives_state',
            'observation_isComplete_iff', 'observation_stable', 'observation_det', 'exploration', 'exploration_terminates',
            'exploration_stable', 'ExploreState.positives', 'blankReplay', 'blankReplay_candidate_sound_general',
            'blankReplay_covers_compatible', 'blankReplay_covers_input', 'tableOfSnapshot', 'returnTime_inj', 'W_returnTime_symbols',
            'historyParity', 'RealisesArcs', 'RotorOracleCorrect', 'VisOracleCorrect', 'StoredArcState', 'ObservableState.PiDom']
diff_stmt = [n for n in reviewed if n not in RB or RB[n] != PB.get(n)]
diff_rec = [n for n in reviewed if KA.get(n) is None or KA.get(n) != KP.get(n)]
report(f'the {len(reviewed)} reviewed blocks used here: printed statements byte-identical to the prior evidence (differences: {diff_stmt})', not diff_stmt)
report(f'the {len(reviewed)} reviewed blocks used here: kernel-audit lines identical to the prior evidence (differences: {diff_rec})', not diff_rec)
report('every prior printed statement and every prior kernel record is present unchanged (the inclusion check proves this too)',
       all(RB.get(k) == v for k, v in PB.items()) and all(KA.get(k) == v for k, v in KP.items()))
PRIOR_SHA = {'theorem_statements.txt': 'e673531eb01ac20c8dbc4de469efd138ab187911ce01d68adc1fba9a40de2a93',
             'kernel_axiom_audit.txt': 'edfb9de6305a9285c4c8c4206dc9f892a3dcdae2a8f571d9f34469bd86f1e054'}
for f, h in PRIOR_SHA.items():
    report(f'the archived prior evidence docs/m6_c2_comparison_evidence/{f} is byte-identical to the archive (sha256 {h[:12]}…)',
           sha((PRIOR/f).read_bytes()) == h)

print('== (l) scope sentences in the module headers and in the report')
SCOPE = ['continued within their recorded scope', 'U1 remains', 'unresolved: this is a mathematical operational model, not a claim of executable stored-record access',
         'Everything is', 'symbolic: no concrete trajectory or candidate is evaluated', 'synthetic witness, Golly run, extraction',
         'empirical validation', 'Addendum 4', 'conditional on input authenticity: neither readiness nor acceptance is an authenticity test',
         'representative coverage, not an enumeration of every compatible return index', 'nonemptiness is claimed only for',
         'an authentic ODD input', 'no candidate labels, no Λ, no procedure P, no achievement (c)',
         'determination or non-determination assertion on R', 'no parity recovery, no residual elimination', 'no empirical',
         'execution']
for m in modules:
    hdr = norm(mods[m].split('-/', 1)[0])
    missing = [s for s in SCOPE if norm(s) not in hdr]
    report(f'{m}.lean: module header carries every scope sentence (missing: {missing})', not missing)
rp = root/'docs/m6_c2_population_report.md'
if rp.exists():
    rt = norm(rp.read_text(encoding='utf-8'))
    missing = [s for s in SCOPE if norm(s) not in rt]
    report(f'docs/m6_c2_population_report.md carries every scope sentence (missing: {missing})', not missing)
    for s in ('c2ReadsPi_pi_adjacent', 'membership', 'representative coverage', 'not an enumeration'):
        report(f'docs/m6_c2_population_report.md mentions {s!r}', s in rt)
elif dryrun:
    print('PENDING  docs/m6_c2_population_report.md not yet written (dry run)')
else:
    report('docs/m6_c2_population_report.md exists', False)

print('== (m) no evaluation, no placeholder, imports, declaration counts, the comment-only edit, the preserved prefix')
report('no #eval, #reduce, #print, example, sorry, admit, axiom, native_decide, unsafe or implemented_by in the four modules',
       not re.search(r'#eval|#reduce|#print|\bexample\b|\b(sorry|admit|axiom|native_decide|unsafe|implemented_by)\b', src))
EXP_IMP = {'C2ReadOrder': ['TurmiteLean.Parity.C2Compare'], 'C2Population': ['TurmiteLean.Parity.C2ReadOrder'],
           'C2PopulationFuel': ['TurmiteLean.Parity.C2Population'],
           'C2Coverage': ['TurmiteLean.Parity.C2PopulationFuel', 'TurmiteLean.Parity.C2Correctness']}
for m in modules:
    imps = re.findall(r'(?m)^import (\S+)', mods[m])
    report(f'{m}.lean imports exactly {EXP_IMP[m]}', imps == EXP_IMP[m])
EXP_CNT = {'C2ReadOrder': {'theorem': 9}, 'C2Population': {'structure': 1, 'inductive': 1, 'def': 22, 'theorem': 73},
           'C2PopulationFuel': {'theorem': 11}, 'C2Coverage': {'theorem': 11}}
for m in modules:
    kinds = {}
    for k in re.findall(r"(?m)^(?:noncomputable )?(def|theorem|structure|inductive|abbrev|instance) ", mods[m]):
        kinds[k] = kinds.get(k, 0) + 1
    report(f'{m}.lean declaration counts {dict(sorted(kinds.items()))} (expected {dict(sorted(EXP_CNT[m].items()))})',
           kinds == EXP_CNT[m])
new_names = sorted(set(PS) - set(ps_of(PB)))
report(f'the printed statements add exactly the {sum(sum(v.values()) for v in EXP_CNT.values())} new declarations (found {len(new_names)})',
       len(new_names) == sum(sum(v.values()) for v in EXP_CNT.values()))
core = (root/'TurmiteLean/Parity/C2Core.lean').read_text(encoding='utf-8')
report('C2Core.lean: the text outside comments is byte-identical to the baseline (comment-free sha256 8c73b045…)',
       sha(stripped(core).encode('utf-8')) == '8c73b04529e8f45236a8a1798cdce504522445d1596ca2da3d25082f823f8099')
report('C2Core.lean: no fewer lines than the baseline (675 newlines) and edited (sha256 differs from the baseline a5dfa6e2…)',
       core.count('\n') >= 675 and sha(core.encode('utf-8')) != 'a5dfa6e20e25b6855cd4c0cf3f02413dda21be1c71889ea85aceca11dd9920b4')
report('C2Core.lean: the misleading sentences are gone and the corrected docstring names c2ReadsPi_pi_adjacent',
       'The guard precedes the value' not in core and 'π value preceded at its position' not in core
       and '**The guard accompanies the value** (co-membership, NOT order)' in core and core.count('c2ReadsPi_pi_adjacent') == 2)
cr = (root/'docs/m6_c2_comparison_report.md').read_bytes()
report('docs/m6_c2_comparison_report.md: its first 31,851 bytes are the baseline report (sha256 5106f452…)',
       len(cr) > 31851 and sha(cr[:31851]) == '5106f45254056aff2310c52f07969175b1000ebdae5c03ac59b0e38bb9a8dcaa')
tail = cr[31851:].decode('utf-8')
report('docs/m6_c2_comparison_report.md: the appended correction is labelled and names the old theorem and the new order theorem',
       tail.startswith('\n## Correction (2026-11-08, appended by the m6-c2-population milestone): the read-order claim\n')
       and 'c2ReadsPi_pi_guarded' in tail and 'c2ReadsPi_pi_adjacent' in tail and 'co-membership' in tail)
print(f'{npass} passed, {nfail} failed')
print('ALL CORRESPONDENCE CHECKS PASSED' if ok else 'SOME CORRESPONDENCE CHECK FAILED')
sys.exit(0 if ok else 1)
