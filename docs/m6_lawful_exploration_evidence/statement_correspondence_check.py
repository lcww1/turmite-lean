"""Correspondence checks of the m6-lawful-exploration statements (reads repository files only).

This mechanical check SUPPLEMENTS, and does not replace, the reading of the theorem statements and proofs in
docs/m6_lawful_exploration_report.md: it confirms that the printed statements of the verifier run and the sources
say what the report says they say.

All paths are relative to ONE root, the environment variable CORRESPONDENCE_ROOT (default: the repository), so a
negative control can run this same script on a scratch copy of the data. As in
docs/m6_finite_projection_evidence/statement_correspondence_check.py the script returns a nonzero exit status when
any check fails: it ends with sys.exit(0 if ok else 1).

Data: the printed statements docs/m6_lawful_exploration_evidence/theorem_statements.txt (whitespace normalised, the
qualifying prefixes "TurmiteLean.Parity." and "TurmiteLean." dropped; the printer elides the proof
hb.finiteRotorSupport as ⋯), the prior evidence's printed statements (for the unchanged L9), and the four new
modules TurmiteLean/Parity/{Exploration,ExplorationInvariants,ExplorationCorrectness,ExplorationLabels}.lean.

(a) operational binders; (b) the T_i lookup; (c) completion versus exhaustion, and stability; (d) the question
domains and the accounting; (e) termination and the bound; (f) the frontier theorem; (g) the L9 corollary; (h)
footprint determinism; (i) the derivations named by the commission, read in the proof sources; (j) the scope
sentences and the absence of any operational evaluator, adapter or placeholder."""
import os, re, sys
from pathlib import Path
root = Path(os.environ.get('CORRESPONDENCE_ROOT', '/Users/liamwelsh/Claude/turmite-lean'))
modules = ('Exploration', 'ExplorationInvariants', 'ExplorationCorrectness', 'ExplorationLabels')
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
RB = raw_blocks(root/'docs/m6_lawful_exploration_evidence/theorem_statements.txt')
PS = {k: strip(norm(' '.join([re.match(r'^@?TurmiteLean\.Parity\.\S+ :(.*)$', v[0]).group(1)] + v[1:])))
      for k, v in RB.items()}
def body(name, keyword):
    """The source text of a declaration: from its keyword line to the next blank line."""
    m = re.search(r'(?m)^(?:noncomputable )?' + keyword + r' ' + re.escape(name) + r'(?=[\s(\[{:])', src)
    assert m, name
    rest = src[m.start():]
    end = re.search(r'\n\n', rest)
    return norm(rest[:end.start()] if end else rest)
def proof(name, keyword='theorem'):
    b = body(name, keyword)
    return b.split(':=', 1)[1] if ':=' in b else ''
def hyps(stmt):
    """The text before the final conclusion: everything up to the last top-level arrow is not computed; the
    checks below compare explicit prefixes instead."""
    return stmt
B = "{ u // ¬R.erase.NDom u } → Bool"
OV = f"(ov : {B})"
OVV = f"(ov ov' : {B})"
AG = "(∀ (q : VisQuestion), q ∈ (exploration R ov fuel).transcript → VisQuestion.AgreesWith R ov' q)"
EX = "(exploration R ov fuel)"
LAM = ("j' % 2 = 1 ∧ RealisesArcs R blank j' ∧ RotorOracleCorrect blank blank_blockAligned j' R o ∧ "
       "VisOracleCorrect blank blank_blockAligned j' R.erase ov ∧ historyParity blank blank_blockAligned j' e = v")
AUTH = "RealisesArcs R σ₀ i → VisOracleCorrect σ₀ hb i R.erase ov →"
GEN = f"∀ (σ₀ : SymbolField) (hb : BlockAligned σ₀) (i : Nat) (R : StoredArcState) {OV}, {AUTH}"
V = "(W σ₀ (returnTime σ₀ ⋯ i)).visited"
# ---------------------------------------------------------------------------------------------------------------
print('(a) operational binders: the explorer receives R, ov and the fuel, nothing else')
exact_a = {
    'visitedLookupQ': f"(R : StoredArcState) → ({B}) → Cell → Bool × List VisQuestion",
    'exploreStep': f"(R : StoredArcState) → ({B}) → ExploreState → ExploreState",
    'explore': f"(R : StoredArcState) → ({B}) → Nat → ExploreState → ExploreState",
    'exploration': f"(R : StoredArcState) → ({B}) → Nat → ExploreState",
    'completedOutput': f"(R : StoredArcState) → ({B}) → Nat → Option (List Cell × List Cell × List VisQuestion)",
    'enqueueNew': "ExploreState → List Cell → ExploreState",
    'ExploreState.stepWith': "ExploreState → Cell → List Cell → Bool × List VisQuestion → ExploreState",
    'ExploreState.afterLookup': "ExploreState → Cell → List Cell → Bool × List VisQuestion → ExploreState",
    'ExploreState.enqueue': "ExploreState → Cell → ExploreState",
    'ExploreState.init': "ExploreState",
    'neighbours4': "Cell → List Cell",
}
for n, e in exact_a.items():
    report(f'{n}: printed signature, exactly: "{e}"', PS.get(n) == e)
forbidden_inputs = r'SymbolField|BlockAligned|returnTime|\bW\b|RealisesArcs|OracleCorrect|Parity|Rotor|visited|Realises'
for n in ('visitedLookupQ', 'exploreStep', 'explore', 'exploration', 'completedOutput', 'enqueueNew',
          'ExploreState.stepWith', 'ExploreState.afterLookup', 'ExploreState.enqueue'):
    report(f'{n}: no start field, index, walk, return time, visited set, certificate, parity, rotor or proof among the '
           'inputs', not re.search(forbidden_inputs, PS[n]))
for n in ('exploreStep', 'explore', 'exploration', 'completedOutput', 'visitedLookupQ'):
    b = body(n, 'def')
    report(f'{n}: the source binders are R : StoredArcState and ov : {{u : Cell // ¬ R.erase.NDom u}} → Bool, then '
           'a fuel / state / cell argument',
           b.startswith(f'noncomputable def {n} (R : StoredArcState) (ov : {{u : Cell // ¬ R.erase.NDom u}} → Bool)'))
st = re.search(r'(?ms)^structure ExploreState where\n(.*?)\n\n', mods['Exploration']).group(1)
report(f'ExploreState has exactly the fields queue, discovered, processed, transcript: {norm(st)!r}',
       norm(st) == 'queue : List Cell discovered : List Cell processed : List (Cell × Bool) transcript : List VisQuestion')
report('ExploreState.init: the origin pending and discovered, nothing processed, nothing asked',
       body('ExploreState.init', 'def').endswith(':= ⟨[(0, 0)], [(0, 0)], [], []⟩'))
report('neighbours4: the documented order north, east, south, west',
       body('neighbours4', 'def').endswith(':= [neighbour x .north, neighbour x .east, neighbour x .south, neighbour x .west]'))
# ---------------------------------------------------------------------------------------------------------------
print('(b) the T_i lookup: the value is visitedLookup R.erase ov; stored N inside dom(N), ov outside')
report('visitedLookupQ_fst prints "(visitedLookupQ R ov u).fst = visitedLookup R.erase ov u", exactly',
       PS['visitedLookupQ_fst'] == f"∀ (R : StoredArcState) {OV} (u : Cell), (visitedLookupQ R ov u).fst = visitedLookup R.erase ov u")
report('visitedLookupQ_stored: inside dom(N), the stored N and no question',
       PS['visitedLookupQ_stored'] == f"∀ (R : StoredArcState) {OV} (u : Cell) (h : R.erase.NDom u), visitedLookupQ R ov u = (R.erase.N ⟨u, h⟩, [])")
report('visitedLookupQ_oracle: outside dom(N), ov on its own subtype and one question with the answer used',
       PS['visitedLookupQ_oracle'] == f"∀ (R : StoredArcState) {OV} (u : Cell) (h : ¬R.erase.NDom u), visitedLookupQ R ov u = (ov ⟨u, h⟩, [{{ cell := u, answer := ov ⟨u, h⟩ }}])")
report('visitedLookupQ: the definition is the dite on R.erase.NDom u, nothing else',
       body('visitedLookupQ', 'def').endswith(':= if h : R.erase.NDom u then (R.erase.N ⟨u, h⟩, []) else (ov ⟨u, h⟩, [⟨u, ov ⟨u, h⟩⟩])'))
ocl = [l for l in mods['Exploration'].splitlines() if l.startswith('open Classical')]
pos = mods['Exploration'].find('open Classical in\n/-- **The instrumented T_i visitedness lookup.**')
report(f'Exploration: one "open Classical in", scoped to visitedLookupQ alone (lines: {ocl})', ocl == ['open Classical in'] and pos > 0
       and re.search(r'open Classical in\n/--.*?-/\nnoncomputable def visitedLookupQ', mods['Exploration'], re.S) is not None)
report('exploreStep: the head of the queue is answered by visitedLookupQ R ov u, the empty queue left alone',
       body('exploreStep', 'def').endswith(':= match s.queue with | [] => s | u :: rest => s.stepWith u rest (visitedLookupQ R ov u)'))
report('exploreStep_cons prints the head answered by the instrumented lookup',
       PS['exploreStep_cons'] == f"∀ (R : StoredArcState) {OV} (s : ExploreState) (u : Cell) (rest : List Cell), s.queue = u :: rest → exploreStep R ov s = s.stepWith u rest (visitedLookupQ R ov u)")
defs_ex = re.findall(r'(?ms)^(?:noncomputable )?def .*?(?=\n\n)', mods['Exploration'])
ov_uses = [d.split('\n', 1)[0] for d in defs_ex if re.search(r'\bov ⟨', d)]
report(f'the oracle is applied in exactly one definition, visitedLookupQ: {ov_uses}',
       len(ov_uses) == 1 and 'visitedLookupQ' in ov_uses[0])
report('no module text contains visited2, ForcedVisited, visTable or Query (no T_{i+2} adapter, no tracer question type)',
       not any(re.search(r'visited2|ForcedVisited|visTable|Query', t) for t in mods.values()))
# ---------------------------------------------------------------------------------------------------------------
print('(c) completion (empty queue) versus exhaustion (pending work), and stability')
report('completedOutput: some exactly on an empty queue, read off the state',
       body('completedOutput', 'def').endswith(':= if (exploration R ov fuel).queue = [] then some ((exploration R ov fuel).positives, (exploration R ov fuel).negatives, (exploration R ov fuel).transcript) else none'))
report('completedOutput_some_iff, exactly',
       PS['completedOutput_some_iff'] == f"∀ (R : StoredArcState) {OV} (fuel : Nat), (∃ out, completedOutput R ov fuel = some out) ↔ {EX}.queue = []")
report('completedOutput_of_pending: an exhausted prefix returns none',
       PS['completedOutput_of_pending'] == f"∀ (R : StoredArcState) {OV} (fuel : Nat), {EX}.queue ≠ [] → completedOutput R ov fuel = none")
report('explore: explicit zero-fuel and empty-queue branches, one fuel unit per step',
       body('explore', 'def').endswith('| 0, s => s | n + 1, s => match s.queue with | [] => s | _ :: _ => explore R ov n (exploreStep R ov s)'))
report('explore_succ_empty: an empty queue is not charged',
       PS['explore_succ_empty'] == f"∀ (R : StoredArcState) {OV} (n : Nat) (s : ExploreState), s.queue = [] → explore R ov (n + 1) s = s")
report('exploration_stable: its conclusion is an equality of exploration at two fuels',
       PS['exploration_stable'] == f"∀ (R : StoredArcState) {OV} (n : Nat), (exploration R ov n).queue = [] → ∀ (m : Nat), n ≤ m → exploration R ov m = exploration R ov n")
report('completedOutput_stable',
       PS['completedOutput_stable'] == f"∀ (R : StoredArcState) {OV} (n : Nat), (exploration R ov n).queue = [] → ∀ (m : Nat), n ≤ m → completedOutput R ov m = completedOutput R ov n")
needs_c = ['exploration_frontier', 'exploration_positives_closed', 'exploration_mem_processed_of_discovered',
           'exploration_presents_lookup_of', 'exploration_complete_of', 'exploration_lookups_le_of_complete',
           'frontier_complete_of', 'frontier_complete', 'frontier_complete_blank', 'exploration_presents_lookup',
           'explored_presentation', 'explored_labels_iff', 'explored_labels_iff_literal']
for n in needs_c:
    report(f'{n}: carries the completion hypothesis "(exploration R ov fuel).queue = [] →"', f'{EX}.queue = [] →' in PS[n])
for n in ('exploration_correct_at_return', 'exploration_correct_at_blank_return'):
    report(f'{n}: completeness and frontier only under "((exploration R ov fuel).queue = [] →"', f'({EX}.queue = [] →' in PS[n])
report('explored_labels_iff_of_fuel: completion is derived from sufficient fuel, not assumed',
       f'{EX}.queue = []' not in PS['explored_labels_iff_of_fuel'] and '1 + 4 * L.length ≤ fuel →' in PS['explored_labels_iff_of_fuel'])
report('exploration_transcript_prefix_of_le: an exhausted prefix is the beginning of every longer run',
       PS['exploration_transcript_prefix_of_le'] == f"∀ (R : StoredArcState) {OV} (n m : Nat), n ≤ m → (exploration R ov n).transcript <+: (exploration R ov m).transcript")
# ---------------------------------------------------------------------------------------------------------------
print('(d) the question domains and the accounting')
vq = re.search(r'(?ms)^structure VisQuestion where\n(.*?)\n\n', mods['Exploration']).group(1)
report(f'VisQuestion has exactly the fields cell : Cell and answer : Bool: {norm(vq)!r}', norm(vq) == 'cell : Cell answer : Bool')
report('VisQuestion.Lawful is "¬ R.erase.NDom q.cell"',
       body('VisQuestion.Lawful', 'def') == 'def VisQuestion.Lawful (R : StoredArcState) (q : VisQuestion) : Prop := ¬ R.erase.NDom q.cell')
report('VisQuestion.AgreesWith is the recorded answer at the recorded cell, nothing else',
       body('VisQuestion.AgreesWith', 'def').endswith(":= ∀ h : ¬ R.erase.NDom q.cell, ov' ⟨q.cell, h⟩ = q.answer"))
report('exploration_transcript_lawful: lawful, with the answer used, a captured answer',
       PS['exploration_transcript_lawful'] == f"∀ (R : StoredArcState) {OV} (fuel : Nat) (q : VisQuestion), q ∈ {EX}.transcript → VisQuestion.Lawful R q ∧ q.answer = visitedLookup R.erase ov q.cell ∧ (q.cell, q.answer) ∈ {EX}.processed")
report('exploration_transcript_eq: the transcript is the list of the outside lookups with their answers',
       PS['exploration_transcript_eq'] == f"∀ (R : StoredArcState) {OV} (fuel : Nat), {EX}.transcript = List.map (fun p => {{ cell := p.fst, answer := p.snd }}) (List.filter (fun p => decide ¬R.erase.NDom p.fst) {EX}.processed)")
report('exploration_stored_silent: no question at a cell of dom(N)',
       PS['exploration_stored_silent'] == f"∀ (R : StoredArcState) {OV} (fuel : Nat) (u : Cell), R.erase.NDom u → ∀ (q : VisQuestion), q ∈ {EX}.transcript → q.cell ≠ u")
report('visitedLookupQ_stored_noQuestion', PS['visitedLookupQ_stored_noQuestion'] ==
       f"∀ (R : StoredArcState) {OV} (u : Cell), R.erase.NDom u → (visitedLookupQ R ov u).snd = []")
report('visitedLookupQ_event', PS['visitedLookupQ_event'] ==
       f"∀ (R : StoredArcState) {OV} (u : Cell) (q : VisQuestion), q ∈ (visitedLookupQ R ov u).snd → q.cell = u ∧ VisQuestion.Lawful R q ∧ q.answer = visitedLookup R.erase ov u")
report('exploration_outside_recorded', PS['exploration_outside_recorded'] ==
       f"∀ (R : StoredArcState) {OV} (fuel : Nat) (u : Cell) (b : Bool), (u, b) ∈ {EX}.processed → ¬R.erase.NDom u → {{ cell := u, answer := b }} ∈ {EX}.transcript")
acc = {
    'exploration_processed_nodup': f"∀ (R : StoredArcState) {OV} (fuel : Nat), (List.map Prod.fst {EX}.processed).Nodup",
    'exploration_lookups_eq': f"∀ (R : StoredArcState) {OV} (fuel : Nat), {EX}.lookups = {EX}.positives.length + {EX}.negatives.length",
    'exploration_externalQuestions_le': f"∀ (R : StoredArcState) {OV} (fuel : Nat), {EX}.externalQuestions ≤ {EX}.lookups",
    'exploration_transcript_cells_nodup': f"∀ (R : StoredArcState) {OV} (fuel : Nat), (List.map VisQuestion.cell {EX}.transcript).Nodup",
    'exploration_lookups_le_fuel': f"∀ (R : StoredArcState) {OV} (fuel : Nat), {EX}.lookups ≤ fuel",
    'exploration_queue_disjoint': f"∀ (R : StoredArcState) {OV} (fuel : Nat) (x : Cell), x ∈ {EX}.queue → ¬x ∈ List.map Prod.fst {EX}.processed",
    'exploration_mem_processed_iff': f"∀ (R : StoredArcState) {OV} (fuel : Nat) (x : Cell), x ∈ List.map Prod.fst {EX}.processed ↔ x ∈ {EX}.positives ∨ x ∈ {EX}.negatives",
    'exploration_not_mem_both': f"∀ (R : StoredArcState) {OV} (fuel : Nat) (x : Cell), x ∈ {EX}.positives → ¬x ∈ {EX}.negatives",
    'exploration_provenance': f"∀ (R : StoredArcState) {OV} (fuel : Nat) (y : Cell), y ∈ {EX}.discovered → y = (0, 0) ∨ ∃ x, x ∈ {EX}.positives ∧ ∃ d, y = neighbour x d",
}
for n, e in acc.items():
    report(f'{n}: exactly as stated in the report', PS.get(n) == e)
report('lookups and externalQuestions are separate counts: processed.length and transcript.length',
       body('ExploreState.lookups', 'def').endswith(':= s.processed.length') and
       body('ExploreState.externalQuestions', 'def').endswith(':= s.transcript.length'))
# ---------------------------------------------------------------------------------------------------------------
print('(e) termination and the bound')
report('exploration_complete_of_fuel: "1 + 4 * L.length ≤ fuel → (exploration R ov fuel).queue = []" from the presentation '
       'of the actual visited set, which is a hypothesis only',
       PS['exploration_complete_of_fuel'] == f"{GEN} ∀ (L : List Cell), (∀ (x : Cell), {V} x = true ↔ x ∈ L) → ∀ (fuel : Nat), 1 + 4 * L.length ≤ fuel → {EX}.queue = []")
report('exploration_lookups_le: at most 1 + 4 · |L| lookups for every presenting list',
       PS['exploration_lookups_le'] == f"{GEN} ∀ (fuel : Nat) (L : List Cell), (∀ (x : Cell), {V} x = true ↔ x ∈ L) → {EX}.processed.length ≤ 1 + 4 * L.length")
report('exploration_bound_distinct: the 1 + 4m form with a duplicate-free presentation (L.Nodup)',
       PS['exploration_bound_distinct'] == f"{GEN} ∀ (fuel : Nat), ∃ L, L.Nodup ∧ (∀ (x : Cell), {V} x = true ↔ x ∈ L) ∧ {EX}.processed.length ≤ 1 + 4 * L.length ∧ (1 + 4 * L.length ≤ fuel → {EX}.queue = [])")
report('nodup_presentation_length_eq: m is well defined',
       PS['nodup_presentation_length_eq'] == "∀ (L L' : List Cell), L.Nodup → L'.Nodup → (∀ (x : Cell), x ∈ L ↔ x ∈ L') → L.length = L'.length")
report('exploration_terminates: the exploration eventually completes',
       PS['exploration_terminates'] == f"{GEN} ∃ fuel, {EX}.queue = []")
report('exploration_zero_return: the zero return separately (nothing visited, E empty, one unit completes)',
       PS['exploration_zero_return'] == f"{GEN} returnTime σ₀ ⋯ i = 0 → ∀ (fuel : Nat), (∀ (x : Cell), {V} x = false) ∧ {EX}.positives = [] ∧ (1 ≤ fuel → {EX}.queue = [])")
report('exploration_sound: every positive answer is genuinely visited',
       PS['exploration_sound'] == f"{GEN} ∀ (fuel : Nat) (x : Cell), x ∈ {EX}.positives → {V} x = true")
report('exploration_complete_of: on completion E is exactly the visited set',
       PS['exploration_complete_of'] == f"{GEN} ∀ (fuel : Nat), {EX}.queue = [] → ∀ (x : Cell), {V} x = true ↔ x ∈ {EX}.positives")
pk = PS['exploration_correct_at_return']
report('exploration_correct_at_return: the hypotheses are exactly σ₀, hb, i, R, ov, RealisesArcs, VisOracleCorrect, fuel',
       pk.startswith(f"{GEN} ∀ (fuel : Nat), (∀ (x : Cell), x ∈ {EX}.positives → {V} x = true) ∧"))
for n in ('exploration_correct_at_return', 'exploration_correct_at_blank_return', 'exploration_complete_of_fuel',
          'exploration_complete_of', 'exploration_presents_lookup_of', 'frontier_complete', 'frontier_complete_of'):
    report(f'{n}: no oddness, reflection, rotor or parity hypothesis', not re.search(r'% 2|Reflect|reflect|Rotor|Parity|historyParity', PS[n]))
report('exploration_correct_at_blank_return: the blank specialisation at every index j',
       PS['exploration_correct_at_blank_return'].startswith(f"∀ (j : Nat) (R : StoredArcState) {OV}, RealisesArcs R blank j → VisOracleCorrect blank blank_blockAligned j R.erase ov → ∀ (fuel : Nat),"))
# ---------------------------------------------------------------------------------------------------------------
print('(f) the frontier theorem')
fc = PS['frontier_complete']
report('frontier_complete: two starts and two indices, both returns authentic, the first complete, agreement on the '
       'first transcript, exactly',
       fc == (f"∀ (σ₀ σ₀' : SymbolField) (hb : BlockAligned σ₀) (hb' : BlockAligned σ₀') (i i' : Nat) (R : StoredArcState) {OVV} (fuel : Nat), "
              f"RealisesArcs R σ₀ i → VisOracleCorrect σ₀ hb i R.erase ov → {EX}.queue = [] → RealisesArcs R σ₀' i' → "
              f"VisOracleCorrect σ₀' hb' i' R.erase ov' → {AG} → "
              f"(∀ (x : Cell), (W σ₀' (returnTime σ₀' ⋯ i')).visited x = true ↔ x ∈ {EX}.positives) ∧ "
              f"∀ (x : Cell), (W σ₀' (returnTime σ₀' ⋯ i')).visited x = true ↔ {V} x = true"))
report('frontier_complete_of: the second return only (the first need not be authentic), exactly',
       PS['frontier_complete_of'] == (f"∀ (σ₀' : SymbolField) (hb' : BlockAligned σ₀') (i' : Nat) (R : StoredArcState) {OVV} (fuel : Nat), "
              f"{EX}.queue = [] → RealisesArcs R σ₀' i' → VisOracleCorrect σ₀' hb' i' R.erase ov' → {AG} → "
              f"∀ (x : Cell), (W σ₀' (returnTime σ₀' ⋯ i')).visited x = true ↔ x ∈ {EX}.positives"))
report('frontier_complete_blank: two blank indices j and j\'',
       PS['frontier_complete_blank'].startswith(f"∀ (j j' : Nat) (R : StoredArcState) {OVV} (fuel : Nat),"))
for n in ('frontier_complete', 'frontier_complete_of', 'frontier_complete_blank'):
    s = PS[n]
    report(f'{n}: no equality of the two oracles, no supplied visited set or list', not re.search(r"ov' = ov|ov = ov'|List Cell|x ∈ L\b", s))
    report(f'{n}: the agreement hypothesis is quantified over the first execution\'s transcript only', s.count(AG) == 1 and s.count('AgreesWith') == 1)
report('frontier theorem distinct from equality of executions: exploration_det concludes an equality of states, '
       'frontier_complete_of a visited-set equivalence',
       PS['exploration_det'].endswith("→ exploration R ov' fuel = exploration R ov fuel") and
       PS['frontier_complete_of'].endswith(f"↔ x ∈ {EX}.positives"))
# ---------------------------------------------------------------------------------------------------------------
print('(g) the L9 corollary')
L9 = (f"∀ (j : Nat) (R : StoredArcState) (o : {{ c // ¬R.Material c }} → Rotor) {OV} (e : LatticeHalfEdge) (fuel : Nat), "
      f"RealisesArcs R blank j → VisOracleCorrect blank blank_blockAligned j R.erase ov → {EX}.queue = [] → ∀ (v : Parity), "
      f"blankLabelSet R o ov e v ↔ ∃ j', returnTime blank ⋯ j' < BOUND ∧ {LAM}")
report('explored_labels_iff: "blankLabelSet R o ov e v ↔ ∃ j\'" below projectedStateBound (exploration R ov fuel).positives.length + 1, exactly',
       PS['explored_labels_iff'] == L9.replace('BOUND', f'projectedStateBound {EX}.positives.length + 1'))
report('explored_labels_iff_literal: the bound |E| * 2 ^ (7 * |E| + 2) + 1, exactly',
       PS['explored_labels_iff_literal'] == L9.replace('BOUND', f'{EX}.positives.length * 2 ^ (7 * {EX}.positives.length + 2) + 1'))
report('explored_presentation: the actual output is duplicate-free and presents the lookup',
       PS['explored_presentation'] == (f"∀ (j : Nat) (R : StoredArcState) {OV} (fuel : Nat), RealisesArcs R blank j → VisOracleCorrect blank blank_blockAligned j R.erase ov → "
                                       f"{EX}.queue = [] → {EX}.positives.Nodup ∧ ∀ (x : Cell), visitedLookup R.erase ov x = true ↔ x ∈ {EX}.positives"))
report('exploration_presents_lookup: "∀ x, visitedLookup R.erase ov x = true ↔ x ∈ E"',
       PS['exploration_presents_lookup'].endswith(f"{EX}.queue = [] → ∀ (x : Cell), visitedLookup R.erase ov x = true ↔ x ∈ {EX}.positives"))
prior = raw_blocks(root/'docs/m6_finite_projection_evidence/theorem_statements.txt')
report('the reviewed blankLabelSet_iff_bounded block is byte-identical to the prior evidence\'s',
       RB.get('blankLabelSet_iff_bounded') == prior.get('blankLabelSet_iff_bounded') and RB.get('blankLabelSet_iff_bounded') is not None)
report('the reviewed bounded_labels_iff block is byte-identical to the prior evidence\'s',
       RB.get('bounded_labels_iff') == prior.get('bounded_labels_iff') and RB.get('bounded_labels_iff') is not None)
report('explored_labels_iff is the UNCHANGED L9 instantiated with the actual output E',
       proof('explored_labels_iff').strip().startswith('blankLabelSet_iff_bounded R o ov e (exploration R ov fuel).positives (exploration_presents_lookup j R ov fuel hR hov hc) v'))
report('the L9 statements take no semantic list as input (the sufficient-fuel form takes L only as a hypothesis)',
       'List Cell' not in PS['explored_labels_iff'] and 'List Cell' not in PS['explored_labels_iff_literal'])
# ---------------------------------------------------------------------------------------------------------------
print('(h) footprint determinism')
report('exploration_det: no hypothesis beyond the agreement on the transcript, exactly',
       PS['exploration_det'] == f"∀ (R : StoredArcState) {OVV} (fuel : Nat), {AG} → exploration R ov' fuel = exploration R ov fuel")
report('explore_det: the same for every fuel and start state',
       PS['explore_det'] == f"∀ (R : StoredArcState) {OVV} (n : Nat) (s : ExploreState), (∀ (q : VisQuestion), q ∈ (explore R ov n s).transcript → VisQuestion.AgreesWith R ov' q) → explore R ov' n s = explore R ov n s")
report('completedOutput_det', PS['completedOutput_det'] == f"∀ (R : StoredArcState) {OVV} (fuel : Nat), {AG} → completedOutput R ov' fuel = completedOutput R ov fuel")
report('visitedLookupQ_det', PS['visitedLookupQ_det'] == f"∀ (R : StoredArcState) {OVV} (u : Cell), (∀ (q : VisQuestion), q ∈ (visitedLookupQ R ov u).snd → VisQuestion.AgreesWith R ov' q) → visitedLookupQ R ov' u = visitedLookupQ R ov u")
# ---------------------------------------------------------------------------------------------------------------
print('(i) the derivations, read in the proof sources')
derivs = [
    ('exploration_presents_lookup_of', 'completeness through the walk\'s connectivity (visitedLookup_closure_of), the origin, closure of E',
     ['visitedLookup_closure_of', 'origin_visited σ₀ hpos', 'exploration_positives_closed', 'exploration_zero_return']),
    ('exploration_complete_of', 'the lookup is the actual visited set', ['visitedLookup_correct_arcs']),
    ('exploration_sound', 'soundness from the captured answers', ['exploration_answers', 'visitedLookup_correct_arcs']),
    ('exploration_discovered_subset', 'provenance and soundness', ['exploration_provenance', 'exploration_sound']),
    ('exploration_discovered_le', 'duplicate-free discovered cells inside 1 + 4 · |L| candidates', ['length_le_of_subset', 'flatMap_neighbours4_length']),
    ('exploration_complete_of_fuel', 'no skipped step while work is pending', ['exploration_lookups_eq_fuel_of_pending', 'exploration_discovered_le', 'List.length_pos_iff']),
    ('exploration_zero_return', 'the zero return through W_zero_fields', ['W_zero_fields', 'exploration_sound']),
    ('frontier_complete_of', 'determinism, then the SECOND return\'s own completeness', ['exploration_det', "exploration_complete_of σ₀' hb' i' R ov' hR' hov' fuel"]),
    ('explore_det', 'agreement at the recorded questions only', ['visitedLookupQ_det', 'explore_transcript_prefix', 'exploreStep_transcript']),
    ('exploration_stable', 'the empty queue is absorbing', ['explore_add', 'explore_of_complete']),
    ('exploreInv_step', 'the transcript invariant from the per-lookup questions', ['visitedLookupQ_snd_filter', 'visitedLookupQ_fst']),
]
for n, label, toks in derivs:
    b = proof(n)
    report(f'{n}: {label}: {toks}', all(t in b for t in toks))
# ---------------------------------------------------------------------------------------------------------------
print('(j) scope sentences; no evaluator, adapter, placeholder or classical choice of an answer')
h1 = norm(mods['Exploration'].split('-/', 1)[0])
for t in ["The explorer's ONLY inputs are the stored record `R`", 'used solely to totalise the traversal',
          'is exactly the existing T_i lookup `visitedLookup R.erase ov`', 'no forced-visited branch and no T_{i+2} adapter',
          'decided classically, exactly as in `visitedLookup` itself', 'This is a mathematical operational model',
          'It does not resolve U1', 'no blank-walk replay and no M2 interpretation',
          'no semantic search and no classical choice of a finished answer replaces the traversal']:
    report(f'Exploration header: "{t}"', t in h1)
h2 = norm(mods['ExplorationInvariants'].split('-/', 1)[0])
report('ExplorationInvariants header: arbitrary inputs, no authenticity, completeness or termination claimed',
       'ARBITRARY inputs' in h2 and 'No authenticity, completeness or termination is claimed' in h2)
h3 = norm(mods['ExplorationCorrectness'].split('-/', 1)[0])
report('ExplorationCorrectness header: a finite negative frontier alone is not enough; inauthentic inputs excluded',
       'A finite negative frontier alone is not enough' in h3 and 'no completeness or authenticity detection is claimed' in h3)
h4 = norm(mods['ExplorationLabels'].split('-/', 1)[0])
for t in ["This supplies L9's visited-set presentation from lawful observations",
          "L9's candidate-compatibility conditions `RealisesArcs`, `RotorOracleCorrect` and `VisOracleCorrect` remain semantic",
          'Nothing here implements candidate enumeration, finite record comparison, Theorem F or parity recovery',
          'nothing is claimed about determination or non-determination on R']:
    report(f'ExplorationLabels header: "{t}"', t in h4)
report('no proof placeholder or unsafe construct in the new modules',
       not re.search(r'\b(sorry|admit|axiom|native_decide|unsafe|implemented_by)\b', src))
report('no #eval, no example, no if_pos / if_neg, no simp, no unfold in the new modules',
       not re.search(r'#eval|^example\b|\bif_pos\b|\bif_neg\b|\bsimp\b|\bunfold\b', src, re.M))
report('no classical choice of an answer: no Classical.choice, choose, Classical.some or epsilon in the sources',
       not re.search(r'Classical\.choice|\bchoose\b|Classical\.some|Classical\.epsilon', src))
report('no traceDX, ParityRequest or other operational evaluator is named',
       not re.search(r'\b(traceDX|ParityRequest|ParityInput|adaptedTraceDX|runPackets|PacketState)\b', src))
imports = re.findall(r'(?m)^import (\S+)$', src)
report(f'imports: {imports} (never TurmiteLean.Parity.All or an adapter/tracer module)',
       not set(imports) & {'TurmiteLean.Parity.All', 'TurmiteLean.Parity.Visited2Lookup', 'TurmiteLean.Parity.Visited2Domain',
                           'TurmiteLean.Parity.Visited2Table', 'TurmiteLean.Parity.Node10Pipeline', 'TurmiteLean.Parity.TracingQueries'})
counts = {m: len(re.findall(r'(?m)^(?:noncomputable )?(?:theorem|def|structure) ', t)) for m, t in mods.items()}
print('declarations per module:', counts, 'total', sum(counts.values()))
print(f'PASS lines: {npass}; FAIL lines: {nfail}')
print('ALL CORRESPONDENCE CHECKS PASSED' if ok else 'SOME CORRESPONDENCE CHECK FAILED')
sys.exit(0 if ok else 1)
