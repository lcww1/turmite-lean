"""Correspondence checks of the m6-finite-observations statements (reads repository files only).

This mechanical check SUPPLEMENTS, and does not replace, the reading of the theorem statements and proofs in
docs/m6_finite_observations_report.md: it confirms that the printed statements of the verifier run and the sources
say what the report says they say.

All paths are relative to ONE root, the environment variable CORRESPONDENCE_ROOT (default: the repository), so the
negative controls can run this same script on scratch copies of the data. As in
docs/m6_lawful_exploration_evidence/statement_correspondence_check.py the script returns a nonzero exit status when
any check fails: it ends with sys.exit(0 if ok else 1).

Data: the printed statements docs/m6_finite_observations_evidence/theorem_statements.txt (whitespace normalised, the
qualifying prefixes "TurmiteLean.Parity." and "TurmiteLean." dropped; the printer elides the proof
hb.finiteRotorSupport as ⋯), the prior evidence's printed statements (for the reviewed blocks), the #print output of
the two determination properties docs/m6_finite_observations_evidence/determination_properties_print.txt (#check
shows only their type, Prop), the reviewed source TurmiteLean/Parity/TracingQueries.lean (the unchanged Query type),
and the three new modules TurmiteLean/Parity/{Observation,ObservationCorrectness,DeterminationEquivalence}.lean.

(a) operational binders; (b) failure branches (exhaustion) and the completion branch; (c) the actual combined
transcript and the bridge; (d) the original query domains, the answers used and the accounting, with the reviewed
blocks byte-identical; (e) the full-oracle conclusion (no global-oracle-equality premise); (f) the quantifiers of the
two determination properties and their equivalence; (g) the bound, sufficient fuel, stability and the zero return;
(h) the derivations named by the commission, read in the proof sources (determinism: explorations equal BEFORE the
rotor samples are compared); (i) the scope sentences and the absence of any evaluator, excluded name or
placeholder."""
import os, re, sys
from pathlib import Path
root = Path(os.environ.get('CORRESPONDENCE_ROOT', '/Users/liamwelsh/Claude/turmite-lean'))
modules = ('Observation', 'ObservationCorrectness', 'DeterminationEquivalence')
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
EV = root/'docs/m6_finite_observations_evidence'
RB = raw_blocks(EV/'theorem_statements.txt')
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
def top_arrows(s):
    """Positions of the top-level arrows (outside every bracket) of a normalised statement."""
    depth = 0; pos = []
    i = 0
    while i < len(s):
        ch = s[i]
        if ch in '([{⟨': depth += 1
        elif ch in ')]}⟩': depth -= 1
        elif s.startswith(' → ', i) and depth == 0: pos.append(i)
        i += 1
    return pos
BO = "{ c // ¬R.Material c } → Rotor"
BOV = "{ u // ¬R.erase.NDom u } → Bool"
O = f"(o : {BO})"; OO = f"(o o' : {BO})"; OV = f"(ov : {BOV})"; OVV = f"(ov ov' : {BOV})"
EX = "(exploration R ov fuel)"
OBS = "(observation R o ov fuel)"
BASE = f"∀ (R : StoredArcState) {O} {OV} (fuel : Nat),"
AGQ = f"(∀ (q : Query), q ∈ {OBS}.transcript → Query.AgreesWith R o' ov' q)"
AUTH = "RealisesArcs R σ₀ i → VisOracleCorrect σ₀ hb i R.erase ov →"
GEN = f"∀ (σ₀ : SymbolField) (hb : BlockAligned σ₀) (i : Nat) (R : StoredArcState) {O} {OV}, {AUTH}"
V = "(W σ₀ (returnTime σ₀ ⋯ i)).visited"
PRES = f"(∀ (x : Cell), {V} x = true ↔ x ∈ L)"
B2 = (f"∀ (j j' : Nat) (R : StoredArcState) {OO} {OVV} (fuel : Nat), RealisesArcs R blank j → "
      "RotorOracleCorrect blank blank_blockAligned j R o → VisOracleCorrect blank blank_blockAligned j R.erase ov → "
      "RealisesArcs R blank j' → RotorOracleCorrect blank blank_blockAligned j' R o' → "
      f"VisOracleCorrect blank blank_blockAligned j' R.erase ov' → {EX}.queue = [] →")
CONCL = f"(∀ (u : {{ u // ¬R.erase.NDom u }}), ov' u = ov u) ∧ ∀ (c : {{ c // ¬R.Material c }}), o' c = o c"
# ---------------------------------------------------------------------------------------------------------------
print('(a) operational binders: the observer receives R, o, ov and the fuel, nothing else')
exact_a = {
    'observation': f"(R : StoredArcState) → ({BO}) → ({BOV}) → Nat → Observation",
    'rotorSample': f"(R : StoredArcState) → ({BO}) → List Cell → List (Cell × Rotor) × List Query",
    'rotorLookupQ': f"(R : StoredArcState) → ({BO}) → Cell → Rotor × List Query",
    'Observation.transcript': "Observation → List Query",
    'Observation.state': "Observation → ExploreState",
    'Observation.rotors': "Observation → List (Cell × Rotor)",
    'Observation.rotorQuestions': "Observation → List Query",
    'Observation.IsComplete': "Observation → Prop",
    'ExploreState.queries': "ExploreState → List Query",
    'VisQuestion.toQuery': "VisQuestion → Query",
    'Query.cell': "Query → Cell", 'Query.visCell': "Query → Option Cell", 'Query.rotorCell': "Query → Option Cell",
    'Observation': "Type",
}
for n, e in exact_a.items():
    report(f'{n}: printed signature, exactly: "{e}"', PS.get(n) == e)
forbidden_inputs = r'SymbolField|BlockAligned|returnTime|\bW\b|RealisesArcs|OracleCorrect|Parity|LatticeHalfEdge|visited|blank|Nodup|Certificate|Prop\b'
for n in ('observation', 'rotorSample', 'rotorLookupQ', 'Observation.transcript', 'ExploreState.queries'):
    report(f'{n}: no start field, index, walk, return time, visited set, certificate, parity, half-edge or proof among '
           'the inputs', not re.search(forbidden_inputs, PS[n]))
report('observation: no List Cell among its inputs (no semantic presentation), exactly four arguments',
       'List Cell' not in PS['observation'] and len(top_arrows(PS['observation'])) == 4)
for n, start in (('observation', 'noncomputable def observation (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor) (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (fuel : Nat) : Observation :='),
                 ('rotorLookupQ', 'noncomputable def rotorLookupQ (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor) (x : Cell) : Rotor × List Query :='),
                 ('rotorSample', 'noncomputable def rotorSample (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor) : List Cell → List (Cell × Rotor) × List Query')):
    report(f'{n}: the source binders, exactly: "{start}"', body(n, 'def').startswith(start))
ind = re.search(r'(?ms)^inductive Observation where\n(.*?)\n\n', mods['Observation']).group(1)
report(f'Observation has exactly the constructors exhausted (s : ExploreState) and completed (s, rotors, rotorQuestions): {norm(ind)!r}',
       norm(ind) == '| exhausted (s : ExploreState) | completed (s : ExploreState) (rotors : List (Cell × Rotor)) (rotorQuestions : List Query)')
report('Observation: no deriving clause', 'deriving' not in mods['Observation'])
# ---------------------------------------------------------------------------------------------------------------
print('(b) the failure branch (exhaustion) and the completion branch')
report('observation: the unchanged exploration first; the completion test is the empty queue; on completion the rotor '
       'sample over E = (exploration R ov fuel).positives; otherwise the captured state alone',
       body('observation', 'def').endswith(':= if (exploration R ov fuel).queue = [] then .completed (exploration R ov fuel) '
                                           '(rotorSample R o (exploration R ov fuel).positives).1 (rotorSample R o (exploration R ov fuel).positives).2 '
                                           'else .exhausted (exploration R ov fuel)'))
exact_b = {
    'observation_of_pending': f"{BASE} {EX}.queue ≠ [] → observation R o ov fuel = Observation.exhausted {EX}",
    'observation_transcript_of_pending': f"{BASE} {EX}.queue ≠ [] → {OBS}.transcript = {EX}.queries",
    'observation_rotorQuestions_of_pending': f"{BASE} {EX}.queue ≠ [] → {OBS}.rotorQuestions = []",
    'observation_rotors_of_pending': f"{BASE} {EX}.queue ≠ [] → {OBS}.rotors = []",
    'observation_of_complete': (f"{BASE} {EX}.queue = [] → observation R o ov fuel = Observation.completed {EX} "
                                f"(rotorSample R o {EX}.positives).fst (rotorSample R o {EX}.positives).snd"),
    'observation_rotorQuestions_of_complete': f"{BASE} {EX}.queue = [] → {OBS}.rotorQuestions = (rotorSample R o {EX}.positives).snd",
    'observation_state': f"{BASE} {OBS}.state = exploration R ov fuel",
    'observation_isComplete_iff': f"{BASE} {OBS}.IsComplete ↔ {EX}.queue = []",
    'mem_observation_rotorQuestions': (f"∀ (R : StoredArcState) {O} {OV} (fuel : Nat) (q : Query), q ∈ {OBS}.rotorQuestions ↔ "
                                       f"{EX}.queue = [] ∧ ∃ x, x ∈ {EX}.positives ∧ ∃ h, q = Query.rotor x (o ⟨x, h⟩)"),
    'observation_rotorQuestions_cells': (f"{BASE} {EX}.queue = [] → List.map Query.cell {OBS}.rotorQuestions = "
                                         f"List.filter (fun x => decide ¬R.Material x) {EX}.positives"),
}
for n, e in exact_b.items():
    report(f'{n}: exactly as stated in the report', PS.get(n) == e)
report('the exhaustion branch carries no rotor sample: observation_of_pending and observation_transcript_of_pending '
       'mention no rotorSample', 'rotorSample' not in PS['observation_of_pending'] and 'rotorSample' not in PS['observation_transcript_of_pending'])
# ---------------------------------------------------------------------------------------------------------------
print('(c) the actual combined transcript and the bridge to the reviewed query language')
report('Observation.transcript: the exploration queries alone on exhaustion, then the rotor questions only on completion',
       body('Observation.transcript', 'def') == 'def Observation.transcript : Observation → List Query | .exhausted s => s.queries | .completed s _ qs => s.queries ++ qs')
report('VisQuestion.toQuery: the existing Query.vis constructor with the same cell and answer',
       body('VisQuestion.toQuery', 'def') == 'def VisQuestion.toQuery (q : VisQuestion) : Query := .vis q.cell q.answer')
report('ExploreState.queries: the transcript mapped in order',
       body('ExploreState.queries', 'def') == 'def ExploreState.queries (s : ExploreState) : List Query := s.transcript.map VisQuestion.toQuery')
exact_c = {
    'ExploreState.queries_eq': "∀ (s : ExploreState), s.queries = List.map (fun v => Query.vis v.cell v.answer) s.transcript",
    'VisQuestion.toQuery_lawful': "∀ (R : StoredArcState) (q : VisQuestion), Query.Lawful R q.toQuery ↔ VisQuestion.Lawful R q",
    'VisQuestion.toQuery_agreesWith': f"∀ (R : StoredArcState) (o' : {BO}) (ov' : {BOV}) (q : VisQuestion), Query.AgreesWith R o' ov' q.toQuery ↔ VisQuestion.AgreesWith R ov' q",
    'ExploreState.queries_length': "∀ (s : ExploreState), s.queries.length = s.externalQuestions",
    'observation_transcript_of_complete': f"{BASE} {EX}.queue = [] → {OBS}.transcript = {EX}.queries ++ (rotorSample R o {EX}.positives).snd",
    'observation_transcript_eq': f"{BASE} {OBS}.transcript = {EX}.queries ++ {OBS}.rotorQuestions",
    'mem_observation_transcript': (f"∀ (R : StoredArcState) {O} {OV} (fuel : Nat) (q : Query), q ∈ {OBS}.transcript ↔ "
                                   f"(∃ v, v ∈ {EX}.transcript ∧ q = v.toQuery) ∨ q ∈ {OBS}.rotorQuestions"),
}
for n, e in exact_c.items():
    report(f'{n}: exactly as stated in the report', PS.get(n) == e)
for n in ('VisQuestion.toQuery_lawful', 'VisQuestion.toQuery_agreesWith'):
    report(f'{n}: proved by Iff.rfl (the two propositions are the same)', proof(n).strip() == 'Iff.rfl')
tq = (root/'TurmiteLean/Parity/TracingQueries.lean').read_text(encoding='utf-8')
report('the reviewed Query type is unchanged and reused: rotor (x : Cell) (r : Rotor) | vis (u : Cell) (b : Bool)',
       'inductive Query where\n  | rotor (x : Cell) (r : Rotor)\n  | vis (u : Cell) (b : Bool)\n' in tq)
report('no new module redeclares Query, Query.Lawful or Query.AgreesWith',
       not re.search(r'(?m)^(?:inductive|structure|def) (Query|Query\.Lawful|Query\.AgreesWith)(?=[\s(:])', src))
# ---------------------------------------------------------------------------------------------------------------
print('(d) the original query domains, the answers used, the accounting; the reviewed blocks unchanged')
exact_d = {
    'observation_vis_lawful': f"∀ (R : StoredArcState) {O} {OV} (fuel : Nat) (u : Cell) (b : Bool), Query.vis u b ∈ {OBS}.transcript → ¬R.erase.NDom u",
    'observation_rotor_lawful': f"∀ (R : StoredArcState) {O} {OV} (fuel : Nat) (x : Cell) (r : Rotor), Query.rotor x r ∈ {OBS}.transcript → ¬R.Material x",
    'observation_transcript_lawful': f"∀ (R : StoredArcState) {O} {OV} (fuel : Nat) (q : Query), q ∈ {OBS}.transcript → Query.Lawful R q",
    'observation_vis_answer': (f"∀ (R : StoredArcState) {O} {OV} (fuel : Nat) (u : Cell) (b : Bool), Query.vis u b ∈ {OBS}.transcript → "
                               f"(u, b) ∈ {EX}.processed ∧ b = visitedLookup R.erase ov u"),
    'observation_rotor_answer': (f"∀ (R : StoredArcState) {O} {OV} (fuel : Nat) (x : Cell) (r : Rotor), Query.rotor x r ∈ {OBS}.transcript → "
                                 f"x ∈ {EX}.positives ∧ (x, r) ∈ {OBS}.rotors ∧ r = R.rotorLookup o x"),
    'observation_transcript_agrees': f"∀ (R : StoredArcState) {O} {OV} (fuel : Nat) (q : Query), q ∈ {OBS}.transcript → Query.AgreesWith R o ov q",
    'observation_visCells_nodup': f"{BASE} (List.filterMap Query.visCell {OBS}.transcript).Nodup",
    'observation_rotorCells_nodup': f"{BASE} (List.filterMap Query.rotorCell {OBS}.transcript).Nodup",
    'observation_visCells_eq': f"{BASE} List.filterMap Query.visCell {OBS}.transcript = List.map VisQuestion.cell {EX}.transcript",
    'observation_rotorQuestions_le': f"{BASE} {OBS}.rotorQuestions.length ≤ {EX}.positives.length",
    'observation_rotorQuestions_le_rotors': f"{BASE} {OBS}.rotorQuestions.length ≤ {OBS}.rotors.length",
    'observation_transcript_length': f"{BASE} {OBS}.transcript.length = {EX}.externalQuestions + {OBS}.rotorQuestions.length",
    'observation_rotors_eq_of_complete': f"{BASE} {EX}.queue = [] → {OBS}.rotors = List.map (fun x => (x, R.rotorLookup o x)) {EX}.positives",
    'rotorLookupQ_fst': f"∀ (R : StoredArcState) {O} (x : Cell), (rotorLookupQ R o x).fst = R.rotorLookup o x",
    'rotorLookupQ_snd': f"∀ (R : StoredArcState) {O} (x : Cell), (rotorLookupQ R o x).snd = (lookupTileQ R o x).snd",
    'rotorLookupQ_material': f"∀ (R : StoredArcState) {O} (x : Cell), R.Material x → (rotorLookupQ R o x).snd = []",
    'rotorLookupQ_oracle': f"∀ (R : StoredArcState) {O} (x : Cell) (h : ¬R.Material x), (rotorLookupQ R o x).snd = [Query.rotor x (o ⟨x, h⟩)]",
    'rotorSample_fst': f"∀ (R : StoredArcState) {O} (L : List Cell), (rotorSample R o L).fst = List.map (fun x => (x, R.rotorLookup o x)) L",
    'rotorSample_snd_cells': f"∀ (R : StoredArcState) {O} (L : List Cell), List.map Query.cell (rotorSample R o L).snd = List.filter (fun x => decide ¬R.Material x) L",
    'mem_rotorSample_snd': f"∀ (R : StoredArcState) {O} (L : List Cell) (q : Query), q ∈ (rotorSample R o L).snd ↔ ∃ x, x ∈ L ∧ ∃ h, q = Query.rotor x (o ⟨x, h⟩)",
    'rotorSample_snd_length_le': f"∀ (R : StoredArcState) {O} (L : List Cell), (rotorSample R o L).snd.length ≤ L.length",
}
for n, e in exact_d.items():
    report(f'{n}: exactly as stated in the report', PS.get(n) == e)
report('rotorLookupQ: the dite on R.Material x — the recovered rotor and no question, or the oracle with one question',
       body('rotorLookupQ', 'def').endswith(':= if h : R.Material x then (R.materialRotor x h, []) else (o ⟨x, h⟩, [.rotor x (o ⟨x, h⟩)])'))
defs_new = re.findall(r'(?ms)^(?:noncomputable )?def .*?(?=\n\n)', src)
o_uses = [d.split('\n', 1)[0] for d in defs_new if re.search(r'\bo ⟨', d)]
ov_uses = [d.split('\n', 1)[0] for d in defs_new if re.search(r'\bov ⟨', d)]
report(f'the rotor oracle is applied in exactly one new definition, rotorLookupQ: {o_uses}', len(o_uses) == 1 and 'rotorLookupQ' in o_uses[0])
report(f'the visitedness oracle is applied in no new definition (only through the reviewed exploration): {ov_uses}', not ov_uses)
prior = raw_blocks(root/'docs/m6_lawful_exploration_evidence/theorem_statements.txt')
for n in ('Query', 'Query.Lawful', 'Query.AgreesWith', 'exploration_det', 'frontier_complete_blank', 'exploration_terminates',
          'unvisited_symbols_start', 'exploration_stable', 'exploration_complete_of', 'exploration_zero_return',
          'exploration_lookups_le', 'exploration_transcript_lawful', 'exploration', 'visitedLookupQ', 'lookupTileQ',
          'lookupTileQ_material', 'lookupTileQ_oracle', 'StoredArcState.rotorLookup', 'RotorOracleCorrect', 'VisOracleCorrect',
          'historyParity'):
    report(f'the reviewed block {n} is byte-identical to the prior evidence\'s', RB.get(n) is not None and RB.get(n) == prior.get(n))
# ---------------------------------------------------------------------------------------------------------------
print('(e) the full-oracle conclusion: two indices, both authenticity packages, completion, agreement on the finite transcript')
oe = PS['observed_oracles_eq']
report('observed_oracles_eq, exactly', oe == f"{B2} {AGQ} → {CONCL}")
arr = top_arrows(oe)
last = arr[-1] if arr else -1
for t in ("o' c = o c", "ov' u = ov u"):
    occ = [m.start() for m in re.finditer(re.escape(t), oe)]
    report(f'observed_oracles_eq: "{t}" occurs exactly once, after the last top-level arrow (a conclusion, never a premise)',
           len(occ) == 1 and occ[0] > last)
report('observed_oracles_eq: the agreement hypothesis occurs exactly once, before the last top-level arrow (a premise)',
       oe.count(AGQ) == 1 and oe.find(AGQ) < last)
report('observed_oracles_eq: two indices j j\' and both authenticity packages (RealisesArcs, RotorOracleCorrect, VisOracleCorrect at j and at j\')',
       oe.startswith("∀ (j j' : Nat) (R : StoredArcState)") and all(oe.count(s) == 1 for s in (
           'RealisesArcs R blank j →', "RealisesArcs R blank j' →", 'RotorOracleCorrect blank blank_blockAligned j R o →',
           "RotorOracleCorrect blank blank_blockAligned j' R o' →", 'VisOracleCorrect blank blank_blockAligned j R.erase ov →',
           "VisOracleCorrect blank blank_blockAligned j' R.erase ov' →")))
report('observed_oracles_eq: the completion hypothesis of the FIRST exploration only', oe.count(f'{EX}.queue = [] →') == 1 and "exploration R ov' fuel" not in oe)
report('observed_oracles_eq: ONE record R types both oracle pairs (o o\' share one domain, ov ov\' share one domain)',
       oe.count('(R : StoredArcState)') == 1 and f"{OO}" in oe and f"{OVV}" in oe)
report('observed_oracles_eq: no index equality, no symbol-field hypothesis, no label, no oddness',
       not re.search(r"j = j'|j' = j|\.symbols|historyParity|% 2|σ₀", oe))
for n in ('observed_vis_eq', 'observed_rotor_eq', 'observed_symbols_blank_outside', 'observed_visited_eq',
          'observed_rotor_agree_on_E', 'observed_exploration_eq', 'observed_same_completed_E', 'observed_agree_iff'):
    s = PS[n]
    report(f'{n}: no global-oracle-equality premise, no index equality, no label, no oddness',
           not re.search(r"j = j'|j' = j|historyParity|% 2|\bo' = o\b|\bov' = ov\b", s) and
           all(m.start() > (top_arrows(s) or [-1])[-1] for t in ("o' c = o c", "ov' u = ov u") for m in re.finditer(re.escape(t), s))
           if n != 'observed_agree_iff' else not re.search(r"j = j'|j' = j|historyParity|% 2", s))
report('observed_vis_eq: concludes equality of the visitedness oracles on their whole domain',
       PS['observed_vis_eq'].endswith(f"{AGQ} → ∀ (u : {{ u // ¬R.erase.NDom u }}), ov' u = ov u"))
report('observed_rotor_eq: both rotor-correctness premises, concludes equality of the rotor oracles on their whole domain',
       PS['observed_rotor_eq'] == f"{B2} {AGQ} → ∀ (c : {{ c // ¬R.Material c }}), o' c = o c")
report('observed_rotor_agree_on_E: arbitrary inputs (no authenticity), the rotor answers agree at the cells of E outside the material',
       PS['observed_rotor_agree_on_E'] == (f"∀ (R : StoredArcState) {OO} {OVV} (fuel : Nat), {EX}.queue = [] → {AGQ} → "
                                          f"∀ (x : Cell), x ∈ {EX}.positives → ∀ (h : ¬R.Material x), o' ⟨x, h⟩ = o ⟨x, h⟩"))
report('observed_symbols_blank_outside: outside E both actual symbol fields are blank; no rotor-correctness premise',
       PS['observed_symbols_blank_outside'].endswith(f"∀ (x : Cell), ¬x ∈ {EX}.positives → (W blank (returnTime blank ⋯ j)).symbols x = blank x ∧ (W blank (returnTime blank ⋯ j')).symbols x = blank x")
       and 'RotorOracleCorrect' not in PS['observed_symbols_blank_outside'])
report('observed_visited_eq: both actual visited sets are exactly E',
       PS['observed_visited_eq'].endswith(f"(∀ (x : Cell), (W blank (returnTime blank ⋯ j')).visited x = true ↔ x ∈ {EX}.positives) ∧ ∀ (x : Cell), (W blank (returnTime blank ⋯ j)).visited x = true ↔ x ∈ {EX}.positives"))
report('observed_exploration_eq: arbitrary inputs, the same exploration from agreement on the combined transcript',
       PS['observed_exploration_eq'] == f"∀ (R : StoredArcState) {O} {OV} (o' : {BO}) (ov' : {BOV}) (fuel : Nat), {AGQ} → exploration R ov' fuel = exploration R ov fuel")
report('agreesWith_of_oracles_eq (the converse, arbitrary inputs): the equalities are hypotheses, the agreement the conclusion',
       PS['agreesWith_of_oracles_eq'] == (f"∀ (R : StoredArcState) {OO} {OVV} (fuel : Nat), (∀ (u : {{ u // ¬R.erase.NDom u }}), ov' u = ov u) → "
                                         f"(∀ (c : {{ c // ¬R.Material c }}), o' c = o c) → ∀ (q : Query), q ∈ {OBS}.transcript → Query.AgreesWith R o' ov' q"))
report('observed_agree_iff: the characterisation "agreement on the transcript ↔ equality of both oracle functions"',
       PS['observed_agree_iff'] == f"{B2} ({AGQ} ↔ {CONCL})")
pos = [mods['ObservationCorrectness'].find(f'theorem {n} ') for n in ('observed_exploration_eq', 'observed_visited_eq', 'observed_vis_eq',
       'observed_rotor_agree_on_E', 'observed_symbols_blank_outside', 'observed_rotor_eq', 'observed_oracles_eq')]
report(f'the item-3 steps are separately named theorems in the commission\'s order (source positions {pos})', all(p > 0 for p in pos) and pos == sorted(pos))
# ---------------------------------------------------------------------------------------------------------------
print('(f) the quantifiers of the two determination properties, and their equivalence')
dA = body('DeterminedByData', 'def'); dB = body('DeterminedByFiniteObservations', 'def')
EA = ("def DeterminedByData : Prop := ∀ (j₁ j₂ : Nat) (R : StoredArcState) (o₁ o₂ : {c : Cell // ¬ R.Material c} → Rotor) "
      "(ov₁ ov₂ : {u : Cell // ¬ R.erase.NDom u} → Bool) (e : LatticeHalfEdge), j₁ % 2 = 1 → j₂ % 2 = 1 → "
      "RealisesArcs R blank j₁ → RotorOracleCorrect blank blank_blockAligned j₁ R o₁ → VisOracleCorrect blank blank_blockAligned j₁ R.erase ov₁ → "
      "RealisesArcs R blank j₂ → RotorOracleCorrect blank blank_blockAligned j₂ R o₂ → VisOracleCorrect blank blank_blockAligned j₂ R.erase ov₂ → "
      "(∀ c, o₁ c = o₂ c) → (∀ u, ov₁ u = ov₂ u) → historyParity blank blank_blockAligned j₁ e = historyParity blank blank_blockAligned j₂ e")
EB = ("def DeterminedByFiniteObservations : Prop := ∀ (j₁ : Nat) (R : StoredArcState) (o₁ : {c : Cell // ¬ R.Material c} → Rotor) "
      "(ov₁ : {u : Cell // ¬ R.erase.NDom u} → Bool) (e : LatticeHalfEdge), j₁ % 2 = 1 → RealisesArcs R blank j₁ → "
      "RotorOracleCorrect blank blank_blockAligned j₁ R o₁ → VisOracleCorrect blank blank_blockAligned j₁ R.erase ov₁ → "
      "∃ Q : List Query, (∀ q ∈ Q, q.Lawful R ∧ q.AgreesWith R o₁ ov₁) ∧ ∀ (j₂ : Nat) (o₂ : {c : Cell // ¬ R.Material c} → Rotor) "
      "(ov₂ : {u : Cell // ¬ R.erase.NDom u} → Bool), j₂ % 2 = 1 → RealisesArcs R blank j₂ → RotorOracleCorrect blank blank_blockAligned j₂ R o₂ → "
      "VisOracleCorrect blank blank_blockAligned j₂ R.erase ov₂ → (∀ q ∈ Q, q.AgreesWith R o₂ ov₂) → "
      "historyParity blank blank_blockAligned j₂ e = historyParity blank blank_blockAligned j₁ e")
report('DeterminedByData (a)_R: the source definition, exactly', dA == EA)
report('(a)_R: two independent odd indices j₁ j₂, one record R, one half-edge e', dA.count('(j₁ j₂ : Nat)') == 1 and
       'j₁ % 2 = 1 →' in dA and 'j₂ % 2 = 1 →' in dA and dA.count('(R : StoredArcState)') == 1 and dA.count('(e : LatticeHalfEdge)') == 1
       and not re.search(r'j₁ = j₂|j₂ = j₁', dA))
report('(a)_R: the hypotheses are equality of the WHOLE oracle functions; the conclusion is equality of the labels',
       '(∀ c, o₁ c = o₂ c) → (∀ u, ov₁ u = ov₂ u) →' in dA and dA.endswith('historyParity blank blank_blockAligned j₁ e = historyParity blank blank_blockAligned j₂ e'))
report('DeterminedByFiniteObservations (b)_R: the source definition, exactly', dB == EB)
report('(b)_R: ∃ Q : List Query, lawful and carrying S₁\'s answers', '∃ Q : List Query, (∀ q ∈ Q, q.Lawful R ∧ q.AgreesWith R o₁ ov₁) ∧' in dB)
report('(b)_R: the inner ∀ (j₂ : Nat) (o₂ …) (ov₂ …), independent of j₁, with agreement on Q only',
       '∀ (j₂ : Nat) (o₂ : {c : Cell // ¬ R.Material c} → Rotor) (ov₂ : {u : Cell // ¬ R.erase.NDom u} → Bool),' in dB and
       '(∀ q ∈ Q, q.AgreesWith R o₂ ov₂) →' in dB and not re.search(r'j₁ = j₂|j₂ = j₁', dB))
report('(b)_R: agreement on the finite transcript is NOT replaced by equality of whole functions',
       not re.search(r'o₁ c = o₂ c|ov₁ u = ov₂ u|o₂ c = o₁ c|ov₂ u = ov₁ u|o₁ = o₂|ov₁ = ov₂|o₂ = o₁|ov₂ = ov₁', dB))
pr = norm(strip((EV/'determination_properties_print.txt').read_text(encoding='utf-8')))
pa = pr.split('def DeterminedByFiniteObservations : Prop :=')[0]; pb = pr.split('def DeterminedByFiniteObservations : Prop :=')[1] if 'def DeterminedByFiniteObservations : Prop :=' in pr else ''
report('#print DeterminedByData: the elaborated body has the same quantifiers (whole-function equalities as hypotheses)',
       pa.startswith('def DeterminedByData : Prop := ∀ (j₁ j₂ : Nat) (R : StoredArcState)') and
       f"(∀ (c : {{ c // ¬R.Material c }}), o₁ c = o₂ c) → (∀ (u : {{ u // ¬R.erase.NDom u }}), ov₁ u = ov₂ u) → historyParity blank blank_blockAligned j₁ e = historyParity blank blank_blockAligned j₂ e" in pa)
report('#print DeterminedByFiniteObservations: ∃ Q, lawful and carrying S₁\'s answers, the inner quantifier, agreement on Q only',
       pb.startswith(' ∀ (j₁ : Nat) (R : StoredArcState)') and
       '∃ Q, (∀ (q : Query), q ∈ Q → Query.Lawful R q ∧ Query.AgreesWith R o₁ ov₁ q) ∧ ∀ (j₂ : Nat)' in pb and
       '(∀ (q : Query), q ∈ Q → Query.AgreesWith R o₂ ov₂ q) → historyParity blank blank_blockAligned j₂ e = historyParity blank blank_blockAligned j₁ e' in pb and
       not re.search(r'o₁ c = o₂ c|ov₁ u = ov₂ u', pb))
report('determination_equiv: "DeterminedByData ↔ DeterminedByFiniteObservations", exactly', PS.get('determination_equiv') == 'DeterminedByData ↔ DeterminedByFiniteObservations')
report('determinedByData_imp_finite and finite_imp_determinedByData, exactly',
       PS.get('determinedByData_imp_finite') == 'DeterminedByData → DeterminedByFiniteObservations' and
       PS.get('finite_imp_determinedByData') == 'DeterminedByFiniteObservations → DeterminedByData')
report('DeterminationEquivalence defines only the two propositions (no rule, no label computation)',
       re.findall(r'(?m)^(?:noncomputable )?(?:def|abbrev|structure|inductive|instance) (\S+)', mods['DeterminationEquivalence']) == ['DeterminedByData', 'DeterminedByFiniteObservations'])
# ---------------------------------------------------------------------------------------------------------------
print('(g) the bound, sufficient fuel, stability and the zero return')
exact_g = {
    'observation_transcript_le': f"{GEN} ∀ (fuel : Nat) (L : List Cell), {PRES} → {OBS}.transcript.length ≤ 1 + 5 * L.length",
    'observation_transcript_bound_distinct': f"{GEN} ∀ (fuel : Nat), ∃ L, L.Nodup ∧ {PRES} ∧ {OBS}.transcript.length ≤ 1 + 5 * L.length",
    'observation_lookups_le': (f"∀ (σ₀ : SymbolField) (hb : BlockAligned σ₀) (i : Nat) (R : StoredArcState) {OV}, {AUTH} "
                               f"∀ (fuel : Nat) (L : List Cell), {PRES} → {EX}.lookups ≤ 1 + 4 * L.length"),
    'observation_rotors_length_le': f"{GEN} ∀ (fuel : Nat) (L : List Cell), {PRES} → {OBS}.rotors.length ≤ L.length",
    'observation_accounting': (f"{GEN} ∀ (fuel : Nat) (L : List Cell), {PRES} → {EX}.externalQuestions ≤ {EX}.lookups ∧ "
                               f"{EX}.lookups ≤ 1 + 4 * L.length ∧ {OBS}.rotorQuestions.length ≤ {OBS}.rotors.length ∧ "
                               f"{OBS}.rotors.length ≤ L.length ∧ {OBS}.transcript.length = {EX}.externalQuestions + {OBS}.rotorQuestions.length ∧ "
                               f"{OBS}.transcript.length ≤ 1 + 5 * L.length"),
    'observation_complete_of_fuel': f"{GEN} ∀ (L : List Cell), {PRES} → ∀ (fuel : Nat), 1 + 4 * L.length ≤ fuel → {OBS}.IsComplete",
    'observation_terminates': f"{GEN} ∃ fuel, {OBS}.IsComplete",
    'observation_eventually_constant': f"{GEN} ∃ n, (observation R o ov n).IsComplete ∧ ∀ (m : Nat), n ≤ m → observation R o ov m = observation R o ov n",
    'observation_zero_return': f"{GEN} returnTime σ₀ ⋯ i = 0 → ∀ (fuel : Nat), 1 ≤ fuel → observation R o ov fuel = Observation.completed {EX} [] []",
    'observation_stable': f"∀ (R : StoredArcState) {O} {OV} (n : Nat), (exploration R ov n).queue = [] → ∀ (m : Nat), n ≤ m → observation R o ov m = observation R o ov n",
    'observation_transcript_stable': (f"∀ (R : StoredArcState) {O} {OV} (n : Nat), (exploration R ov n).queue = [] → ∀ (m : Nat), n ≤ m → "
                                      "(observation R o ov m).transcript = (observation R o ov n).transcript"),
    'observation_complete_eq': (f"∀ (R : StoredArcState) {O} {OV} (n m : Nat), (exploration R ov n).queue = [] → (exploration R ov m).queue = [] → "
                                "observation R o ov m = observation R o ov n"),
    'exploration_positives_le': (f"∀ (σ₀ : SymbolField) (hb : BlockAligned σ₀) (i : Nat) (R : StoredArcState) {OV}, {AUTH} "
                                 f"∀ (fuel : Nat) (L : List Cell), {PRES} → {EX}.positives.length ≤ L.length"),
}
for n, e in exact_g.items():
    report(f'{n}: exactly as stated in the report', PS.get(n) == e)
for n in ('observation_transcript_le', 'observation_transcript_bound_distinct', 'observation_lookups_le', 'observation_accounting',
          'observation_complete_of_fuel', 'observation_terminates', 'observation_eventually_constant', 'observation_zero_return'):
    report(f'{n}: no rotor-correctness, oddness or parity hypothesis', not re.search(r'RotorOracleCorrect|% 2|historyParity', PS[n]))
report('the sufficient fuel is a witness inside the proofs, never an argument of the observer: observation has no fuel bound or budget input',
       PS['observation'].count('Nat') == 1)
# ---------------------------------------------------------------------------------------------------------------
print('(h) the derivations, read in the proof sources')
pd = proof('observation_det')
report('observation_det: equal explorations (exploration_det, through observation_agree_vis) are derived BEFORE the rotor samples are '
       'compared (rotorSample_det, through observation_agree_rotor on the same E)',
       all(t in pd for t in ('exploration_det', 'observation_agree_vis', 'rotorSample_det', 'observation_agree_rotor', 'observation_of_complete', 'observation_of_pending'))
       and pd.find('exploration_det') < pd.find('rotorSample_det') and pd.find('observation_agree_vis') < pd.find('observation_agree_rotor'))
derivs = [
    ('observed_exploration_eq', 'footprint determinism', ['exploration_det', 'observation_agree_vis']),
    ('observed_visited_eq', 'the reviewed frontier theorem and completeness', ['frontier_complete_blank', 'exploration_complete_of blank blank_blockAligned j R ov hR hov fuel hc']),
    ('observed_vis_eq', 'both oracles are the characteristic function of E', ['observed_visited_eq', "hov' u", 'hov u']),
    ('observed_rotor_agree_on_E', 'the rotor question at a cell of E is in the transcript', ['mem_rotorSample_snd', 'observation_transcript_of_complete']),
    ('observed_symbols_blank_outside', 'unvisited cells keep the blank start symbol', ['unvisited_symbols_start blank', 'observed_visited_eq']),
    ('observed_rotor_eq', 'on E by step 4, outside E by the correctness premises and step 5', ['observed_rotor_agree_on_E', 'observed_symbols_blank_outside', "ho' c", 'ho c']),
    ('observed_oracles_eq', 'the package', ['observed_vis_eq', 'observed_rotor_eq']),
    ('agreesWith_of_oracles_eq', 'the recorded answers are those of the recording pair', ['observation_transcript_agrees', 'Query.agreesWith_of_eq']),
    ('observation_terminates', 'sufficient fuel from the reviewed termination', ['exploration_terminates']),
    ('observation_eventually_constant', 'termination and stability', ['exploration_terminates', 'observation_stable']),
    ('observation_stable', 'the reviewed stability', ['exploration_stable']),
    ('observation_complete_eq', 'stability through the maximum', ['observation_stable', 'Nat.le_max_right', 'Nat.le_max_left']),
    ('observation_zero_return', 'the reviewed zero return; the empty sample', ['exploration_zero_return', 'rotorSample_nil']),
    ('observation_transcript_le', 'the reviewed exploration bound and the rotor-sampling bound', ['exploration_externalQuestions_le', 'observation_lookups_le', 'observation_rotorQuestions_le', 'exploration_positives_le']),
    ('observation_lookups_le', 'the reviewed exploration bound', ['exploration_lookups_le']),
    ('exploration_positives_le', 'E inside the presentation, duplicate-free', ['exploration_sound', 'exploration_positives_nodup', 'length_le_of_subset']),
    ('rotorLookupQ_snd', 'the questions are those of the reviewed lookupTileQ', ['lookupTileQ_material', 'lookupTileQ_oracle']),
    ('rotorLookupQ_length', 'through lookupTileQ', ['rotorLookupQ_snd', 'lookupTileQ_length']),
    ('rotorLookupQ_fst', 'the existing branch equations of the T_i rotor lookup', ['rotorLookup_material', 'rotorLookup_oracle']),
    ('observation_transcript_lawful', 'the reviewed lawfulness through the bridge', ['exploration_transcript_lawful', 'VisQuestion.toQuery_lawful']),
    ('observation_visCells_nodup', 'the reviewed duplicate-freedom of the asked cells', ['exploration_transcript_cells_nodup']),
    ('observation_rotorCells_nodup', 'E duplicate-free; the asked rotor cells are E outside the material', ['exploration_positives_nodup', 'rotorSample_rotorCells']),
    ('determinedByData_imp_finite', 'a completed observer transcript and the full-oracle theorem', ['exploration_terminates', 'observation_transcript_lawful', 'agreesWith_of_oracles_eq', 'observed_oracles_eq']),
    ('finite_imp_determinedByData', 'equal functions agree on every finite list', ['Query.agreesWith_of_eq']),
    ('determination_equiv', 'the two implications', ['determinedByData_imp_finite', 'finite_imp_determinedByData']),
]
for n, label, toks in derivs:
    b = proof(n)
    report(f'{n}: {label}: {toks}', all(t in b for t in toks))
# ---------------------------------------------------------------------------------------------------------------
print('(i) scope sentences; no evaluator, excluded name or placeholder')
h1 = norm(mods['Observation'].split('-/', 1)[0])
for t in ['has exactly four operational inputs', 'a public fuel used solely to totalise the reviewed exploration',
          'No start field, return index, semantic presentation, bounding box, certificate, correctness proof, parity answer or history-dependent budget enters it',
          'first runs the UNCHANGED `exploration R ov fuel`', 'asks no rotor question', "in E's own order",
          'The finite rotor sampling needs no budget', 'The existing `Query` type is reused unchanged',
          'the two sampling domains are derived equal, never assumed', 'Blankness appears only in the correctness theorems',
          'no oracle answer is replaced by a blank inference in the observer', 'This is a mathematical operational model: it does not resolve U1']:
    report(f'Observation header: "{t}"', t in h1)
h2 = norm(mods['ObservationCorrectness'].split('-/', 1)[0])
for t in ['never inputs of the observer', 'the ONLY place where blankness enters', 'The full-oracle conclusion is restricted to the blank trajectory',
          'the blankness argument does not extend to arbitrary different starts', 'completion is not an authenticity test',
          'no oddness hypothesis is used', 'Not assumed: equality of the global oracle functions, of the full symbol fields, of the return indices or of the crossing labels']:
    report(f'ObservationCorrectness header: "{t}"', t in h2)
h3 = norm(mods['DeterminationEquivalence'].split('-/', 1)[0])
for t in ['It is an equivalence of PROPERTIES. It proves neither property, does not establish that Λ is a singleton, and computes no parity label',
          'The vacuity warning of §4.3 applies', 'that injectivity is not established here', 'is a HYPOTHESIS of the comparison of situations',
          'The observer never decides equality of records', 'No blank-walk replay, M2 interpretation, candidate enumeration, C2 comparison or achievement (c) occurs',
          'The pointwise classical domain decisions that remain in the mathematical operational model are exactly `R.erase.NDom u` inside `visitedLookupQ` and `R.Material x` inside `rotorLookupQ`',
          'U1, an executable representation of the record with decidable membership, is unresolved']:
    report(f'DeterminationEquivalence header: "{t}"', t in h3)
report('no proof placeholder or unsafe construct in the new modules (the verifier\'s own word list)',
       not re.search(r'\b(sorry|admit|axiom|native_decide|unsafe|implemented_by)\b', src))
report('no #eval, no example, no if_pos / if_neg, no simp, no unfold in the new modules',
       not re.search(r'#eval|^example\b|\bif_pos\b|\bif_neg\b|\bsimp\b|\bunfold\b', src, re.M))
report('no excluded name: visited2, ForcedVisited, visTable, traceDX, ParityRequest, blankLabelSet',
       not re.search(r'visited2|ForcedVisited|visTable|traceDX|ParityRequest|blankLabelSet', src))
report('no classical choice of an answer in the code: no Classical.choice, choose, Classical.some or epsilon',
       not re.search(r'Classical\.choice|\bchoose\b|Classical\.some|Classical\.epsilon', src))
ocl = [(m, l) for m, t in mods.items() for l in t.splitlines() if l.startswith('open Classical')]
report(f'open Classical only as "open Classical in", four times, all in Observation (one definition, three filter statements): {ocl}',
       ocl == [('Observation', 'open Classical in')] * 4 and
       re.search(r'open Classical in\n/-- \*\*The instrumented T_i rotor lookup\.\*\*.*?-/\nnoncomputable def rotorLookupQ', mods['Observation'], re.S) is not None
       and all(re.search(r'open Classical in\n/--.*?-/\ntheorem ' + n + r' ', mods['Observation'], re.S) for n in
               ('rotorSample_snd_cells', 'rotorSample_rotorCells', 'observation_rotorQuestions_cells')))
imports = re.findall(r'(?m)^import (\S+)$', src)
report(f'imports: {imports} (reviewed modules and the new ones only; never All, BoundedLabels, SemanticState or an adapter)',
       imports == ['TurmiteLean.Parity.ExplorationInvariants', 'TurmiteLean.Parity.TracingQueries', 'TurmiteLean.Parity.Observation',
                   'TurmiteLean.Parity.ExplorationCorrectness', 'TurmiteLean.Parity.ObservationCorrectness'])
counts = {m: len(re.findall(r'(?m)^(?:noncomputable )?(?:theorem|def|inductive|structure) ', t)) for m, t in mods.items()}
print('declarations per module:', counts, 'total', sum(counts.values()))
print(f'tally: {npass} PASS, {nfail} FAIL')
print('ALL CORRESPONDENCE CHECKS PASSED' if ok else 'SOME CORRESPONDENCE CHECK FAILED')
sys.exit(0 if ok else 1)
