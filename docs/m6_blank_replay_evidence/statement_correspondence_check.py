"""Correspondence checks of the m6-blank-replay statements (reads repository files only).

This mechanical check SUPPLEMENTS, and does not replace, the reading of the theorem statements and proofs in
docs/m6_blank_replay_report.md: it confirms that the printed statements of the verifier run, the kernel dependency
audit and the sources say what the report says they say. It ends with sys.exit(0 if ok else 1): a failed check gives
a nonzero exit status.

All paths are relative to ONE root, the environment variable CORRESPONDENCE_ROOT (default: the repository), so the
negative controls can run this same script on scratch copies of the data.

Data: the printed statements docs/m6_blank_replay_evidence/theorem_statements.txt and the kernel dependency audit
docs/m6_blank_replay_evidence/kernel_axiom_audit.txt of the verifier run; the prior evidence's
docs/m6_c2_criterion_evidence/theorem_statements.txt and kernel_axiom_audit.txt (for the reviewed blocks); the five new
modules TurmiteLean/Parity/{BlankReplayState,BlankReplayCorrespondence,BlankReplayCandidates,BlankReplayCoverage,
BlankReplayObservation}.lean; and the report docs/m6_blank_replay_report.md (scope sentences only).

Normalisation of printed statements (PS): whitespace runs become one space; the qualifying prefixes
"TurmiteLean.Parity." and "TurmiteLean." are dropped. The printer elides the proof argument of `returnTime`
(`blank_blockAligned.finiteRotorSupport`) as `⋯`, prints `c.1` as `c.fst`, the value of a `Fin 2` as `↑(…)`, and
`∃ c ∈ X, P` as `∃ c, c ∈ X ∧ P`. A source block is the text of a declaration from its keyword line to the next blank
line (its docstring, which precedes the keyword line, is excluded).

The commission's audit list: (a) operational purity of every operational definition (source blocks, printed
signatures, exact kernel-audit lines); (b) both representatives of crossed physical edges; (c) departure versus
arrival visitedness; (d) the initial axis counter; (e) inspection at the cap; (f) first-exit stopping; (g) derived
odd-return recognition; (h) representative coverage rather than a bound on the original return; (i) the connection to
completed observations; (j) the reviewed blocks byte-identical to the prior evidence's; (k) scope sentences in the
module headers and in the report; (l) no evaluation, no placeholder, imports and declaration counts."""
import os, re, sys
from pathlib import Path
root = Path(os.environ.get('CORRESPONDENCE_ROOT', '/Users/liamwelsh/Claude/turmite-lean'))
modules = ('BlankReplayState', 'BlankReplayCorrespondence', 'BlankReplayCandidates', 'BlankReplayCoverage',
           'BlankReplayObservation')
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
EV = root/'docs/m6_blank_replay_evidence'; PRIOR = root/'docs/m6_c2_criterion_evidence'
RB = raw_blocks(EV/'theorem_statements.txt'); PB = raw_blocks(PRIOR/'theorem_statements.txt')
PS = {k: strip(norm(' '.join([re.match(r'^@?TurmiteLean\.Parity\.\S+ :(.*)$', v[0]).group(1)] + v[1:])))
      for k, v in RB.items()}
def audit(path):
    out = {}
    for l in path.read_text(encoding='utf-8').splitlines():
        m = re.match(r"^'(TurmiteLean\.Parity\.\S+)' (.*)$", l)
        assert m, l
        out[m.group(1)[len('TurmiteLean.Parity.'):]] = m.group(2)
    return out
KA = audit(EV/'kernel_axiom_audit.txt'); KP = audit(PRIOR/'kernel_axiom_audit.txt')
def block(name, kw):
    m = re.search(r'(?m)^(?:@\[[^\]]*\] )?' + kw + r' ' + re.escape(name) + r'(?=[\s(\[{:])', src)
    assert m, (kw, name)
    rest = src[m.start():]
    e = re.search(r'\n\n', rest)
    return rest[:e.start()] if e else rest
def proof(name):
    b = norm(block(name, 'theorem'))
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
def split_binder(s):
    assert s.startswith('∀ '), s[:80]
    depth = 0
    for i, ch in enumerate(s):
        if ch in '([{⟨': depth += 1
        elif ch in ')]}⟩': depth -= 1
        elif depth == 0 and s.startswith(', ', i):
            return s[:i], s[i + 2:]
    raise ValueError(s[:80])
def premises_conclusion(s):
    """After the leading binder, the premises are the top-level arrow segments before the first segment that is itself
    an unparenthesised ∀ / ∃ / ¬∀ (or before the last segment); the rest is the conclusion."""
    binder, rest = split_binder(s)
    parts = top_split(rest)
    k = next((n for n, p in enumerate(parts) if p.startswith(('∀ ', '∃ ', '¬∀ '))), len(parts) - 1)
    return binder, parts[:k], ' → '.join(parts[k:])
FREE = 'does not depend on any axioms'; PROP = 'depends on axioms: [propext]'
FORB = re.compile(r'returnTime|lapIter|lapSymbols|visitedIter|historyParity|Certificate|certificate|Classical|choose|choice|'
                  r'noncomputable|OnGamma|OnCompanion|CurveConnected|StoredArcState|RealisesArcs|OracleCorrect|rotorLookup|'
                  r'visitedLookup|exploration|observation|\bW\b|\bstep\b|\brun\b|returnIndex|budget')
ALLOW = {'List', 'Cell', 'Nat', 'Side', 'LatticeHalfEdge', 'Symbol', 'Fin', 'Bool', 'Option', 'SymbolField',
         'BlankReplayState', 'BlankReplayRun', 'BlankExitReason', 'Prod', 'Decidable', 'D', 'D₀'}
# ---------------------------------------------------------------------------------------------------------------
print('(a) operational purity: source blocks, printed signatures, exact kernel-audit lines')
OPS = {'blankReplayMemDec': FREE, 'dedupCells': FREE, 'blankReplayInit': PROP, 'BlankReplayState.exitSide': FREE,
       'blankReplayStep': PROP, 'blankReplayParity': FREE, 'blankReplaySymbols': PROP, 'blankReplayVisited': FREE,
       'blankReplayAllVisited': FREE, 'blankReplayAdvance': PROP, 'blankReplayTraj': PROP, 'blankReplayInside': PROP,
       'blankReplayFirstExit': PROP, 'blankReplayInspected': PROP, 'blankReplayIsCandidate': FREE,
       'blankReplayCandidates': PROP, 'blankReplayRunWith': PROP, 'blankReplay': PROP}
for n, exp in OPS.items():
    b = block(n, 'def')
    report(f'{n}: source block ({len(b.splitlines())} lines) contains no forbidden token: {FORB.findall(b)}', not FORB.findall(b))
    sig = PS.get(n, '')
    caps = set(re.findall(r"(?<![\w.'])[A-Z][\w₀-₉']*", sig))
    report(f'{n}: printed signature mentions only the permitted types and no forbidden name: {sig}',
           sig != '' and caps <= ALLOW and not FORB.findall(sig) and not re.search(r'Prop\b|WalkerState|Counters|Rotor\b', sig))
    report(f'{n}: kernel-audit line is exactly "{exp}" (actual: "{KA.get(n)}")', KA.get(n) == exp)
TYPES = [('structure', 'BlankReplayState'), ('structure', 'BlankReplayRun'), ('inductive', 'BlankExitReason')]
for kw, n in TYPES:
    b = block(n, kw)
    report(f'{kw} {n}: source block contains no forbidden token: {FORB.findall(b)}', not FORB.findall(b))
    report(f'{kw} {n}: kernel-audit line "{FREE}"', KA.get(n) == FREE)
fields = re.findall(r'(?m)^  (\w+) : (.*)$', block('BlankReplayState', 'structure'))
report(f'BlankReplayState fields are exactly symbols/visited/parities indexed by the member subtype of D, and cell, heading: {fields}',
       fields == [('symbols', '{x : Cell // x ∈ D} → Symbol'), ('visited', '{x : Cell // x ∈ D} → Bool'),
                  ('parities', '{x : Cell // x ∈ D} → Side → Bool'), ('cell', 'Cell'), ('heading', 'Side')])
report('no field of the state is a function on Cell, LatticeHalfEdge or Nat',
       not any(re.match(r'(Cell|LatticeHalfEdge|Nat)\s*→', t) for _, t in fields))
report('the rows are finite: blankReplayRows_enumeration prints an explicit enumeration of length |D|',
       PS.get('blankReplayRows_enumeration') == '∀ (D : List Cell), ∃ rows, rows.length = D.length ∧ ∀ (y : { x // x ∈ D }), y ∈ rows')
props = [n for n, e in OPS.items() if e == PROP]
print(f'   exceptions to "{FREE}": {len(props)} {props} — each [propext] only')
report('the propext of the operational layer enters only through the Fin 4 numerals: blankReplayStep._proof_1 (the NeZero 4 '
       'instance of the update + 1) and blank (the numeral 0), as for the reviewed step and blank',
       KA.get('blankReplayStep._proof_1') == PROP and KA.get('blank') == PROP and KA.get('step') == PROP
       and KA.get('blankReplayMemDec') == FREE and 'blank y.val' in block('blankReplayInit', 'def')
       and 'st.symbols y + 1' in block('blankReplayStep', 'def'))
# ---------------------------------------------------------------------------------------------------------------
print('(b) both representatives of crossed physical edges')
sb = norm(block('blankReplayStep', 'def'))
par = re.search(r'parities := (.*?) cell := ', sb).group(1)
report(f'blankReplayStep parities field toggles exactly the departure entry and the arrival entry (neighbour, opposite): {par}',
       par == 'fun y d => if (y.val = st.cell ∧ d = st.exitSide h) ∨ (y.val = neighbour st.cell (st.exitSide h) ∧ '
              'd = (st.exitSide h).opposite) then !(st.parities y d) else st.parities y d')
report('blankReplayParity_cross: the decoder agrees on both representatives p and cross p of a consistent state',
       PS.get('blankReplayParity_cross') == '∀ {D : List Cell} (st : BlankReplayState D), st.Consistent → ∀ (p : LatticeHalfEdge), '
                                            'blankReplayParity st (cross p) = blankReplayParity st p')
report('blankReplayStep_representatives_distinct: no entry satisfies both toggle conditions (no double toggle)',
       PS.get('blankReplayStep_representatives_distinct') ==
       '∀ {D : List Cell} (st : BlankReplayState D) (h : st.cell ∈ D) (y : { x // x ∈ D }) (d : Side), ¬((y.val = st.cell ∧ '
       'd = st.exitSide h) ∧ y.val = neighbour st.cell (st.exitSide h) ∧ d = (st.exitSide h).opposite)')
report('the consistency invariant compares the two representatives of an edge with both endpoints in D',
       norm(block('BlankReplayState.Consistent', 'def')).endswith(
           '∀ (y : {x : Cell // x ∈ D}) (d : Side) (hz : neighbour y.val d ∈ D), st.parities ⟨neighbour y.val d, hz⟩ d.opposite = st.parities y d'))
report('blankReplayStep_consistent and blankReplayTraj_consistent: the invariant holds along the replay',
       PS.get('blankReplayStep_consistent') == '∀ {D : List Cell} (st : BlankReplayState D) (h : st.cell ∈ D), st.Consistent → (blankReplayStep st h).Consistent'
       and PS.get('blankReplayTraj_consistent') == '∀ (D : List Cell) (t : Nat), (blankReplayTraj D t).Consistent')
report('decoded: the crossed edge flips at both representatives and every other half-edge keeps its parity',
       PS.get('blankReplayStep_parity_departure', '').endswith('blankReplayParity (blankReplayStep st h) { cell := st.cell, side := st.exitSide h } = !blankReplayParity st { cell := st.cell, side := st.exitSide h }')
       and PS.get('blankReplayStep_parity_arrival', '').endswith('st.Consistent → blankReplayParity (blankReplayStep st h) (cross { cell := st.cell, side := st.exitSide h }) = !blankReplayParity st (cross { cell := st.cell, side := st.exitSide h })')
       and PS.get('blankReplayStep_parity_other', '').endswith('p ≠ { cell := st.cell, side := st.exitSide h } → p ≠ cross { cell := st.cell, side := st.exitSide h } → blankReplayParity (blankReplayStep st h) p = blankReplayParity st p'))
dec = norm(block('blankReplayParity', 'def'))
report('the decoder reads the row of p.cell, else the row of (cross p).cell, else false',
       dec.endswith(':= if h : p.cell ∈ D then st.parities ⟨p.cell, h⟩ p.side else if h\' : (cross p).cell ∈ D then '
                    'st.parities ⟨(cross p).cell, h\'⟩ (cross p).side else false'))
# ---------------------------------------------------------------------------------------------------------------
print('(c) departure versus arrival visitedness')
vis = re.search(r'visited := (.*?) parities := ', sb).group(1)
report(f'blankReplayStep visited field is keyed on st.cell only (no neighbour): {vis}',
       vis == 'fun y => st.visited y || decide (y.val = st.cell)' and 'neighbour' not in vis)
report('blankReplayStep_represents is stated against the genuine step w',
       PS.get('blankReplayStep_represents') == '∀ {D : List Cell} (st : BlankReplayState D) (w : WalkerState) (h : st.cell ∈ D), '
                                               'BlankReplayRepresents st w → BlankReplayRepresents (blankReplayStep st h) (step w)')
report('the departure row becomes visited; every other row (the arrival row included) keeps its flag',
       PS.get('blankReplayStep_visited_departure', '').endswith('(blankReplayStep st h).visited ⟨st.cell, h⟩ = true')
       and PS.get('blankReplayStep_visited_other', '').endswith('y.val ≠ st.cell → (blankReplayStep st h).visited y = st.visited y'))
rep = norm(block('BlankReplayRepresents', 'def'))
report('the correspondence relation: same cell and heading, and on every row of D the symbol, the visited flag and the counter parity of each half-edge',
       rep.endswith(':= w.cell = st.cell ∧ w.heading = st.heading ∧ (∀ y : {x : Cell // x ∈ D}, w.symbols y.val = st.symbols y) ∧ '
                    '(∀ y : {x : Cell // x ∈ D}, w.visited y.val = st.visited y) ∧ ∀ (y : {x : Cell // x ∈ D}) (d : Side), '
                    'w.counters ⟨y.val, d⟩ % 2 = (st.parities y d).toNat'))
# ---------------------------------------------------------------------------------------------------------------
print('(d) the initial axis counter')
ib = norm(block('blankReplayInit', 'def'))
report(f'blankReplayInit: blank symbols, nothing visited, constant false parities, origin, north: {ib}',
       ib.endswith('where symbols := fun y => blank y.val visited := fun _ => false parities := fun _ _ => false cell := (0, 0) heading := .north'))
report('blankReplayInit_axis and blankReplayInit_parity: the initial axis edge, and every half-edge, decode to false',
       PS.get('blankReplayInit_axis') == '∀ (D : List Cell), blankReplayParity (blankReplayInit D) axisEdge = false'
       and PS.get('blankReplayInit_parity') == '∀ (D : List Cell) (p : LatticeHalfEdge), blankReplayParity (blankReplayInit D) p = false')
report('blankReplayInit_not_candidate: time zero is never a candidate',
       PS.get('blankReplayInit_not_candidate') == '∀ (D : List Cell), blankReplayIsCandidate D (blankReplayInit D) = false'
       and PS.get('blankReplayCandidates_time_pos') == '∀ (D : List Cell) (n t : Nat) (st : BlankReplayState D), (t, st) ∈ blankReplayCandidates D n → 0 < t')
report('blankReplayInit_represents: the initial state represents W blank 0',
       PS.get('blankReplayInit_represents') == '∀ (D : List Cell), BlankReplayRepresents (blankReplayInit D) (W blank 0)')
# ---------------------------------------------------------------------------------------------------------------
print('(e) inspection at the cap')
report('blankReplayRun_capReached prints inspected = B + 1 (time B inspected) and reason capReached',
       PS.get('blankReplayRun_capReached') ==
       '∀ (D : List Cell) (B : Nat), blankReplayFirstExit D (B + 1) = none → (blankReplayRunWith D B).time = B ∧ '
       '(blankReplayRunWith D B).inspected = B + 1 ∧ (blankReplayRunWith D B).reason = BlankExitReason.capReached ∧ '
       '(blankReplayRunWith D B).state = blankReplayTraj D B ∧ (blankReplayRunWith D B).candidates = blankReplayCandidates D (B + 1) ∧ '
       '(blankReplayTraj D B).cell ∈ D')
report('blankReplayRun_exit_at_cap prints inspected = B with leftDomain',
       PS.get('blankReplayRun_exit_at_cap') ==
       '∀ (D : List Cell) (B : Nat), blankReplayFirstExit D (B + 1) = some B → (blankReplayRunWith D B).reason = '
       'BlankExitReason.leftDomain ∧ (blankReplayRunWith D B).inspected = B ∧ (blankReplayRunWith D B).time = B')
report('the inspected times, precisely: t is inspected iff t ≤ B and the genuine head is in D at every s ≤ t',
       PS.get('blankReplayInspected_iff') == '∀ (D : List Cell) (B t : Nat), t < blankReplayInspected D B ↔ t ≤ B ∧ ∀ (s : Nat), s ≤ t → (W blank s).cell ∈ D'
       and PS.get('blankReplayRun_inspected_iff') == '∀ (D : List Cell) (B t : Nat), t < (blankReplayRunWith D B).inspected ↔ t ≤ B ∧ ∀ (s : Nat), s ≤ t → (W blank s).cell ∈ D')
report('blankReplayRun_candidates_cap: at the cap the state at B is a candidate exactly when it passes the test',
       PS.get('blankReplayRun_candidates_cap', '').endswith(
           '∀ (st : BlankReplayState D), (B, st) ∈ (blankReplayRunWith D B).candidates ↔ blankReplayIsCandidate D (blankReplayTraj D B) = true ∧ st = blankReplayTraj D B'))
rw = norm(block('blankReplayRunWith', 'def')); ins = norm(block('blankReplayInspected', 'def'))
report('the search runs over the B + 1 times 0, …, B and the candidates are those of the inspected prefix',
       ins.endswith(':= (blankReplayFirstExit D (B + 1)).getD (B + 1)')
       and 'inspected := blankReplayInspected D B' in rw and 'candidates := blankReplayCandidates D (blankReplayInspected D B)' in rw)
# ---------------------------------------------------------------------------------------------------------------
print('(f) first-exit stopping')
report('blankReplayFirstExit_some_iff_W prints (W blank e).cell ∉ D and ∀ s, s < e → (W blank s).cell ∈ D',
       PS.get('blankReplayFirstExit_some_iff_W') == '∀ (D : List Cell) (n e : Nat), blankReplayFirstExit D n = some e ↔ e < n ∧ '
                                                    '¬(W blank e).cell ∈ D ∧ ∀ (s : Nat), s < e → (W blank s).cell ∈ D')
report('blankReplayFirstExit_none_iff_W', PS.get('blankReplayFirstExit_none_iff_W') ==
       '∀ (D : List Cell) (n : Nat), blankReplayFirstExit D n = none ↔ ∀ (s : Nat), s < n → (W blank s).cell ∈ D')
report('blankReplayRun_leftDomain: the exit state is retained with its time, reason leftDomain, the exit time not inspected',
       PS.get('blankReplayRun_leftDomain') ==
       '∀ (D : List Cell) (B e : Nat), blankReplayFirstExit D (B + 1) = some e → (blankReplayRunWith D B).time = e ∧ '
       '(blankReplayRunWith D B).inspected = e ∧ (blankReplayRunWith D B).reason = BlankExitReason.leftDomain ∧ '
       '(blankReplayRunWith D B).state = blankReplayTraj D e ∧ (blankReplayRunWith D B).candidates = blankReplayCandidates D e ∧ '
       '¬(blankReplayTraj D e).cell ∈ D')
report('frozen after an exit: no step is taken outside D (blankReplayAdvance retains the state) and the trajectory never changes again',
       norm(block('blankReplayAdvance', 'def')).endswith(':= if h : st.cell ∈ D then blankReplayStep st h else st')
       and PS.get('blankReplayTraj_frozen') == '∀ (D : List Cell) (e : Nat), ¬(blankReplayTraj D e).cell ∈ D → ∀ (k : Nat), blankReplayTraj D (e + k) = blankReplayTraj D e')
fe = norm(block('blankReplayFirstExit', 'def'))
report(f'the first-exit search inspects only head membership (blankReplayInside), never a symbol: {fe}',
       'blankReplayInside' in fe and 'symbols' not in fe and 'blankReplayInside D t' not in fe
       and norm(block('blankReplayInside', 'def')).endswith(':= decide ((blankReplayTraj D t).cell ∈ D)'))
report('blankReplay_exit_excludes cites departure_excludes_returns; the pending arrival cites pending_arrival_excluded',
       'departure_excludes_returns' in proof('blankReplay_exit_excludes') and 'pending_arrival_excluded' in proof('blankReplay_pending_arrival_excluded'))
report('blankReplay_exit_excludes covers the exit state itself and every later positive return',
       PS.get('blankReplay_exit_excludes') == '∀ (D₀ : List Cell) (e : Nat), blankReplayFirstExit (dedupCells D₀) ((blankReplay D₀).bound + 1) = some e → '
       '∀ (i : Nat), e ≤ returnTime blank ⋯ i → 0 < returnTime blank ⋯ i → ¬∀ (x : Cell), (W blank (returnTime blank ⋯ i)).visited x = true ↔ x ∈ D₀')
report('the pending arrival is not an admissible candidate',
       PS.get('blankReplay_pending_arrival_excluded') == '∀ (D₀ : List Cell) (e : Nat), blankReplayFirstExit (dedupCells D₀) ((blankReplay D₀).bound + 1) = some e → '
       '0 < e → ¬(AtOrigin (W blank e) ∧ ∀ (x : Cell), (W blank e).visited x = true ↔ x ∈ D₀)')
# ---------------------------------------------------------------------------------------------------------------
print('(g) derived odd-return recognition')
b_, prem, concl = premises_conclusion(PS.get('blankReplayCandidate_odd_return', '∀ x, y'))
report(f'blankReplayCandidate_odd_return: binder {b_!r} has no index', b_ == '∀ (D : List Cell) (t : Nat)')
report(f'blankReplayCandidate_odd_return: hypotheses exactly the head prefix and the finite test, no returnTime, no index: {prem}',
       prem == ['(∀ (s : Nat), s < t → (W blank s).cell ∈ D)', 'blankReplayIsCandidate D (blankReplayTraj D t) = true']
       and not any('returnTime' in p for p in prem))
report('blankReplayCandidate_odd_return: the conclusion derives ∃ i, i % 2 = 1 ∧ t = returnTime … i with visited set D',
       concl == '∃ i, i % 2 = 1 ∧ t = returnTime blank ⋯ i ∧ ∀ (x : Cell), (W blank t).visited x = true ↔ x ∈ D')
report('blankReplayCandidate_odd_return cites blank_odd_return_iff_axis', 'blank_odd_return_iff_axis' in proof('blankReplayCandidate_odd_return'))
ic = norm(block('blankReplayIsCandidate', 'def'))
report(f'the finite candidate test mentions axisEdge, (0, 0), north and blankReplayAllVisited and no index: {ic}',
       all(t in ic for t in ['axisEdge', '(0, 0)', 'north', 'blankReplayAllVisited']) and not re.search(r'returnTime|index|\bi\b', ic))
report('blankReplayCandidate_visited_eq: before the exit, every row visited means the full genuine visited set is exactly D',
       PS.get('blankReplayCandidate_visited_eq') == '∀ (D : List Cell) (t : Nat), (∀ (s : Nat), s < t → (W blank s).cell ∈ D) → '
       'blankReplayIsCandidate D (blankReplayTraj D t) = true → ∀ (x : Cell), (W blank t).visited x = true ↔ x ∈ D')
report('raw candidates: exact membership, chronological order, uniqueness by time',
       PS.get('mem_blankReplayCandidates') == '∀ (D : List Cell) (n t : Nat) (st : BlankReplayState D), (t, st) ∈ blankReplayCandidates D n ↔ '
       't < n ∧ blankReplayIsCandidate D (blankReplayTraj D t) = true ∧ st = blankReplayTraj D t'
       and PS.get('blankReplayCandidates_pairwise') == '∀ (D : List Cell) (n : Nat), List.Pairwise (fun a b => a.fst < b.fst) (blankReplayCandidates D n)'
       and PS.get('blankReplayCandidates_unique') == '∀ (D : List Cell) (n t : Nat) (st st\' : BlankReplayState D), (t, st) ∈ blankReplayCandidates D n → '
       '(t, st\') ∈ blankReplayCandidates D n → st = st\'')
report('the empty domain: exit at 0, nothing inspected, no candidate',
       PS.get('blankReplayFirstExit_nil') == '∀ (B : Nat), blankReplayFirstExit [] (B + 1) = some 0'
       and PS.get('blankReplayInspected_nil') == '∀ (B : Nat), blankReplayInspected [] B = 0'
       and PS.get('blankReplayCandidates_nil') == '∀ (n : Nat), blankReplayCandidates [] n = []'
       and PS.get('blankReplayRunWith_nil') == '∀ (B : Nat), (blankReplayRunWith [] B).time = 0 ∧ (blankReplayRunWith [] B).reason = '
       'BlankExitReason.leftDomain ∧ (blankReplayRunWith [] B).candidates = []')
# ---------------------------------------------------------------------------------------------------------------
print('(h) representative coverage rather than a bound on the original return')
b_, prem, concl = premises_conclusion(PS.get('blankReplay_covers', '∀ x, y'))
report(f'blankReplay_covers: binder {b_!r}', b_ == '∀ (D₀ : List Cell) (j : Nat)')
report(f'blankReplay_covers: exactly the hypotheses hj and hD (the presentation), nothing else: {prem}',
       prem == ['j % 2 = 1', '(∀ (x : Cell), (W blank (returnTime blank ⋯ j)).visited x = true ↔ x ∈ D₀)'])
report('blankReplay_covers: no hypothesis bounds the input return (no ≤, <, projectedStateBound in any premise)',
       not any(re.search(r'≤|<|projectedStateBound|\bbound\b', p) for p in prem))
report('blankReplay_covers: the conclusion is a generated candidate at a representative j\' and bounds nothing',
       concl.startswith('∃ c, c ∈ (blankReplay D₀).candidates ∧ ∃ j\', j\' % 2 = 1 ∧ c.fst = returnTime blank ⋯ j\' ∧ ')
       and '(∀ (p : LatticeHalfEdge), historyParity blank blank_blockAligned j\' p = historyParity blank blank_blockAligned j p)' in concl
       and 'blankReplaySymbols c.snd = (W blank (returnTime blank ⋯ j)).symbols' in concl
       and 'blankReplayVisited c.snd = (W blank (returnTime blank ⋯ j)).visited' in concl
       and concl.endswith('∀ (p : LatticeHalfEdge), (blankReplayParity c.snd p).toNat = ↑(historyParity blank blank_blockAligned j p)')
       and not re.search(r'≤|<', concl))
report('blankReplay_covers cites bounded_representative and head_in_domain_upto_return, which cites head_visited_upto_return',
       'bounded_representative' in proof('blankReplay_covers') and 'head_in_domain_upto_return' in proof('blankReplay_covers')
       and 'head_visited_upto_return' in proof('head_in_domain_upto_return'))
report('the head stays in the domain through the representative (head_in_domain_upto_return)',
       PS.get('head_in_domain_upto_return') == '∀ (D : List Cell) (j : Nat), 0 < returnTime blank ⋯ j → (∀ (x : Cell), '
       '(W blank (returnTime blank ⋯ j)).visited x = true ↔ x ∈ D) → ∀ (s : Nat), s ≤ returnTime blank ⋯ j → (W blank s).cell ∈ D')
report('blankReplay_bound and blankReplay_bound_eq print projectedStateBound and m · 2 ^ (7m + 2)',
       PS.get('blankReplay_bound') == '∀ (D₀ : List Cell), (blankReplay D₀).bound = projectedStateBound (dedupCells D₀).length'
       and PS.get('blankReplay_bound_eq') == '∀ (D₀ : List Cell), (blankReplay D₀).bound = (dedupCells D₀).length * 2 ^ (7 * (dedupCells D₀).length + 2)')
report('blankReplay: one input, the domain list', PS.get('blankReplay') == '(D₀ : List Cell) → BlankReplayRun (dedupCells D₀)'
       and norm(block('blankReplay', 'def')).endswith(':= blankReplayRunWith (dedupCells D₀) (projectedStateBound (dedupCells D₀).length)'))
report('blankReplayCandidate_time_le_bound bounds the CANDIDATE time',
       PS.get('blankReplayCandidate_time_le_bound') == '∀ (D₀ : List Cell) (c : Nat × BlankReplayState (dedupCells D₀)), c ∈ (blankReplay D₀).candidates → c.fst ≤ (blankReplay D₀).bound')
illicit = []
for n in RB:
    if n not in PS or not PS[n].startswith('∀ '): continue
    if n in PB: continue
    try:
        _, pr, _ = premises_conclusion(PS[n])
    except ValueError:
        continue
    for p in pr:
        if re.match(r'^\(?returnTime blank (⋯|blank_blockAligned\.finiteRotorSupport) \w+\'? (≤|<) ', p): illicit.append((n, p))
report(f'no new theorem has a premise bounding a return time from above: {illicit}', not illicit)
# ---------------------------------------------------------------------------------------------------------------
print('(i) the connection to completed observations')
b_, prem, concl = premises_conclusion(PS.get('blankReplay_covers_compatible', '∀ x, y'))
report(f'blankReplay_covers_compatible: binder {b_!r}', b_ == '∀ (j : Nat) (R : StoredArcState) (o : { c // ¬R.Material c } → Rotor) '
       '(ov : { u // ¬R.erase.NDom u } → Bool) (fuel : Nat)')
report(f'blankReplay_covers_compatible: realisation and both oracle-correctness properties appear ONLY as hypotheses at j: {prem}',
       prem == ['(exploration R ov fuel).queue = []', 'j % 2 = 1', 'RealisesArcs R blank j', 'RotorOracleCorrect blank blank_blockAligned j R o',
                'VisOracleCorrect blank blank_blockAligned j R.erase ov'])
report('blankReplay_covers_compatible: the domain is (exploration R ov fuel).positives and the three properties are transported to j\'',
       concl.startswith('∃ c, c ∈ (blankReplay (exploration R ov fuel).positives).candidates ∧ ∃ j\', j\' % 2 = 1 ∧ c.fst = returnTime blank ⋯ j\' ∧ '
                        'RealisesArcs R blank j\' ∧ RotorOracleCorrect blank blank_blockAligned j\' R o ∧ VisOracleCorrect blank blank_blockAligned j\' R.erase ov ∧ ')
       and not re.search(r'RealisesArcs R blank j\b(?!\')|OracleCorrect blank blank_blockAligned j\b(?!\')', concl))
pcc = proof('blankReplay_covers_compatible')
report('blankReplay_covers_compatible cites exploration_complete_of, blankReplay_covers and the three reviewed transports',
       all(t in pcc for t in ['exploration_complete_of', 'blankReplay_covers', 'realisesArcs_transport', 'rotorOracleCorrect_transport', 'visOracleCorrect_transport']))
report('soundness over E needs no authenticity hypothesis and claims no compatibility',
       PS.get('blankReplay_candidate_sound', '').startswith('∀ (R : StoredArcState) (ov : { u // ¬R.erase.NDom u } → Bool) (fuel : Nat) (c : Nat × BlankReplayState (dedupCells (exploration R ov fuel).positives)), c ∈ (blankReplay (exploration R ov fuel).positives).candidates → ∃ j, j % 2 = 1 ∧ c.fst = returnTime blank ⋯ j ∧ (∀ (x : Cell), (W blank (returnTime blank ⋯ j)).visited x = true ↔ x ∈ (exploration R ov fuel).positives)')
       and not re.search(r'RealisesArcs|OracleCorrect', PS.get('blankReplay_candidate_sound', 'RealisesArcs')))
report('the presentation of the visited set is the reviewed exploration theorem',
       'exploration_complete_of' in proof('observation_presents_visited')
       and PS.get('observation_presents_visited', '').endswith('(exploration R ov fuel).queue = [] → ∀ (x : Cell), (W blank (returnTime blank ⋯ i)).visited x = true ↔ x ∈ (exploration R ov fuel).positives'))
report('duplicate removal preserves E (E is duplicate-free) and the cap is projectedStateBound |E|',
       PS.get('dedupCells_positives_eq') == '∀ (R : StoredArcState) (ov : { u // ¬R.erase.NDom u } → Bool) (fuel : Nat), dedupCells (exploration R ov fuel).positives = (exploration R ov fuel).positives'
       and PS.get('blankReplay_positives_bound') == '∀ (R : StoredArcState) (ov : { u // ¬R.erase.NDom u } → Bool) (fuel : Nat), (blankReplay (exploration R ov fuel).positives).bound = projectedStateBound (exploration R ov fuel).positives.length'
       and 'exploration_positives_nodup' in proof('dedupCells_positives_eq'))
cg = PS.get('blankReplay_congr', '')
report('order invariance compares decoded contents and candidate times, not table representations',
       'List.map Prod.fst (blankReplay D₀).candidates = List.map Prod.fst (blankReplay D₀\').candidates' in cg
       and 'blankReplaySymbols (blankReplayTraj (dedupCells D₀) t) = blankReplaySymbols (blankReplayTraj (dedupCells D₀\') t)' in cg
       and 'blankReplayVisited (blankReplayTraj (dedupCells D₀) t) = blankReplayVisited (blankReplayTraj (dedupCells D₀\') t)' in cg
       and 'blankReplayParity (blankReplayTraj (dedupCells D₀) t) p = blankReplayParity (blankReplayTraj (dedupCells D₀\') t) p' in cg
       and 'blankReplayTraj (dedupCells D₀) t = blankReplayTraj (dedupCells D₀\') t' not in cg
       and '.state =' not in cg)
types_decl = re.findall(r'(?m)^(structure|inductive|class|abbrev) (\S+)', src)
report(f'no new query, transcript or oracle type: the only new types are {types_decl}',
       sorted(n for _, n in types_decl) == ['BlankExitReason', 'BlankReplayRun', 'BlankReplayState']
       and not re.search(r'(?m)^(?:@\[[^\]]*\] )?def \S*(Query|Transcript|transcript|Observation|observation|Oracle|oracle)', src))
# ---------------------------------------------------------------------------------------------------------------
print('(j) the reviewed blocks are byte-identical to the prior evidence\'s (printed statements and kernel-audit lines)')
reviewed = ['step', 'W', 'blank', 'initial', 'exitSide', 'AtOrigin', 'axisEdge', 'historyParity', 'projectedStateBound',
            'projection_step', 'before_departure', 'counters_zero_before_departure', 'odd_return_iff_axis',
            'blank_odd_return_iff_axis', 'departure_excludes_returns', 'pending_arrival_excluded', 'head_visited_upto_return',
            'bounded_representative', 'realisesArcs_transport', 'rotorOracleCorrect_transport', 'visOracleCorrect_transport',
            'exploration_complete_of', 'observation_state', 'exists_nodup_presentation', 'run_crossConsistent', 'W_succ',
            'W_zero_fields', 'returnTime', 'returnTime_pos_iff', 'origin_visited_returnTime_iff', 'atOrigin_W_returnTime',
            'exploration_positives_nodup', 'neighbour_ne', 'turn', 'rotorOf', 'ProjEq', 'exitSide_congr', 'exploration',
            'observation', 'RealisesArcs', 'RotorOracleCorrect', 'VisOracleCorrect', 'CrossConsistent']
for n in reviewed:
    report(f"the reviewed block {n} is byte-identical to the prior evidence's, kernel-audit line included",
           RB.get(n) is not None and RB.get(n) == PB.get(n) and KA.get(n) is not None and KA.get(n) == KP.get(n))
# ---------------------------------------------------------------------------------------------------------------
print('(k) scope sentences: module headers and the report')
hdr = {m: norm(t.split('-/', 1)[0]) for m, t in mods.items()}
scope = {
  'BlankReplayState': ['No field is a function on `Cell`, `LatticeHalfEdge` or `Nat`: the state retains no symbol field, no visitedness function and no counter function',
                       'They use the public turning rule `turn (rotorOf …)` and the public symbol update `+ 1` on `Fin 4` as constants (the audit\'s reading M2)',
                       'so one physical crossing is never toggled twice',
                       'Nothing here refers to the genuine walker, to a return index or to a record; nothing is evaluated.'],
  'BlankReplayCorrespondence': ['the DEPARTURE cell becomes visited; arriving does not mark',
                                'so after an exit no step is taken and no symbol is read',
                                'time B is inspected exactly when the head is in `D` up to B',
                                'No hypothesis about authenticity, returns or records enters any definition: the operational inputs are the list and the cap only.'],
  'BlankReplayCandidates': ['it is never supplied to, nor searched by, the replay',
                            'This is raw candidate generation. No candidate is compared with any record (no stored record occurs here), no criterion is applied and no compatibility is claimed.'],
  'BlankReplayCoverage': ['The bound is about the REPRESENTATIVE: no hypothesis or conclusion bounds T_j or j',
                          'the pending arrival outside `D₀` is not inspected and is not an admissible candidate',
                          'The audit\'s reading M2 is adopted for this R-specific construction',
                          'This does not change the frozen M6 interface, and it does not assert a class-independent recovery rule.'],
  'BlankReplayObservation': ['is an ADDITIONAL condition that the replay does not test: no criterion is applied here',
                             'The replay asks no external oracle question and reads no stored-record field',
                             'No new query, transcript or oracle type is introduced.',
                             'The indices i, j and j\' are semantic parameters of the statements, never inputs of the replay.'],
}
for m, ts in scope.items():
    for t in ts:
        report(f'{m} header: "{t}"', t in hdr[m])
report('the public wrapper\'s docstring adopts M2 for this construction, keeps the frozen M6 interface and asserts no class-independent rule',
       all(t in norm(src) for t in ['The audit\'s reading M2 is adopted for this construction', 'it does not change the frozen M6 interface and asserts no class-independent recovery rule']))
REP = root/'docs/m6_blank_replay_report.md'
rtext = norm(REP.read_text(encoding='utf-8').replace('**', '')) if REP.exists() else ''
for t in ['M2 was adopted for this construction', 'does not change the frozen M6 interface', 'does not assert a class-independent recovery rule',
          'No trajectory was evaluated', 'C2 has not been operationally applied', 'Neither U1 nor the remaining candidate-geometry part of U2 is resolved',
          'raw candidate', 'supplements, and does not replace']:
    report(f'report: "{t}"', t in rtext)
for h in ['## A. Finite replay', '## B. Actual-walker correspondence', '## C. Raw candidate generation', '## D. Bounded representative coverage',
          '## E. The connection to completed observations', '## F. The remaining gaps']:
    report(f'report section heading "{h}"', REP.exists() and re.search(r'(?m)^' + re.escape(h), REP.read_text(encoding='utf-8')) is not None)
# ---------------------------------------------------------------------------------------------------------------
print('(l) no evaluation, no placeholder; imports and declaration counts')
report("no proof placeholder or unsafe construct in the new modules (the verifier's own word list)",
       not re.search(r'\b(sorry|admit|axiom|native_decide|unsafe|implemented_by)\b', src))
report('no #eval, example, if_pos / if_neg, simp or unfold in the new modules',
       not re.search(r'#eval|^example\b|\bif_pos\b|\bif_neg\b|\bsimp\b|\bunfold\b', src, re.M))
dec_uses = re.findall(r'(?m)^.*\bby decide\b.*$', src)
report(f'decide is used only on closed Nat/Bool facts (3 uses, in blankReplayIsCandidate_iff_W and blankReplay_toNat_inj): {[norm(d) for d in dec_uses]}',
       [norm(d) for d in dec_uses] == ['exact absurd h1 (by decide)', '· exact absurd h (by decide)', '· exact absurd h (by decide)'])
rfls = re.findall(r'(?m)^theorem (\S+)[^\n]*(?:\n    [^\n]*)*? := rfl$', src)
report(f'every theorem proved by rfl is a defining equation of a new definition at a symbolic argument: {rfls}',
       sorted(rfls) == sorted(['dedupCells_nil', 'dedupCells_cons', 'blankReplayStep_cell', 'blankReplayStep_heading', 'blankReplayStep_symbols',
                               'blankReplayStep_parities', 'blankReplayTraj_zero', 'blankReplayTraj_succ', 'blankReplayFirstExit_zero',
                               'blankReplayFirstExit_succ', 'blankReplayRun_bound', 'blankReplay_eq', 'blankReplay_bound', 'blankReplay_bound_eq']))
report('no excluded or adapter name used: visited2, Visited2, ForcedVisited, visTable, traceDX, ParityRequest, TracingD, CompletionD, Adapted',
       not re.search(r'visited2|Visited2|ForcedVisited|visTable|traceDX|ParityRequest|TracingD|CompletionD|Adapted', src))
report('no Classical.choose / choice / epsilon in the new sources', not re.search(r'Classical\.choose|Classical\.choice|Classical\.epsilon|\bchoose\b', src))
imps = {m: re.findall(r'(?m)^import (\S+)$', t) for m, t in mods.items()}
exp_imps = {'BlankReplayState': ['TurmiteLean.Parity.BoundedReturns'],
            'BlankReplayCorrespondence': ['TurmiteLean.Parity.BlankReplayState'],
            'BlankReplayCandidates': ['TurmiteLean.Parity.BlankReplayCorrespondence'],
            'BlankReplayCoverage': ['TurmiteLean.Parity.BlankReplayCandidates'],
            'BlankReplayObservation': ['TurmiteLean.Parity.BlankReplayCoverage', 'TurmiteLean.Parity.BoundedLabels',
                                       'TurmiteLean.Parity.ExplorationCorrectness', 'TurmiteLean.Parity.Observation']}
report(f'imports exactly as designed, never TurmiteLean.Parity.All: {imps}', imps == exp_imps)
counts = {m: len(re.findall(r'(?m)^(?:@\[[^\]]*\] )?(?:noncomputable )?(?:theorem|def|inductive|structure|abbrev|instance) ', t)) for m, t in mods.items()}
print('declarations per module:', counts, 'total', sum(counts.values()))
report('151 declarations: BlankReplayState 50, BlankReplayCorrespondence 38, BlankReplayCandidates 35, BlankReplayCoverage 17, BlankReplayObservation 11',
       counts == {'BlankReplayState': 50, 'BlankReplayCorrespondence': 38, 'BlankReplayCandidates': 35, 'BlankReplayCoverage': 17, 'BlankReplayObservation': 11})
print(f'tally: {npass} PASS, {nfail} FAIL')
print('ALL CORRESPONDENCE CHECKS PASSED' if ok else 'SOME CORRESPONDENCE CHECK FAILED')
sys.exit(0 if ok else 1)
