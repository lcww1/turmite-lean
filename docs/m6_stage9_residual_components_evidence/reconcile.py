"""Mechanical reconciliation (Phase A, step 3b of the brief) of the agent's blind Phase-0 derivation (own_classification.md,
own_eval.lean, own_eval.out; hashed in Phase 0) with the fixed statements (statements_s9.md) and the orchestrating
session's sealed note (sealed_note.md, N0). Adapted by the m6-stage9-residual-components agent from OLD/reconcile.py (the
m6-stage7-residual-components agent's script). Reads files only; writes nothing; prints AGREE / DIFFER per item and a
summary; exit 0 iff every item agrees.
The only cell computations are Python transliterations of the two fixed field definitions [D3], [D4], of the agent's two
scratch fields own8, own9 (the stage-8 and stage-9 fields) and of the right-hand sides of [S5] and [S10], on explicit
boxes; everything else compares text and the recorded outputs of the Phase-0 scratch evaluation. Nothing about any stage
beyond 9 is formed, and no lap is applied to the stage-9 field.
Usage: python3 -I reconcile.py <own_classification.md> <own_eval.lean> <own_eval.out> <statements_s9.md> <sealed_note.md>"""
import ast, hashlib, re, sys

own_p, ev_p, out_p, st_p, note_p = sys.argv[1:6]
EARLY = '/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Parity/BlankEarlyStages.lean'
SHA = [(own_p, 'fcd88b2283aa7cee3ce9895040592eedca162b0d4f3c308d2be94de4c6cd5612'),
       (ev_p, '3c5f4099ee037e7d13736b647d958b9bbf576fff3167c1a2292f9d0f0e199024'),
       (out_p, '819f53dc6d9540f7a903fda251aea842f19f46101c416fbdd7f4cba7e026aad8'),
       (st_p, '355fd3871eed58eccc6919066283d855cf9cefeb424e8ce1dbd2b0e344dc464f'),
       (note_p, '56f22f3d27ab2409a5d5d4ba64da68fd33ddf8c3a285f8f66be6a0f25b93b6e6')]
raw = {}
for p, h in SHA:
    raw[p] = open(p, 'rb').read()
    assert hashlib.sha256(raw[p]).hexdigest() == h, ('sha256 mismatch', p)
print('inputs verified by sha256:', ', '.join(h[:12] for _, h in SHA))
def norm(s):
    return ' '.join(s.replace('−', '-').replace('’', "'").split())
own = raw[own_p].decode('utf-8')
ownflat = norm(own)
ev = raw[ev_p].decode('utf-8')
out = raw[out_p].decode('utf-8')
st = raw[st_p].decode('utf-8')
note = norm(raw[note_p].decode('utf-8'))
early = open(EARLY, encoding='utf-8').read()

results = []
def item(name, ok, detail=''):
    results.append((name, bool(ok)))
    print(('AGREE  ' if ok else 'DIFFER ') + name + ((' :: ' + detail) if detail else ''))

# ---- the reviewed explicit lists, read from BlankEarlyStages.lean
def lean_list(name, text):
    m = re.search(r'^def ' + name + r' : List \w+ :=\s*\[(.*?)\]', text, flags=re.S | re.M)
    assert m, name
    return m.group(1)
def cells_of(s):
    return [(int(a), int(b)) for a, b in re.findall(r'\((-?\d+), (-?\d+)\)', s)]
def hes_of(s):
    return [((int(a), int(b)), w) for a, b, w in re.findall(r'⟨\((-?\d+), (-?\d+)\), Side\.(\w+)⟩', s)]
core = cells_of(lean_list('blankCore', early))
ring = cells_of(lean_list('blankRing', early))
coreTrace = hes_of(lean_list('blankCoreTrace', early))
AXIS = ((0, 0), 'south')
assert len(core) == 4 and len(ring) == 12 and len(coreTrace) == 4
block = set(core) | set(ring)

# ---- the fixed blocks
blocks = {lab: (name, body) for lab, name, body in
          re.findall(r'\*\*\[((?:D|S)\d+)\] ([A-Za-z0-9_]+)\*\*\n\n```lean\n(.*?)\n```', st, flags=re.S)}
item('fixed statements file: 4 definitions and 18 statements',
     sorted(blocks) == sorted(['D1', 'D2', 'D3', 'D4'] + ['S%d' % k for k in range(1, 19)]), str(sorted(blocks)))
def stmt(lab):
    b = blocks[lab][1]
    assert b.startswith('(') and b.endswith(' : Prop)'), lab
    return b[1:-len(' : Prop)')]
def dbody(lab, name, typ):
    b = blocks[lab][1]
    pre = 'def %s : %s := ' % (name, typ)
    assert blocks[lab][0] == name and b.startswith(pre), lab
    return b[len(pre):]
east = cells_of(dbody('D1', 'blankEast', 'List Cell'))
eastTrace = hes_of(dbody('D2', 'blankEastTrace', 'List LatticeHalfEdge'))
assert len(east) == 4 and len(eastTrace) == 4

# ---- my scratch definitions in own_eval.lean
def own_def(name):
    m = re.search(r'^def %s : [^:=]+ :=\s*(.*?)\n(?=\n|/--|def |--|#eval)' % name, ev, flags=re.S | re.M)
    assert m, name
    return ' '.join(m.group(1).split())
mine = {n: own_def(n) for n in ('ownLoop', 'ownTrace8', 'own8', 'own9')}
item('[D1] blankEast: the same cell list as my ownLoop, in order', east == cells_of(mine['ownLoop']), str(east))
item('[D2] blankEastTrace: the same half-edge list as my ownTrace8, in order', eastTrace == hes_of(mine['ownTrace8']),
     str(eastTrace))

# ---- transliteration of `fun x => if C then n else ...` (only the shapes of [D3], [D4], own8, own9, [S5], [S10])
def cond(e):
    e = e.strip()
    m = re.fullmatch(r'if (.+?) then (\d+) else (.+)', e)
    if m:
        c = m.group(1).replace(' ∈ ', ' in ').replace(' ∨ ', ' or ')
        assert re.fullmatch(r'[a-zA-Z ]+', c), c
        return '(%s if (%s) else %s)' % (m.group(2), c, cond(m.group(3)))
    assert re.fullmatch(r'\d+', e), e
    return e
ENV = {'blankCore': set(core), 'blankRing': set(ring), 'blankEast': set(east), 'ownLoop': set(cells_of(mine['ownLoop']))}
def field(text):
    m = re.fullmatch(r'fun x => (.*)', text.strip())
    assert m, text
    return eval('lambda x: ' + cond(m.group(1)), dict(ENV))
def box(lo, hi):
    return [(x, y) for x in range(lo, hi + 1) for y in range(lo, hi + 1)]
inner = box(-8, 7)
outer = [c for c in box(-30, 29) if c not in set(inner)]

# ---- 1. the two fields: my scratch definitions against [D3], [D4]
for lab, fixed_name, nm, stage in (('D3', 'blankStage8', 'own8', 8), ('D4', 'blankStage9', 'own9', 9)):
    fb = dbody(lab, fixed_name, 'SymbolField')
    print('       [%s] %s body: %s' % (lab, fixed_name, fb))
    print('       my %s body:  %s' % (nm, mine[nm]))
    item('[%s] %s vs my %s: the bodies differ in FORM only if they are not character-equal (reported, not a difference '
         'of value): character-equal = %s' % (lab, fixed_name, nm, fb == mine[nm]), True)
    f, g = field(fb), field(mine[nm])
    item('[%s] vs %s on the box [-8, 7]^2 (256 cells)' % (lab, nm), all(f(c) == g(c) for c in inner))
    item('[%s] vs %s outside it, on [-30, 29]^2 minus the box (%d cells; both 0 there)' % (lab, nm, len(outer)),
         all(f(c) == g(c) == 0 for c in outer))
f8 = field(dbody('D3', 'blankStage8', 'SymbolField'))
f9 = field(dbody('D4', 'blankStage9', 'SymbolField'))
item('[D3] is 2 exactly on the 16 block cells, 0 at every other cell of the box',
     {c for c in inner if f8(c) != 0} == block and all(f8(c) == 2 for c in block))
item('[D4] is 3 on blankEast, 2 on the other 12 block cells, 0 elsewhere (box)',
     all(f9(c) == (3 if c in set(east) else 2 if c in block else 0) for c in inner)
     and len(block - set(east)) == 12 and set(east) <= block)
item('my classification (b): sigma_8 x = (if x in core or x in ring then 2 else 0)',
     'So sigma_8 x = (if x in core or x in ring then 2 else 0)' in ownflat)
item('my classification (c): sigma_9 x = (if x in loop8 then 3 else if x in core or x in ring then 2 else 0)',
     'So sigma_9 x = (if x in loop8 then 3 else if x in core or x in ring then 2 else 0)' in ownflat)

# ---- 2. the recorded Phase-0 outputs E1-E17
msgs = []
for line in out.split('\n'):
    if not line:
        continue
    if line.startswith(' '):
        msgs[-1] += '\n' + line
    else:
        msgs.append(line)
item('own_eval.out holds 17 outputs (E1-E17)', len(msgs) == 17, str(len(msgs)))
def lit(s):
    s = re.sub(r'\{ cell := \((-?\d+), (-?\d+)\), side := TurmiteLean\.Side\.(\w+) \}', r"((\1, \2), '\3')", s)
    s = re.sub(r'TurmiteLean\.Side\.(\w+)', r"'\1'", s)
    s = re.sub(r'TurmiteLean\.Tile\.(\w+)', r"'\1'", s)
    s = re.sub(r'\bsome (\d+)', r'\1', s)
    s = re.sub(r'\btrue\b', 'True', s)
    s = re.sub(r'\bfalse\b', 'False', s)
    return ast.literal_eval(s)
E = {k + 1: lit(m) for k, m in enumerate(msgs)}

# ---- 3. the fixed statements against my derivation and outputs
item('[S1] lapSymbols blankStage7 = blankStage8; mine: the counting rule on blankStage7 (L = 4) gives own8 (E3), own8 = [D3] '
     'on the boxes',
     stmt('S1') == 'lapSymbols blankStage7 = blankStage8' and E[3][0] is True
     and set(c for c, _ in E[3][1]) == block and all(v == 2 for _, v in E[3][1]))
item("[S2] lapIter 8 blank = blankStage8; mine (b): lapIter_succ' 7 blank gives sigma_8 = lapSymbols blankStage7",
     stmt('S2') == 'lapIter 8 blank = blankStage8'
     and "`lapIter_succ' 7 blank` (Returns.lean:112) gives sigma_8 = `lapSymbols sigma_7` = `lapSymbols blankStage7`"
     in ownflat)
m = re.fullmatch(r'\(List\.range (\d+)\)\.map \(itinerary (\w+)\) = (\w+) \+\+ \[axisEdge\]', stmt('S3'))
item('[S3] the stage-8 trace, indices 0-4, is blankEastTrace ++ [axisEdge]; mine (E6): the same listing, evaluated',
     m and m.groups() == ('5', 'blankStage8', 'blankEastTrace') and E[6][1] == eastTrace + [AXIS] and E[6][2] is True)
item('     and mine (E6): the stage-8 listing is NOT blankCoreTrace ++ [axisEdge]; the note: NOT the core loop',
     E[6][3] is False and E[6][1] != coreTrace + [AXIS] and 'The stage-8 loop is NOT the core loop' in note
     and 'the stage-8 origin curve is not the stage-7 core loop' in ownflat)
m4 = re.fullmatch(r'∃ lap : Lap (\w+), lap\.length = (\d+)', stmt('S4'))
item('[S4] lap of blankStage8 of length 4; mine: first return 4 in 1..1000 (E5), closure and first return (E6)',
     m4 and m4.groups() == ('blankStage8', '4') and E[5] == 4 and E[6][0] == (True, True, True)
     and 'So lap 8, the complete first directed period (closure, first return = minimality), has length 4' in ownflat)
def visit_rhs(lab, fld):
    s = stmt(lab)
    pre = '∀ x : Cell, visitCount %s x = ' % fld
    assert s.startswith(pre), lab
    return field('fun x => ' + s[len(pre):])
c8 = dict(E[7][0])
v8 = visit_rhs('S5', 'blankStage8')
item('[S5] visit counts of lap 8 (1 on blankEast, 0 elsewhere) = my counts (E7) on the box; the period cells = blankEast',
     all(v8(c) == c8.get(c, 0) for c in inner) and set(c8) == set(east) and E[7][1] == east and E[7][2] is True
     and E[7][3] is True)
item('[S6] lapSymbols blankStage8 = blankStage9; mine: the counting rule on own8 (L = 4) gives own9 (E8), own9 = [D4] on the '
     'boxes',
     stmt('S6') == 'lapSymbols blankStage8 = blankStage9' and E[8][0] is True
     and dict(E[8][1]) == {c: (3 if c in set(east) else 2) for c in block})
item("[S7] lapIter 9 blank = blankStage9; mine (c): lapIter_succ' 8 blank gives sigma_9 = lapSymbols sigma_8",
     stmt('S7') == 'lapIter 9 blank = blankStage9' and "`lapIter_succ' 8 blank` gives sigma_9 = `lapSymbols sigma_8`" in ownflat)
m = re.fullmatch(r'\(List\.range (\d+)\)\.map \(itinerary (\w+)\) = (\w+) \+\+ \[axisEdge\]', stmt('S8'))
item('[S8] the stage-9 trace, indices 0-4, is blankEastTrace ++ [axisEdge]; mine (E12): the same listing, evaluated',
     m and m.groups() == ('5', 'blankStage9', 'blankEastTrace') and E[12][1] == eastTrace + [AXIS] and E[12][2] is True)
sec_e = ownflat[ownflat.index('## (e)'):ownflat.index('## (f)')]
seg = sec_e[sec_e.index('(E12, an evaluated equality)'):sec_e.index('index 4 is')]
listed = [((int(a), int(b)), {'N': 'north', 'E': 'east', 'S': 'south', 'W': 'west'}[s]) for i, a, b, s in
          re.findall(r'(\d) <\((-?\d+),(-?\d+)\),([NESW])>', seg)]
item('my classification (e) lists the four entries of blankEastTrace, in order', listed == eastTrace, str(len(listed)))
m9 = re.fullmatch(r'∃ lap : Lap (\w+), lap\.length = (\d+)', stmt('S9'))
item('[S9] lap of blankStage9 of length 4; mine: first return 4 in 1..1000 (E11), closure and first return (E12)',
     m9 and m9.groups() == ('blankStage9', '4') and E[11] == 4 and E[12][0] == (True, True, True)
     and 'the complete first directed period of Gamma_9 has length 4' in ownflat)
c9 = dict(E[13][0])
v9 = visit_rhs('S10', 'blankStage9')
item('[S10] frozen stage-9 visit counts (1 on blankEast, 0 elsewhere) = my counts (E13) on the box; 4 cells; period cells',
     all(v9(c) == c9.get(c, 0) for c in inner) and E[13][1] == 4 and E[13][2] == east and E[13][3] is True
     and E[17][4] is True)
item('[S11] V8 = core or ring; mine (E9): 16 cells, equal to V7 = the block on the box; (d) the same',
     stmt('S11') == '∀ x : Cell, visitedIter 8 blank emptyVisited x = true ↔ x ∈ blankCore ∨ x ∈ blankRing'
     and E[9][0] == 16 and E[9][2] is True)
item('[S12] V9 = core or ring; mine (E9): 16 cells, equal to V7 = the block on the box; ownLoop inside the block; (d) the same',
     stmt('S12') == '∀ x : Cell, visitedIter 9 blank emptyVisited x = true ↔ x ∈ blankCore ∨ x ∈ blankRing'
     and E[9][1] == 16 and E[9][3] is True and set(E[9][4]) == block and E[9][5] is True
     and 'So V_8 = V_9 = the sixteen cells of the block, exactly' in ownflat)
odd = [c for c, _, _ in E[14]]
sec_f = ownflat[ownflat.index('## (f)'):ownflat.index('## (g)')]
flist = [(int(a), int(b)) for a, b in re.findall(r'\((-?\d+),(-?\d+)\)',
                                                 sec_f[sec_f.index('The exact finite list'):sec_f.index('(E14')])]
item('[S13] stage-9 odd cells = blankEast; mine (E14): the odd cells of the box are the 4 blankEast cells, symbol 3; (f) '
     'lists them in order',
     stmt('S13') == '∀ x : Cell, parity (lapIter 9 blank x) = 1 ↔ x ∈ blankEast'
     and set(odd) == set(east) and len(odd) == 4 and flist == east and all(s == 3 for _, s, _ in E[14]))
item('[S14] cells of Gamma_9 = blankEast; mine (E13): the 4 cells with a positive count are blankEast; (e) the same',
     stmt('S14') == '∀ x : Cell, GammaCell (lapIter 9 blank) x ↔ x ∈ blankEast'
     and set(c9) == set(east) and 'exactly the four loop8 cells' in sec_e)
item('[S15] every stage-9 odd cell is a cell of Gamma_9; mine: (g) the same statement, E14 counts 1, E17 (True, 4, ...)',
     stmt('S15') == '∀ w : Cell, parity (lapIter 9 blank w) = 1 → GammaCell (lapIter 9 blank) w'
     and all(n == 1 for _, _, n in E[14]) and E[17][0] is True and E[17][1] == 4 and E[17][2] is True and E[17][3] is True
     and 'YES: all stage-9 odd cells lie on Gamma_9: forall w, parity (sigma_9 w) = 1 -> GammaCell sigma_9 w.' in ownflat)
item('[S16] no p satisfies the target at stage 9; mine (g): contradiction for EVERY half-edge p, through the reviewed '
     'allOddCornerFreeResidual_own_cell',
     stmt('S16') == ('∀ p : LatticeHalfEdge, ¬ AllOddCornerFreeResidual (lapIter 9 blank) '
                     '(visitedIter 9 blank emptyVisited) p') and 'Exclusion, for EVERY half-edge p' in ownflat
     and '`allOddCornerFreeResidual_own_cell` (Stage5ResidualTarget.lean:68)' in ownflat)
item('[S17] no BlankResidualOccurrence 9 p; mine (i): forall p, not BlankResidualOccurrence 9 p',
     stmt('S17') == '∀ p : LatticeHalfEdge, ¬ BlankResidualOccurrence 9 p'
     and 'B (no occurrence at stage 9): forall p, not BlankResidualOccurrence 9 p' in ownflat)
item('[S18] the lower bound 11 <= r; mine (i): an occurrence at a return r has 11 <= r',
     stmt('S18') == '∀ (r : Nat) (p : LatticeHalfEdge), BlankResidualOccurrence r p → 11 ≤ r'
     and 'an occurrence at a return r has 11 <= r' in ownflat)

# ---- 4. the sealed note (N0) against my classification
nv = re.search(r'Expected verdict: \*\*(\w)', note).group(1)
mv = re.search(r'## \(i\) Expected verdict\s+(\w)', own).group(1)
item('verdict: mine %s, sealed note %s' % (mv, nv), mv == nv == 'B')
item('N0: EVERY odd cell of stage 9 lies on Gamma_9 (the simple obstruction); mine (g) YES',
     'EVERY odd cell of stage 9 lies on Γ₉ ([S15])' in note and 'YES: all stage-9 odd cells lie on Gamma_9' in ownflat)
item("N0: the carriers: p's OWN cell odd and off the current origin curve, through allOddCornerFreeResidual_own_cell; "
     'mine (i) the same',
     "the target at a half-edge p forces p's OWN cell to be odd and off the current origin curve" in note
     and "Carried by: clause (d) (all-oddness) together with the second conjunct of `StageAnchorFree` (off Gamma_9), "
         "both at p's own cell" in ownflat)
item('N0: lap 7 = the reviewed frozen stage-7 traversal, period 4; stage 8 = 2 exactly on the block; mine (b) the same',
     'lap 7 is the complete frozen traversal of the stage-7 field (reviewed: `exists_lap_blankStage7`, period 4)' in note
     and '2 exactly on the sixteen cells of the block' in note
     and '(1 : Fin 4) + increment 1 = 2' in ownflat and '(2 : Fin 4) + increment 0 = 2' in ownflat
     and E[1] == 4 and E[2][0] == (True, True, True) and E[2][1] is True)
item('N0: the stage-8 loop (0,0) S, (1,0) W, (1,-1) N, (0,-1) E, period 4, count 1 on its four cells; mine (c) the same',
     '(0, 0) south, (1, 0) west, (1, -1) north, (0, -1) east and closes' in note
     and 'Visit count 1 on these four cells, 0 elsewhere ([S5])' in note
     and '1 on each of the four loop8 cells, 0 at every other cell (E7' in ownflat)
item('N0: stage 9 = 3 on blankEast, 2 on the other twelve block cells, 0 elsewhere; the frozen stage-9 itinerary the same '
     'loop, count 1 on blankEast; mine (c), (e) the same',
     'σ₉ is 3 on `blankEast` (2 + 1), 2 on the other twelve block cells and 0 elsewhere' in note
     and 'the FROZEN stage-9 itinerary is the same four-arc loop ([S8], period 4, [S9])' in note
     and 'visit count 1 on `blankEast` ([S10])' in note
     and '(2 : Fin 4) + increment 1 = 3' in ownflat and E[10] == (True, True)
     and '1 on each loop8 cell, 0 at every other cell (E13' in ownflat)
item("N0: V8 = V9 = the block, derived through visitedIter_succ' not from the symbol support; mine (d) the same",
     'V₈ = V₉ = the 4 × 4 block, core and ring ([S11], [S12])' in note
     and "Derived through `visitedIter_succ'`, not from the support of the symbols" in note
     and 'Derived through the reviewed updates, not from the symbol support' in ownflat)
item('N0: the population is EMPTY, no classification, no stage-10 work; mine (h): NONE',
     'So the set of stage-9 odd cells off Γ₉ is EMPTY: there is no candidate population' in note
     and 'no stage-10 work' in note and 'NONE. There is no candidate at all' in ownflat
     and 'stage 10 is not needed and nothing about it was constructed, evaluated or reasoned about' in ownflat)
item('N0: not checked - not needed: the first conjunct, the lookahead conjuncts, line, half-plane, corners; mine (i): not used',
     'Not checked — not needed for exclusion: the first conjunct of `StageAnchorFree` (visited), its two conjuncts about '
     'the field after lap 9' in note and 'mirror-line avoidance, the upper-half-plane condition and corner-freeness' in note
     and "Not used: (a)1 (V_9 is established as data, as the commission's section 4 asks), (b), (c), (e), and the "
         "lookahead conjuncts (a)3, (a)4." in ownflat)
item('N0: [S18] 11 <= r is a symbolic lower bound only; mine (i) the same',
     'any occurrence has 11 ≤ r' in note and 'authorises no evaluation of stage 11' in ownflat)
n_ok = sum(1 for _, ok in results if ok)
print('SUMMARY: %d items, %d agree, %d differ' % (len(results), n_ok, len(results) - n_ok))
sys.exit(0 if n_ok == len(results) else 1)
