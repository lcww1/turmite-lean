"""Mechanical reconciliation (Phase A, step 3b of the brief) of the agent's blind Phase-0 derivation (own_classification.md,
own_eval.lean, own_eval.out; hashed in Phase 0) with the fixed statements (statements_s9.md) and the orchestrating
session's sealed note (sealed_note.md, N0 and N4). Adapted by the m6-stage7-residual-components agent from
OLD/reconcile.py (the m6-stage5-residual-components agent's script). Reads files only; writes nothing; prints AGREE /
DIFFER per item and a summary; exit 0 iff every item agrees.
The only cell computations are Python transliterations of the two fixed field definitions [D1], [D2], of the agent's two
scratch fields own6, own7 (the stage-6 and stage-7 fields) and of the right-hand sides of [S5] and [S10], on explicit
boxes; everything else compares text and the recorded outputs of the Phase-0 scratch evaluation. Nothing about any
stage beyond 7 is formed, and no lap is applied to the stage-7 field.
Usage: python3 -I reconcile.py <own_classification.md> <own_eval.lean> <own_eval.out> <statements_s9.md> <sealed_note.md>"""
import ast, hashlib, re, sys

own_p, ev_p, out_p, st_p, note_p = sys.argv[1:6]
EARLY = '/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Parity/BlankEarlyStages.lean'
SHA = [(own_p, '16630042f183eae344ec744877ba7cdcedde856809fda42b6a315c7616194b85'),
       (ev_p, '52fefd776ed15b968a600acfbb2328dd370f53c9f1dc7290849ca561fd0aa439'),
       (out_p, '5a4070210e79e0516cf29c03f1536fc1a163be964e6f1592ddd886dbee49421a'),
       (st_p, '777b44b5fe4a78d14881585a88f5cc9ab7ddbce2d11bd0dfe93c685802772926'),
       (note_p, '252c52723be3936cb4de5d599183c4ea47f835bc97d3209480d0f0b7418041a0')]
raw = {}
for p, h in SHA:
    raw[p] = open(p, 'rb').read()
    assert hashlib.sha256(raw[p]).hexdigest() == h, ('sha256 mismatch', p)
print('inputs verified by sha256:', ', '.join(h[:12] for _, h in SHA))
own = raw[own_p].decode('utf-8')
ownflat = ' '.join(own.split())
ev = raw[ev_p].decode('utf-8')
out = raw[out_p].decode('utf-8')
st = raw[st_p].decode('utf-8')
note = ' '.join(raw[note_p].decode('utf-8').replace('−', '-').split())
early = open(EARLY, encoding='utf-8').read()

results = []
def item(name, ok, detail=''):
    results.append((name, bool(ok)))
    print(('AGREE  ' if ok else 'DIFFER ') + name + ((' :: ' + detail) if detail else ''))

# ---- the reviewed explicit lists, read from BlankEarlyStages.lean
def lean_list(name):
    m = re.search(r'^def ' + name + r' : List \w+ :=\s*\[(.*?)\]', early, flags=re.S | re.M)
    assert m, name
    return m.group(1)
core = [(int(a), int(b)) for a, b in re.findall(r'\((-?\d+), (-?\d+)\)', lean_list('blankCore'))]
ring = [(int(a), int(b)) for a, b in re.findall(r'\((-?\d+), (-?\d+)\)', lean_list('blankRing'))]
def he_list(name):
    return [((int(a), int(b)), s) for a, b, s in
            re.findall(r'⟨\((-?\d+), (-?\d+)\), Side\.(\w+)⟩', lean_list(name))]
coreTrace = he_list('blankCoreTrace')
s2Trace = he_list('blankStage2Trace')
AXIS = ((0, 0), 'south')
assert len(core) == 4 and len(ring) == 12 and len(coreTrace) == 4 and len(s2Trace) == 20
block = set(core) | set(ring)

# ---- the fixed blocks
blocks = {lab: (name, body) for lab, name, body in
          re.findall(r'\*\*\[((?:D|S)\d+)\] ([A-Za-z0-9_]+)\*\*\n\n```lean\n(.*?)\n```', st, flags=re.S)}
item('fixed statements file: 2 definitions and 18 statements',
     sorted(blocks) == sorted(['D1', 'D2'] + ['S%d' % k for k in range(1, 19)]), str(sorted(blocks)))
def stmt(lab):
    b = blocks[lab][1]
    assert b.startswith('(') and b.endswith(' : Prop)'), lab
    return b[1:-len(' : Prop)')]
def dbody(lab, name):
    b = blocks[lab][1]
    pre = 'def %s : SymbolField := ' % name
    assert blocks[lab][0] == name and b.startswith(pre), lab
    return b[len(pre):]

# ---- transliteration of `fun x => if C then n else ...` (only the shapes of [D1], [D2], own6, own7, [S5], [S10])
def cond(e):
    e = e.strip()
    m = re.fullmatch(r'if (.+?) then (\d+) else (.+)', e)
    if m:
        c = m.group(1).replace(' ∈ ', ' in ').replace(' ∨ ', ' or ')
        assert re.fullmatch(r'[a-zA-Z ]+', c), c
        return '(%s if (%s) else %s)' % (m.group(2), c, cond(m.group(3)))
    assert re.fullmatch(r'\d+', e), e
    return e
ENV = {'blankCore': set(core), 'blankRing': set(ring)}
def field(text):
    m = re.fullmatch(r'fun x => (.*)', text.strip())
    assert m, text
    return eval('lambda x: ' + cond(m.group(1)), dict(ENV))
def box(lo, hi):
    return [(x, y) for x in range(lo, hi + 1) for y in range(lo, hi + 1)]
inner = box(-8, 7)
outer = [c for c in box(-30, 29) if c not in set(inner)]

# ---- 1. the two fields: my scratch definitions against [D1], [D2]
mine = {}
for nm in ('own6', 'own7'):
    m = re.search(r'^def %s : SymbolField := (.*)$' % nm, ev, flags=re.M)
    assert m, nm
    mine[nm] = m.group(1)
for lab, fixed_name, nm, stage in (('D1', 'blankStage6', 'own6', 6), ('D2', 'blankStage7', 'own7', 7)):
    fb = dbody(lab, fixed_name)
    item('[%s] %s: its body is character for character the body of my %s (stage %d; hence equal at EVERY cell)'
         % (lab, fixed_name, nm, stage), fb == mine[nm], fb)
    f, g = field(fb), field(mine[nm])
    item('[%s] vs %s on the box [-8, 7]^2 (256 cells)' % (lab, nm), all(f(c) == g(c) for c in inner))
    item('[%s] vs %s outside it, on [-30, 29]^2 minus the box (%d cells; both 0 there)' % (lab, nm, len(outer)),
         all(f(c) == g(c) == 0 for c in outer))
f6, f7 = field(dbody('D1', 'blankStage6')), field(dbody('D2', 'blankStage7'))
item('[D1] is 2 exactly on the 12 ring cells, 0 at every other cell of the box',
     {c for c in inner if f6(c) != 0} == set(ring) and all(f6(c) == 2 for c in ring))
item('[D2] is 1 on the core, 2 on the ring, 0 elsewhere (box)',
     all(f7(c) == (1 if c in core else 2 if c in ring else 0) for c in inner))
item('my classification (b): sigma_6 x = (if x in ring then 2 else 0)',
     'So sigma_6 x = (if x in ring then 2 else 0)' in ownflat)
item('my classification (c): sigma_7 x = (if x in core then 1 else if x in ring then 2 else 0)',
     'So sigma_7 x = (if x in core then 1 else if x in ring then 2 else 0)' in ownflat)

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
item('[S1] lapSymbols blankStage5 = blankStage6; mine: the counting rule on blankStage5 (L = 20) gives own6 (E3) and own6 = [D1]',
     stmt('S1') == 'lapSymbols blankStage5 = blankStage6' and E[3][0] is True
     and mine['own6'] == dbody('D1', 'blankStage6') and set(c for c, _ in E[3][1]) == set(ring))
item("[S2] lapIter 6 blank = blankStage6; mine (b): lapIter_succ' 5 blank gives sigma_6 = lapSymbols blankStage5",
     stmt('S2') == 'lapIter 6 blank = blankStage6'
     and "`lapIter_succ' 5 blank` (Returns.lean:112) gives sigma_6 = `lapSymbols sigma_5` = `lapSymbols blankStage5`" in ownflat)
m = re.fullmatch(r'\(List\.range (\d+)\)\.map \(itinerary (\w+)\) = (\w+) \+\+ \[axisEdge\]', stmt('S3'))
item('[S3] the stage-6 trace, indices 0-4, is blankCoreTrace ++ [axisEdge]; mine (E6): the same, evaluated',
     m and m.groups() == ('5', 'blankStage6', 'blankCoreTrace') and E[6][1] == coreTrace + [AXIS] and E[6][2] is True)
m4 = re.fullmatch(r'∃ lap : Lap (\w+), lap\.length = (\d+)', stmt('S4'))
item('[S4] lap of blankStage6 of length 4; mine: first return 4 in 1..1000 (E5), closure and first return (E6)',
     m4 and m4.groups() == ('blankStage6', '4') and E[5] == 4 and E[6][0] == (True, True, True)
     and 'has length 4' in ownflat)
def visit_rhs(lab, fld):
    s = stmt(lab)
    pre = '∀ x : Cell, visitCount %s x = ' % fld
    assert s.startswith(pre), lab
    return field('fun x => ' + s[len(pre):])
c6 = dict(E[7][0])
v6 = visit_rhs('S5', 'blankStage6')
item('[S5] visit counts of lap 6 (1 on the core, 0 elsewhere) = my counts (E7) on the box; the period cells are core cells',
     all(v6(c) == c6.get(c, 0) for c in inner) and set(c6) == set(core) and set(E[7][1]) == set(core))
item('[S6] lapSymbols blankStage6 = blankStage7; mine: the counting rule on own6 (L = 4) gives own7 (E8) and own7 = [D2]',
     stmt('S6') == 'lapSymbols blankStage6 = blankStage7' and E[8][0] is True and mine['own7'] == dbody('D2', 'blankStage7'))
item("[S7] lapIter 7 blank = blankStage7; mine (c): lapIter_succ' 6 blank gives sigma_7 = lapSymbols sigma_6",
     stmt('S7') == 'lapIter 7 blank = blankStage7' and "`lapIter_succ' 6 blank` gives sigma_7 = `lapSymbols sigma_6`" in ownflat)
m = re.fullmatch(r'\(List\.range (\d+)\)\.map \(itinerary (\w+)\) = (\w+) \+\+ \[axisEdge\]', stmt('S8'))
item('[S8] the stage-7 trace, indices 0-4, is blankCoreTrace ++ [axisEdge]; mine (E12): the same, evaluated',
     m and m.groups() == ('5', 'blankStage7', 'blankCoreTrace') and E[12][1] == coreTrace + [AXIS] and E[12][2] is True)
sec_e = ownflat[ownflat.index('## (e)'):ownflat.index('## (f)')]
listed = [((int(a), int(b)), {'N': 'north', 'E': 'east', 'S': 'south', 'W': 'west'}[s]) for i, a, b, s in
          re.findall(r'(\d) <\((-?\d+),(-?\d+)\),([NESW])>', sec_e[sec_e.index('`blankCoreTrace ++ [axisEdge]` (E12'):
                                                          sec_e.index('index 4 is')])]
item('my classification (e) lists the four entries of blankCoreTrace, in order', listed == coreTrace, str(len(listed)))
m9 = re.fullmatch(r'∃ lap : Lap (\w+), lap\.length = (\d+)', stmt('S9'))
item('[S9] lap of blankStage7 of length 4; mine: first return 4 in 1..1000 (E11), closure and first return (E12)',
     m9 and m9.groups() == ('blankStage7', '4') and E[11] == 4 and E[12][0] == (True, True, True)
     and 'the complete first directed period of Gamma_7 has length 4' in ownflat)
c7 = dict(E[13][0])
v7 = visit_rhs('S10', 'blankStage7')
item('[S10] frozen stage-7 visit counts (1 on the core, 0 elsewhere) = my counts (E13) on the box; 4 cells; period cells',
     all(v7(c) == c7.get(c, 0) for c in inner) and E[13][1] == 4 and set(E[13][2]) == set(core) and E[17][2] is True)
item('[S11] V6 = core or ring; mine (E9): 16 cells, equal to V5 = the block on the box; (d) the same',
     stmt('S11') == '∀ x : Cell, visitedIter 6 blank emptyVisited x = true ↔ x ∈ blankCore ∨ x ∈ blankRing'
     and E[9][0] == 16 and E[9][2] is True)
item('[S12] V7 = core or ring; mine (E9): 16 cells, equal to V5 = the block on the box; (d) V_6 = V_7 = the block',
     stmt('S12') == '∀ x : Cell, visitedIter 7 blank emptyVisited x = true ↔ x ∈ blankCore ∨ x ∈ blankRing'
     and E[9][1] == 16 and E[9][3] is True and set(E[9][4]) == block
     and 'So V_6 = V_7 = the sixteen cells of the block, exactly' in ownflat)
odd = [c for c, _, _ in E[14]]
sec_f = ownflat[ownflat.index('## (f)'):ownflat.index('## (g)')]
flist = [(int(a), int(b)) for a, b in re.findall(r'\((-?\d+),(-?\d+)\)',
                                                 sec_f[sec_f.index('The exact finite list'):sec_f.index('(E14')])]
item('[S13] stage-7 odd cells = the core; mine (E14): the odd cells of the box are the 4 core cells; (f) lists blankCore',
     stmt('S13') == '∀ x : Cell, parity (lapIter 7 blank x) = 1 ↔ x ∈ blankCore'
     and set(odd) == set(core) and len(odd) == 4 and flist == core and all(s == 1 for _, s, _ in E[14]))
item('[S14] cells of Gamma_7 = the core; mine (E13): the 4 cells with a positive count are the core; (e) the same',
     stmt('S14') == '∀ x : Cell, GammaCell (lapIter 7 blank) x ↔ x ∈ blankCore'
     and set(c7) == set(core) and 'exactly the four core cells' in sec_e)
item('[S15] every stage-7 odd cell is a cell of Gamma_7; mine: (g) the same statement, E14 counts 1, E17 first True',
     stmt('S15') == '∀ w : Cell, parity (lapIter 7 blank w) = 1 → GammaCell (lapIter 7 blank) w'
     and all(n == 1 for _, _, n in E[14]) and E[17][0] is True and E[17][1] == 4
     and 'YES: all stage-7 odd cells lie on Gamma_7: forall w, parity (sigma_7 w) = 1 -> GammaCell sigma_7 w.' in ownflat)
item('[S16] no p satisfies the target at stage 7; mine (g): contradiction for EVERY half-edge p, through the reviewed '
     'allOddCornerFreeResidual_own_cell',
     stmt('S16') == ('∀ p : LatticeHalfEdge, ¬ AllOddCornerFreeResidual (lapIter 7 blank) '
                     '(visitedIter 7 blank emptyVisited) p') and 'Exclusion, for EVERY half-edge p' in ownflat
     and '`allOddCornerFreeResidual_own_cell` (Stage5ResidualTarget.lean:68)' in sec_e + ownflat)
item('[S17] no BlankResidualOccurrence 7 p; mine (i): forall p, not BlankResidualOccurrence 7 p',
     stmt('S17') == '∀ p : LatticeHalfEdge, ¬ BlankResidualOccurrence 7 p'
     and 'B (no occurrence at stage 7): forall p, not BlankResidualOccurrence 7 p' in ownflat)
item('[S18] the lower bound 9 <= r; mine (i): an occurrence at a return r has 9 <= r',
     stmt('S18') == '∀ (r : Nat) (p : LatticeHalfEdge), BlankResidualOccurrence r p → 9 ≤ r'
     and 'an occurrence at a return r has 9 <= r' in ownflat)

# ---- 4. the sealed note (N0, N4) against my classification
nv = re.search(r'Expected verdict: \*\*(\w)', note).group(1)
mv = re.search(r'## \(i\) Expected verdict\s+(\w)', own).group(1)
item('verdict: mine %s, sealed note %s' % (mv, nv), mv == nv == 'B')
item('N0: EVERY odd cell of stage 7 lies on Gamma_7 (the simple obstruction); mine (g) YES',
     'EVERY odd cell of stage 7 lies on Γ₇ ([S15])' in note and 'YES: all stage-7 odd cells lie on Gamma_7' in ownflat)
item("N0: the carriers: p's OWN cell odd and off the current origin curve, through allOddCornerFreeResidual_own_cell; "
     'mine (i) the same',
     "the target at a half-edge p forces p's OWN cell to be odd and off the current origin curve" in note
     and "Carried by: clause (d) (all-oddness) together with the second conjunct of `StageAnchorFree` (off Gamma_7), "
         "both at p's own cell" in ownflat)
item('N0: stage 6 = 2 exactly on the ring, core loop period 4, count 1 on the core; mine (b), (c) the same',
     '2 exactly on the twelve ring cells' in note and '([S3], period 4, [S4])' in note
     and 'visit count 1 on the core, 0 elsewhere ([S5])' in note
     and '(2 : Fin 4) + increment 2 = 0' in ownflat and '(1 : Fin 4) + increment 1 = 2' in ownflat
     and '1 on each core cell, 0 at every other cell (E7; the ring is not passed)' in ownflat)
item('N0: stage 7 = 1 core / 2 ring / 0, frozen period 4 = the core loop, count 1 on the core; mine (c), (e) the same',
     'σ₇ is 1 on the core (0 + 1), 2 on the ring, 0 elsewhere' in note and '([S8], period 4, [S9])' in note
     and 'visit count 1 on the core ([S10])' in note and '(0 : Fin 4) + increment 1 = 1' in ownflat
     and '(2 : Fin 4) + increment 0 = 2' in ownflat and '1 on each core cell, 0 at every other cell (E13' in ownflat)
item("N0: V6 = V7 = the block, derived through visitedIter_succ' not from the symbol support; mine (d) the same",
     'V₆ = V₇ = the 4 × 4 block, core and ring ([S11], [S12])' in note
     and "Derived through `visitedIter_succ'`, not from the support of the symbols" in note
     and 'Derived through the reviewed updates, not from the symbol support' in ownflat)
item('N0: the population is EMPTY, no classification, no condition table, no stage-8 work; mine (h): NONE',
     'So the set of stage-7 odd cells off Γ₇ is EMPTY: there is no candidate population' in note
     and 'no stage-8 work' in note and 'NONE. There is no candidate at all' in ownflat
     and 'stage 8 is not needed and nothing about it was constructed, evaluated or reasoned about' in ownflat)
item('N0: not checked - not needed: the first conjunct, the lookahead conjuncts, line, half-plane, corners; mine (i): not used',
     'Not checked — not needed for exclusion: the first conjunct of `StageAnchorFree` (visited), its two conjuncts about '
     'the field after lap 7' in note and 'mirror-line avoidance, the upper-half-plane condition and corner-freeness' in note
     and "Not used: (a)1 (V_7 is established as data, as the commission's section 4 asks), (b), (c), (e), and the "
         "lookahead conjuncts (a)3, (a)4." in ownflat)
item('N0: [S18] 9 <= r is a symbolic lower bound only; mine (i) the same',
     'any occurrence has 9 ≤ r' in note and 'authorises no evaluation of stage 9' in ownflat)
item('N0 / N4: lap 5 of the reviewed stage-5 field has period 20 (note); my E1 = 20 and E2 closure facts',
     '(reviewed: `exists_lap_blankStage5`, period 20)' in note and E[1] == 20 and E[2][0] == (True, True, True)
     and E[2][1] is True)
n_ok = sum(1 for _, ok in results if ok)
print('SUMMARY: %d items, %d agree, %d differ' % (len(results), n_ok, len(results) - n_ok))
sys.exit(0 if n_ok == len(results) else 1)
