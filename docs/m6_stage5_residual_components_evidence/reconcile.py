"""Mechanical reconciliation (Phase A, step 3b of the brief) of the agent's blind Phase-0 derivation (own_classification.md,
own_eval.lean, own_eval.out; read-only, hashed in Phase 0) with the fixed statements (statements_s9.md) and the
orchestrating session's sealed note (sealed_note.md, N0 and the probe results of N4). Reads files only; writes nothing;
prints AGREE / DIFFER per item and a summary; exit 0 iff every item agrees.
The only cell computations are Python transliterations of the two fixed field definitions [D1], [D2] and of the agent's
two scratch fields own4, own5 (the stage-4 and stage-5 fields), on explicit boxes; everything else compares text and the
recorded outputs of the Phase-0 scratch evaluation. Nothing about any later stage is formed.
Usage: python3 -I reconcile.py <own_classification.md> <own_eval.lean> <own_eval.out> <statements_s9.md> <sealed_note.md>"""
import ast, hashlib, re, sys

own_p, ev_p, out_p, st_p, note_p = sys.argv[1:6]
EARLY = '/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Parity/BlankEarlyStages.lean'
SHA = [(own_p, '3ea9da6ca7a3a9140af6bfcb1e1de55ddee10f9361d608c5128a41c012912bfa'),
       (ev_p, 'ea90fa90c32897b9a0b8105080205db492bdf382902dda3125d72d93e9121fb4'),
       (out_p, 'e90902c4632a2b8f3f2460036a702bd7a083943369032fbd829fafaeff71f437'),
       (st_p, '87962cdc12db7a94b28e57e1c1652c817e330c999aafd1232ccdbffb7048eefa'),
       (note_p, '9f2d8e1a0a4fc349efdfc248c17a615f6dbe70ad67e76f8fe4dc97ac28064496')]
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
item('fixed statements file: 2 definitions and 19 statements',
     sorted(blocks) == sorted(['D1', 'D2'] + ['S%d' % k for k in range(1, 20)]), str(sorted(blocks)))
def stmt(lab):
    b = blocks[lab][1]
    assert b.startswith('(') and b.endswith(' : Prop)'), lab
    return b[1:-len(' : Prop)')]
def dbody(lab, name):
    b = blocks[lab][1]
    pre = 'def %s : SymbolField := ' % name
    assert blocks[lab][0] == name and b.startswith(pre), lab
    return b[len(pre):]

# ---- transliteration of `fun x => if C then n else ...` (only the shapes of [D1], [D2], own4, own5, [S5], [S6])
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
for nm in ('own4', 'own5'):
    m = re.search(r'^def %s : SymbolField := (.*)$' % nm, ev, flags=re.M)
    assert m, nm
    mine[nm] = m.group(1)
for lab, fixed_name, nm, stage in (('D1', 'blankStage4', 'own4', 4), ('D2', 'blankStage5', 'own5', 5)):
    fb = dbody(lab, fixed_name)
    item('[%s] %s: its body is character for character the body of my %s (stage %d; hence equal at EVERY cell)'
         % (lab, fixed_name, nm, stage), fb == mine[nm], fb)
    f, g = field(fb), field(mine[nm])
    item('[%s] vs %s on the box [-8, 7]^2 (256 cells)' % (lab, nm), all(f(c) == g(c) for c in inner))
    item('[%s] vs %s outside it, on [-30, 29]^2 minus the box (%d cells; both 0 there)' % (lab, nm, len(outer)),
         all(f(c) == g(c) == 0 for c in outer))
f4, f5 = field(dbody('D1', 'blankStage4')), field(dbody('D2', 'blankStage5'))
item('[D1] is 1 exactly on the 16 block cells', {c for c in inner if f4(c) != 0} == block and all(f4(c) == 1 for c in block))
item('[D2] is 2 on the core, 1 on the ring, 0 elsewhere (box)',
     all(f5(c) == (2 if c in core else 1 if c in ring else 0) for c in inner))
item('my classification (b): sigma_4 x = (if x in core or x in ring then 1 else 0)',
     'So sigma_4 x = (if x in core or x in ring then 1 else 0)' in ownflat)
item('my classification (c): sigma_5 x = (if x in core then 2 else if x in ring then 1 else 0)',
     'So sigma_5 x = (if x in core then 2 else if x in ring then 1 else 0)' in ownflat)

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
    s = re.sub(r'\bsome (\d+)', r'\1', s)
    s = re.sub(r'\btrue\b', 'True', s)
    s = re.sub(r'\bfalse\b', 'False', s)
    return ast.literal_eval(s)
E = {k + 1: lit(m) for k, m in enumerate(msgs)}

# ---- 3. the fixed statements against my derivation and outputs
m = re.fullmatch(r'\(List\.range (\d+)\)\.map \(itinerary (\w+)\) = (\w+) \+\+ \[axisEdge\]', stmt('S1'))
item('[S1] the stage-4 trace, indices 0-4, is blankCoreTrace ++ [axisEdge]; mine (E6): the same, evaluated',
     m and m.groups() == ('5', 'blankStage4', 'blankCoreTrace') and E[6][1] == coreTrace + [AXIS] and E[6][2] is True)
m = re.fullmatch(r'\(List\.range (\d+)\)\.map \(itinerary (\w+)\) = (\w+) \+\+ \[axisEdge\]', stmt('S2'))
item('[S2] the stage-5 trace, indices 0-20, is blankStage2Trace ++ [axisEdge]; mine (E12): the same, evaluated',
     m and m.groups() == ('21', 'blankStage5', 'blankStage2Trace') and E[12][1] == s2Trace + [AXIS] and E[12][2] is True)
sec_e = ownflat[ownflat.index('## (e)'):ownflat.index('## (f)')]
listed = [((int(a), int(b)), {'N': 'north', 'E': 'east', 'S': 'south', 'W': 'west'}[s]) for i, a, b, s in
          re.findall(r'(\d+) \((-?\d+),(-?\d+)\)([NESW])', sec_e[sec_e.index('The twenty entry half-edges'):
                                                          sec_e.index('index 20 is')])]
item('my classification (e) lists the twenty entries of blankStage2Trace, in order', listed == s2Trace, str(len(listed)))
m3 = re.fullmatch(r'∃ lap : Lap (\w+), lap\.length = (\d+)', stmt('S3'))
item('[S3] lap of blankStage4 of length 4; mine: first return 4 in 1..1000 (E5), closure and first return (E6)',
     m3 and m3.groups() == ('blankStage4', '4') and E[5] == 4 and E[6][0] == (True, True, True)
     and 'has length 4' in ownflat)
m4 = re.fullmatch(r'∃ lap : Lap (\w+), lap\.length = (\d+)', stmt('S4'))
item('[S4] lap of blankStage5 of length 20; mine: first return 20 in 1..1000 (E11), closure and first return (E12)',
     m4 and m4.groups() == ('blankStage5', '20') and E[11] == 20 and E[12][0] == (True, True, True)
     and 'the complete first directed period of Gamma_5 has length 20' in ownflat)
def visit_rhs(lab, fld):
    s = stmt(lab)
    pre = '∀ x : Cell, visitCount %s x = ' % fld
    assert s.startswith(pre), lab
    return field('fun x => ' + s[len(pre):])
c4 = dict(E[7])
v4 = visit_rhs('S5', 'blankStage4')
item('[S5] visit counts of lap 4 (1 on the core, 0 elsewhere) = my counts (E7) on the box',
     all(v4(c) == c4.get(c, 0) for c in inner) and set(c4) == set(core))
c5 = dict(E[13][0])
v5 = visit_rhs('S6', 'blankStage5')
item('[S6] frozen stage-5 visit counts (2 core, 1 ring, 0 elsewhere) = my counts (E13) on the box',
     all(v5(c) == c5.get(c, 0) for c in inner) and E[13][1] == 16)
item('[S7] lapSymbols blankStage3 = blankStage4; mine: the counting rule on blankStage3 gives own4 (E3) and own4 = [D1]',
     stmt('S7') == 'lapSymbols blankStage3 = blankStage4' and E[3][0] is True and mine['own4'] == dbody('D1', 'blankStage4'))
item('[S8] lapSymbols blankStage4 = blankStage5; mine: the counting rule on own4 gives own5 (E8) and own5 = [D2]',
     stmt('S8') == 'lapSymbols blankStage4 = blankStage5' and E[8][0] is True and mine['own5'] == dbody('D2', 'blankStage5'))
item("[S9] lapIter 4 blank = blankStage4; mine (b): lapIter_succ' 3 blank gives sigma_4 = lapSymbols blankStage3",
     stmt('S9') == 'lapIter 4 blank = blankStage4' and "`lapIter_succ' 3 blank` (Returns.lean:112) gives sigma_4 = `lapSymbols blankStage3`" in ownflat)
item("[S10] lapIter 5 blank = blankStage5; mine (c): lapIter_succ' 4 blank gives sigma_5 = lapSymbols sigma_4",
     stmt('S10') == 'lapIter 5 blank = blankStage5' and "`lapIter_succ' 4 blank` gives sigma_5 = `lapSymbols sigma_4`" in ownflat)
item('[S11] V4 = core or ring; mine (E9): 16 cells, equal to V3 = the block on the box',
     stmt('S11') == '∀ x : Cell, visitedIter 4 blank emptyVisited x = true ↔ x ∈ blankCore ∨ x ∈ blankRing'
     and E[9][0] == 16 and E[9][2] is True and set(E[9][4]) == block)
item('[S12] V5 = core or ring; mine (E9): 16 cells, equal to V3 = the block on the box; (d) V_4 = V_5 = the block',
     stmt('S12') == '∀ x : Cell, visitedIter 5 blank emptyVisited x = true ↔ x ∈ blankCore ∨ x ∈ blankRing'
     and E[9][1] == 16 and E[9][3] is True and 'So V_4 = V_5 = the sixteen cells of the block, exactly' in ownflat)
odd = [c for c, _ in E[14]]
sec_f = ownflat[ownflat.index('## (f)'):ownflat.index('## (g)')]
flist = [(int(a), int(b)) for a, b in re.findall(r'\((-?\d+),(-?\d+)\)',
                                                 sec_f[sec_f.index('The exact finite list'):sec_f.index('(E14')])]
item('[S13] stage-5 odd cells = the ring; mine (E14): the odd cells of the box are the 12 ring cells; (f) lists blankRing',
     stmt('S13') == '∀ x : Cell, parity (lapIter 5 blank x) = 1 ↔ x ∈ blankRing'
     and set(odd) == set(ring) and len(odd) == 12 and flist == ring)
item('[S14] cells of Gamma_5 = core or ring; mine (E13): the 16 cells with a positive count are the block; (e) the same',
     stmt('S14') == '∀ x : Cell, GammaCell (lapIter 5 blank) x ↔ x ∈ blankCore ∨ x ∈ blankRing'
     and set(c5) == block and 'exactly the sixteen cells of the block' in sec_e)
item('[S15] every stage-5 odd cell is a cell of Gamma_5; mine: (g) the same statement, E14 counts 1, E17 second True',
     stmt('S15') == '∀ w : Cell, parity (lapIter 5 blank w) = 1 → GammaCell (lapIter 5 blank) w'
     and all(n == 1 for _, n in E[14]) and E[17][1] is True
     and 'YES: all stage-5 odd cells lie on Gamma_5: forall w, parity (sigma_5 w) = 1 -> GammaCell sigma_5 w.' in ownflat)
item('[S16] the target gives an odd own cell off Gamma (any sigma, V); mine (g): clause (d) and conjunct (a)2 at p.cell',
     stmt('S16') == ('∀ (σ : SymbolField) (V : Cell → Bool) (p : LatticeHalfEdge), AllOddCornerFreeResidual σ V p '
                     '→ parity (σ p.cell) = 1 ∧ ¬ GammaCell σ p.cell')
     and 'clause (d) at w = p.cell, s = p.side (p is curve-connected to itself) gives parity (sigma_5 p.cell) = 1' in ownflat
     and 'the SECOND conjunct of clause (a) at the same cell gives not GammaCell sigma_5 p.cell' in ownflat,
     'the fixed statement is general; my argument, written at stage 5, uses no stage-5 fact')
item('[S17] no p satisfies the target at stage 5; mine (g): contradiction for EVERY half-edge p',
     stmt('S17') == ('∀ p : LatticeHalfEdge, ¬ AllOddCornerFreeResidual (lapIter 5 blank) '
                     '(visitedIter 5 blank emptyVisited) p') and 'Exclusion, for EVERY half-edge p' in ownflat)
item('[S18] no BlankResidualOccurrence 5 p; mine (i): forall p, not BlankResidualOccurrence 5 p',
     stmt('S18') == '∀ p : LatticeHalfEdge, ¬ BlankResidualOccurrence 5 p'
     and 'B (no occurrence at stage 5): forall p, not BlankResidualOccurrence 5 p' in ownflat)
item('[S19] the lower bound 7 <= r; mine (i): an occurrence at an odd return r has r >= 7',
     stmt('S19') == '∀ (r : Nat) (p : LatticeHalfEdge), BlankResidualOccurrence r p → 7 ≤ r'
     and 'an occurrence at an odd return r has r >= 7' in ownflat)

# ---- 4. the sealed note (N0, N4) against my classification
nv = re.search(r'Expected verdict: \*\*(\w)', note).group(1)
mv = re.search(r'## \(i\) Expected verdict\s+(\w)', own).group(1)
item('verdict: mine %s, sealed note %s' % (mv, nv), mv == nv == 'B')
item('N0: every stage-5 odd cell lies on Gamma_5 (the simple complete exclusion); mine (g) YES',
     'EVERY odd cell of stage 5 lies on Γ₅ ([S15])' in note and 'YES: all stage-5 odd cells lie on Gamma_5' in ownflat)
item('N0: the carriers: (d) and the SECOND conjunct of StageAnchorFree at p itself; mine (i) the same',
     "the SECOND conjunct of `StageAnchorFree` at p itself" in note and
     "Carried by: clause (d) (all-oddness) together with the second conjunct of `StageAnchorFree` (off Gamma_5), both at "
     "p's own cell" in ownflat,
     'my classification adds an independent remark (conjuncts (a)1 and (a)2 at p.cell); the verdict does not use it')
item('N0: stage 4 = 1 on the whole block, all rotors left, core loop period 4, count 1 on the core; mine (b), (c) the same',
     '1 on the whole 4 × 4 block' in note and 'period 4' in note and 'T4 = `allLeft`' in ownflat
     and 'Visit count of EVERY cell in lap 4' in ownflat)
item('N0: stage 5 = 2 core / 1 ring / 0, frozen period 20 = the stage-2 trace, counts 2 and 1; mine (c), (e) the same',
     'the twenty-entry stage-2 trace ([S2], period 20, [S4])' in note and 'visit count 2 on the core, 1 on the ring' in note
     and '2 on each core cell (indices 0/4, 5/9, 10/14, 15/19), 1 on each ring cell, 0 at every other cell' in ownflat)
item('N0: V4 = V5 = the block, derived through visitedIter_succ\' not from the symbol support; mine (d) the same',
     "V₄ = V₅ = the 4 × 4 block" in note and 'Derived through the reviewed updates, not from the symbol support' in ownflat)
item('N0: the population is empty, no condition table, no stage-6 work; mine (h): NONE, no candidate at all',
     'EMPTY: there is no candidate population' in note and 'NONE. There is no candidate at all' in ownflat)
item('N0: not checked - not needed: the lookahead conjuncts, line, half-plane, corners; mine (g)/(i): not used',
     'mirror-line avoidance, the upper-half-plane condition and corner-freeness' in note
     and 'Not used: (b), (c), (e), (a)3, (a)4.' in ownflat,
     'the note also lists the first conjunct (visited) as not needed; my (i) uses it only in the independent remark')
item('N4 probe results (returns at 4, 4, 20; the box odd cells are ring cells, none of count 0) = my E1, E5, E11, E14',
     'returns at 4 and 8, at 4 and 8, at 20 and 40' in note and E[1] == 4 and E[5] == 4 and E[11] == 20
     and all(n > 0 for _, n in E[14]))
n_ok = sum(1 for _, ok in results if ok)
print('SUMMARY: %d items, %d agree, %d differ' % (len(results), n_ok, len(results) - n_ok))
sys.exit(0 if n_ok == len(results) else 1)
