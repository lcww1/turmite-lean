"""Mechanical reconciliation (Phase A, step 3b of the brief) of the agent's blind Phase-0 derivation (own_classification.md,
own_eval.lean, own_eval.out; hashed in Phase 0) with the fixed statements (statements_s11.md) and the orchestrating
session's sealed note (sealed_note.md, N0). Adapted by the m6-stage11-residual-components agent from OLD/reconcile.py (the
m6-stage9-residual-components agent's script). Reads files only; writes nothing; prints one line per item -- AGREE (same
content), FORM (same content, different form; the form difference is named) or DIFFER -- and a summary; exit 0 iff no item
DIFFERs.
The only cell computations are Python transliterations, on explicit boxes or at the 64 explicit candidate half-edges, of
the two fixed field definitions [D1], [D6], of the agent's two scratch fields own10, own11, and of the frozen stage-11 tile
rule (rotor from the symbol of [D6], tile from rotor and checkerboard colour; `cross` and the tile mate) used to list the
three entries of [D9] `stage11Nearby`; everything else compares text and the recorded outputs of the Phase-0 scratch
evaluation. Nothing about any stage beyond 11 is formed, and no lap is applied to the stage-11 field.
Usage: python3 -I reconcile.py <own_classification.md> <own_eval.lean> <own_eval.out> <statements_s11.md> <sealed_note.md>"""
import ast, hashlib, re, sys
from collections import Counter

own_p, ev_p, out_p, st_p, note_p = sys.argv[1:6]
EARLY = '/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Parity/BlankEarlyStages.lean'
B89 = '/Users/liamwelsh/Claude/turmite-lean/TurmiteLean/Parity/BlankStage89.lean'
SHA = [(own_p, 'cf9e81ff2273070c72259b37224a37c72c5200e669db6bf9d6a46b0eb23f3beb'),
       (ev_p, '29e3d78acfcec469f37a8b5644b1bbb3ce1a4036eef35d6fc1db6916cb82b585'),
       (out_p, '108dcc4348b1965cd8cb1b98eae5b444e86e1c458819db5e0d4c1e6341b61b12'),
       (st_p, '732a62437b4c025ca82662da337568db522c9eb5062ff7ddafae5a8990fad3d1'),
       (note_p, 'e4fd57c02f3e00394dc5155e44f217b88c50a88921006be8d48232580976c9a2')]
raw = {}
for p, h in SHA:
    raw[p] = open(p, 'rb').read()
    assert hashlib.sha256(raw[p]).hexdigest() == h, ('sha256 mismatch', p)
print('inputs verified by sha256:', ', '.join(h[:12] for _, h in SHA))
def norm(s):
    return ' '.join(s.replace('−', '-').replace('’', "'").replace('—', '-').split())
own = raw[own_p].decode('utf-8')
ownflat = norm(own)
ev = raw[ev_p].decode('utf-8')
out = raw[out_p].decode('utf-8')
st = raw[st_p].decode('utf-8')
note = norm(raw[note_p].decode('utf-8'))
early = open(EARLY, encoding='utf-8').read()
b89 = open(B89, encoding='utf-8').read()

results = []
def item(name, ok, detail='', form=None):
    kind = ('FORM  ' if form else 'AGREE ') if ok else 'DIFFER'
    results.append((name, bool(ok), bool(form)))
    print(kind + ' ' + name + ((' :: form: ' + form) if (form and ok) else '') + ((' :: ' + detail) if detail else ''))

# ---- the reviewed explicit lists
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
east = cells_of(lean_list('blankEast', b89))
assert len(core) == 4 and len(ring) == 12 and len(east) == 4
block = set(core) | set(ring)
AXIS = ((0, 0), 'south')

# ---- the fixed blocks
blocks = {lab: (name, body) for lab, name, body in
          re.findall(r'\*\*\[((?:D|S)\d+)\] ([A-Za-z0-9_]+)\*\*\n\n```lean\n(.*?)\n```', st, flags=re.S)}
item('fixed statements file: 9 definitions [D1]-[D9] and 21 statements [S1]-[S21]',
     sorted(blocks) == sorted(['D%d' % k for k in range(1, 10)] + ['S%d' % k for k in range(1, 22)]), str(len(blocks)))
def stmt(lab):
    b = blocks[lab][1]
    assert b.startswith('(') and b.endswith(' : Prop)'), lab
    return b[1:-len(' : Prop)')]
def dbody(lab, name, typ):
    b = blocks[lab][1]
    pre = 'def %s : %s := ' % (name, typ)
    assert blocks[lab][0] == name and b.startswith(pre), lab
    return b[len(pre):]
D2 = hes_of(dbody('D2', 'blankLap10Trace', 'List LatticeHalfEdge'))
D3 = cells_of(dbody('D3', 'blankThree11', 'List Cell'))
D4 = cells_of(dbody('D4', 'blankTwo11', 'List Cell'))
D5 = cells_of(dbody('D5', 'blankOne11', 'List Cell'))
D7 = hes_of(dbody('D7', 'blankStage11Trace', 'List LatticeHalfEdge'))
D8 = cells_of(dbody('D8', 'blankOff11', 'List Cell'))
D9 = dbody('D9', 'stage11Nearby', 'LatticeHalfEdge → List LatticeHalfEdge')
assert len(D2) == 44 and len(D7) == 20

# ---- my scratch definitions in own_eval.lean
def own_def(name):
    m = re.search(r'^def %s : [^:=]+ :=\s*(.*?)\n(?=\n|/--|def |--|#eval)' % name, ev, flags=re.S | re.M)
    assert m, name
    return ' '.join(m.group(1).split())
mine = {n: own_def(n) for n in ('ownThree', 'ownTwo', 'ownOuter18', 'ownOne', 'own10', 'own11', 'ownTrace10',
                                'ownTrace11', 'ownCandidates')}
outer18 = cells_of(mine['ownOuter18'])
assert mine['ownOne'].endswith('++ ownOuter18'), mine['ownOne']
ownOne = cells_of(mine['ownOne'].split('++')[0]) + outer18
ownThree, ownTwo, ownCand = cells_of(mine['ownThree']), cells_of(mine['ownTwo']), cells_of(mine['ownCandidates'])
ownT10, ownT11 = hes_of(mine['ownTrace10']), hes_of(mine['ownTrace11'])

# ---- transliteration of `fun x => if C then n else ...` (only the shapes of [D1], [D6], own10, own11)
def cond(e):
    e = e.strip()
    m = re.fullmatch(r'if (.+?) then (\d+) else (.+)', e)
    if m:
        c = m.group(1).replace(' ∈ ', ' in ').replace(' ∨ ', ' or ')
        assert re.fullmatch(r'[a-zA-Z0-9 ]+', c), c
        return '(%s if (%s) else %s)' % (m.group(2), c, cond(m.group(3)))
    assert re.fullmatch(r'\d+', e), e
    return e
ENV = {'blankCore': set(core), 'blankRing': set(ring), 'blankEast': set(east), 'blankThree11': set(D3),
       'blankTwo11': set(D4), 'blankOne11': set(D5), 'ownThree': set(ownThree), 'ownTwo': set(ownTwo),
       'ownOne': set(ownOne)}
def field(text):
    m = re.fullmatch(r'fun x => (.*)', text.strip())
    assert m, text
    return eval('lambda x: ' + cond(m.group(1)), dict(ENV))
def box(lo, hi):
    return [(x, y) for x in range(lo, hi + 1) for y in range(lo, hi + 1)]
inner = box(-8, 7)
big = box(-30, 30)
f10 = field(dbody('D1', 'blankStage10', 'SymbolField'))
f11 = field(dbody('D6', 'blankStage11', 'SymbolField'))
g10, g11 = field(mine['own10']), field(mine['own11'])

# ---- 1. the definitions against my scratch definitions
item('[D1] blankStage10 vs my own10, on the box [-30, 30]^2 (3721 cells)', all(f10(c) == g10(c) for c in big),
     form='[D1] splits core and ring into two ifs, own10 uses one disjunction')
item('[D1] is 0 on blankEast, 2 on the 12 block cells off blankEast, 0 at every other cell of the box',
     all(f10(c) == (0 if c in set(east) else 2 if c in block else 0) for c in big) and len(block - set(east)) == 12)
item('[D2] blankLap10Trace vs my ownTrace10: entry by entry, in order (44 entries)', D2 == ownT10, str(len(D2)))
item('[D3] blankThree11 vs my ownThree as sets', set(D3) == set(ownThree) and len(D3) == len(ownThree) == 4,
     form='a different order: %s vs %s' % (D3, ownThree) if D3 != ownThree else None)
item('[D4] blankTwo11 vs my ownTwo as sets', set(D4) == set(ownTwo) and len(D4) == len(ownTwo) == 2,
     form='a different order: %s vs %s' % (D4, ownTwo) if D4 != ownTwo else None)
item('[D5] blankOne11 vs my ownOne (= (1,0), (1,-1) ++ ownOuter18) as sets',
     set(D5) == set(ownOne) and len(D5) == len(ownOne) == 20, form='a different order' if D5 != ownOne else None)
item('[D6] blankStage11 vs my own11, on the box [-30, 30]^2', all(f11(c) == g11(c) for c in big))
item('[D7] blankStage11Trace vs my ownTrace11: entry by entry, in order (20 entries)', D7 == ownT11, str(len(D7)))
item('[D8] blankOff11 vs my ownCandidates as sets', set(D8) == set(ownCand) and len(D8) == len(ownCand) == 16,
     form='a different order' if D8 != ownCand else None)
item('[D9] stage11Nearby p = [cross p, cross (I p), cross (I (cross p))] (I the internal matching of the stage-11 tiling)',
     D9 == 'fun p => [cross p, cross ((tiling blankStage11).internal p), cross ((tiling blankStage11).internal (cross p))]',
     form='no counterpart in my derivation: I reached an even cell as the cell of Q^n p, n in {1, 2, 3} '
          '(connected_power); see the [S16]-[S18] items')

# ---- 2. the recorded Phase-0 outputs E1-E20
msgs = []
for line in out.split('\n'):
    if not line:
        continue
    if line.startswith(' '):
        msgs[-1] += '\n' + line
    else:
        msgs.append(line)
item('own_eval.out holds 20 outputs (E1-E20)', len(msgs) == 20, str(len(msgs)))
def lit(s):
    s = re.sub(r'TurmiteLean\.Side\.(\w+)', r"'\1'", s)
    s = re.sub(r'\bsome \(', '(', s)
    s = re.sub(r'\bsome (\d+)', r'\1', s)
    s = re.sub(r'\btrue\b', 'True', s)
    s = re.sub(r'\bfalse\b', 'False', s)
    return ast.literal_eval(s)
E = {k + 1: lit(m) for k, m in enumerate(msgs)}

# ---- 3. the fixed statements against my derivation and outputs
item('[S1] lapSymbols blankStage9 = blankStage10; mine: the counting rule on blankStage9 (L = 4) gives own10 (E3), own10 = '
     '[D1]; E3 lists exactly the 12 block cells off blankEast, value 2',
     stmt('S1') == 'lapSymbols blankStage9 = blankStage10' and E[3][0] is True
     and set(c for c, _ in E[3][1]) == block - set(east) and all(v == 2 for _, v in E[3][1]))
item("[S2] lapIter 10 blank = blankStage10; mine (b): lapIter_succ' 9 blank gives sigma_10 = lapSymbols blankStage9",
     stmt('S2') == 'lapIter 10 blank = blankStage10'
     and "`lapIter_succ' 9 blank` (Returns.lean:112) gives sigma_10 = `lapSymbols sigma_9` = `lapSymbols blankStage9`"
     in ownflat)
m = re.fullmatch(r'\(List\.range (\d+)\)\.map \(itinerary (\w+)\) = (\w+) \+\+ \[axisEdge\]', stmt('S3'))
item('[S3] indices 0-44 of the stage-10 itinerary are blankLap10Trace ++ [axisEdge]; mine (E6): the same listing, evaluated',
     m and m.groups() == ('45', 'blankStage10', 'blankLap10Trace') and E[6][1] is True and E[6][2] == 44)
item('[S4] lap of blankStage10 of length 44; mine: first return 44 in 1..1000 (E5), closure and first return (E6)',
     stmt('S4') == '∃ lap : Lap blankStage10, lap.length = 44' and E[5] == 4 * 11 and E[6][0] == (True, True, True))
c10 = Counter(c for c, _ in D2)
item('[S5] visit count = the count in the cell list of [D2]; mine (E7): the same counts at every cell of the box with a '
     'positive count, 34 cells, 10 of them twice, sum 44; every period cell in the box',
     stmt('S5') == '∀ x : Cell, visitCount blankStage10 x = (blankLap10Trace.map HalfEdge.cell).count x'
     and dict(E[7][0]) == dict(c10) and E[7][1] == 34 == len(c10) and E[7][2] == 10 and E[7][3] == 44 and E[7][4] is True
     and set(E[7][5]) == {c for c, k in c10.items() if k == 2},
     form='[S5] states the count in the cell list of the period; my (c) also wrote it as a case table')
item('[S6] lapSymbols blankStage10 = blankStage11; mine: the counting rule on own10 (L = 44) gives own11 (E8), own11 = [D6]',
     stmt('S6') == 'lapSymbols blankStage10 = blankStage11' and E[8][0] is True
     and dict(E[8][1]) == {c: f11(c) for c in inner if f11(c) != 0} and E[8][2] is True)
item("[S7] lapIter 11 blank = blankStage11; mine (c): lapIter_succ' 10 blank gives sigma_11 = lapSymbols sigma_10",
     stmt('S7') == 'lapIter 11 blank = blankStage11'
     and "`lapIter_succ' 10 blank` gives sigma_11 = `lapSymbols sigma_10`" in ownflat)
m = re.fullmatch(r'\(List\.range (\d+)\)\.map \(itinerary (\w+)\) = (\w+) \+\+ \[axisEdge\]', stmt('S8'))
item('[S8] indices 0-20 of the frozen stage-11 itinerary are blankStage11Trace ++ [axisEdge]; mine (E12): evaluated',
     m and m.groups() == ('21', 'blankStage11', 'blankStage11Trace') and E[12][1] is True and E[12][2] == 20)
item('[S9] lap of blankStage11 of length 20; mine: first return 20 in 1..1000 (E11), closure and first return (E12)',
     stmt('S9') == '∃ lap : Lap blankStage11, lap.length = 20' and E[11] == 20 and E[12][0] == (True, True, True))
c11 = Counter(c for c, _ in D7)
item('[S10] frozen stage-11 visit count = the count in the cell list of [D7]; mine (E13): the same counts, 18 cells, 2 twice',
     stmt('S10') == '∀ x : Cell, visitCount blankStage11 x = (blankStage11Trace.map HalfEdge.cell).count x'
     and dict(E[13][0]) == dict(c11) and E[13][1] == 18 == len(c11) and E[13][2] == 2 and E[13][3] is True)
item('[S11] V10 = core or ring; mine (E9): 16 cells, equal to V9 = the block on the box; (d) the same',
     stmt('S11') == '∀ x : Cell, visitedIter 10 blank emptyVisited x = true ↔ x ∈ blankCore ∨ x ∈ blankRing'
     and E[9][0] == 16 and E[9][2] is True and 'So V_10 = the sixteen cells of the block, exactly' in ownflat)
v11 = block | set(c10)
item('[S12] V11 = core or ring or the cells of [D2]; mine (E9): 34 cells, the cells off V9 are ownOuter18 = the cells of '
     '[D2] off the block',
     stmt('S12') == ('∀ x : Cell, visitedIter 11 blank emptyVisited x = true ↔ x ∈ blankCore ∨ x ∈ blankRing ∨ '
                     'x ∈ blankLap10Trace.map HalfEdge.cell')
     and E[9][1] == 34 == len(v11) and E[9][3] is True and set(E[9][4]) == set(c10) - block == set(outer18),
     form='[S12] names the cell list of [D2]; my (d) names the block and my list outer18')
odd11 = {c for c in inner if f11(c) % 2 == 1}
item('[S13] odd cells = blankThree11 or blankOne11; mine (E14): the 24 odd cells of the box',
     stmt('S13') == '∀ x : Cell, parity (lapIter 11 blank x) = 1 ↔ x ∈ blankThree11 ∨ x ∈ blankOne11'
     and {c for c, _, _ in E[14][0]} == set(D3) | set(D5) == odd11 and E[14][1] == 24)
item('[S14] cells of Gamma_11 = the cells of [D7]; mine (E13): the 18 cells with a positive count',
     stmt('S14') == '∀ x : Cell, GammaCell (lapIter 11 blank) x ↔ x ∈ blankStage11Trace.map HalfEdge.cell'
     and {c for c, _ in E[13][0]} == set(c11))
item('[S15] odd and off Gamma_11 iff in blankOff11; mine (E15): the 16 cells, equal to ownCandidates',
     stmt('S15') == '∀ x : Cell, (parity (lapIter 11 blank x) = 1 ∧ ¬ GammaCell (lapIter 11 blank) x) ↔ x ∈ blankOff11'
     and set(E[15][0]) == set(D8) == odd11 - set(c11) and E[15][1] == 16 and E[15][2] is True and E[15][3] is True)

# ---- [S16]-[S18] against my (g): the entries of stage11Nearby by the transliterated frozen stage-11 tile rule
NB = {'north': (0, 1), 'east': (1, 0), 'south': (0, -1), 'west': (-1, 0)}
OPP = {'north': 'south', 'south': 'north', 'east': 'west', 'west': 'east'}
MATE = {'neSw': {'north': 'east', 'east': 'north', 'south': 'west', 'west': 'south'},
        'nwSe': {'north': 'west', 'west': 'north', 'south': 'east', 'east': 'south'}}
def tile(c):
    odd = (c[0] + c[1]) % 2 == 1
    left = f11(c) < 2
    return ('nwSe' if odd else 'neSw') if left else ('neSw' if odd else 'nwSe')
def cross(p):
    (x, y), s = p
    return ((x + NB[s][0], y + NB[s][1]), OPP[s])
def internal(p):
    c, s = p
    return (c, MATE[tile(c)][s])
def nearby(p):
    return [cross(p), cross(internal(p)), cross(internal(cross(p)))]
cand = [(c, s) for c in D8 for s in ('north', 'east', 'south', 'west')]
first = {}
for p in cand:
    ev_ = [k for k, q in enumerate(nearby(p)) if f11(q[0]) % 2 == 0]
    first[p] = ev_[0] if ev_ else None
E18 = {(c, s): (n, cell) for c, s, n, cell in E[18][1]}
item('[S17] for each of the 64 half-edges at blankOff11 one entry of stage11Nearby has an even cell (transliteration); '
     'mine (E18): each of the 64 has an even cell at Q^n p, n in {1, 2, 3}',
     all(first[p] is not None for p in cand) and E[18][0] is True and len(E18) == 64 and set(E18) == set(cand))
item('[S16]-[S18] vs my route: my E18 even cell of each of the 64 is the cell of one of its three stage11Nearby entries',
     all(E18[p][1] in [q[0] for q in nearby(p)] for p in cand),
     form='I connect p to the cell of Q^n p by connected_power along the directed orbit; [D9]/[S16] connect p to three '
          'half-edges by one to three constructor steps of the curve graph; my scratch also certified the complete '
          'components (18 four-arc loops; E16, E17), which the fixed statements do not need')
split = Counter(first[p] for p in cand)
pos2 = sorted((p, nearby(p)[2][0]) for p in cand if first[p] == 2)
note8 = {(((-3, -3), 'north'), (-2, -2)), (((-3, -3), 'east'), (-2, -2)), (((-3, 2), 'east'), (-2, 1)),
         (((-3, 2), 'south'), (-2, 1)), (((2, -3), 'north'), (1, -2)), (((2, -3), 'west'), (1, -2)),
         (((2, 2), 'south'), (1, 1)), (((2, 2), 'west'), (1, 1))}
item("the note's split by the position of the first even entry (34 / 22 / 8) and its eight position-2 half-edges, against "
     'this transliteration (a Lean evaluation with the fixed definitions follows after the build)',
     split == Counter({0: 34, 1: 22, 2: 8}) and set(pos2) == note8
     and 'at position 0 (the cell across p\'s own side) for 34 of them, at position 1 for 22 and at position 2 for 8' in note,
     'split %s' % dict(sorted(split.items())))
item('every even cell met is of symbol 0 (note) / (E17: every even loop cell has symbol 0)',
     all(f11(q[0]) == 0 for p in cand for q in nearby(p) if f11(q[0]) % 2 == 0)
     and all(sym == 0 for _, _, cells in E[17][1] for (c, sym, par, v, k) in cells if par == 0))
item('[S18], [S19], [S20], [S21] statements; mine (i): verdict B, the exclusion by clause (d) at p\'s own cell (own-cell '
     'lemma) and at an even cell of K(p); the symbolic bound 13 <= r',
     stmt('S18') == ('∀ p : LatticeHalfEdge, parity (lapIter 11 blank p.cell) = 1 → ¬ GammaCell (lapIter 11 blank) p.cell → '
                     '∃ (w : Cell) (s : Side), (tiling (lapIter 11 blank)).CurveConnected p ⟨w, s⟩ ∧ '
                     'parity (lapIter 11 blank w) = 0')
     and stmt('S19') == ('∀ p : LatticeHalfEdge, ¬ AllOddCornerFreeResidual (lapIter 11 blank) '
                         '(visitedIter 11 blank emptyVisited) p')
     and stmt('S20') == '∀ p : LatticeHalfEdge, ¬ BlankResidualOccurrence 11 p'
     and stmt('S21') == '∀ (r : Nat) (p : LatticeHalfEdge), BlankResidualOccurrence r p → 13 ≤ r'
     and 'B (no occurrence at stage 11): forall p, not BlankResidualOccurrence 11 p' in ownflat
     and 'an occurrence at a return r has 13 <= r' in ownflat)

# ---- 4. the sealed note (N0) against my classification
nv = re.search(r'Expected verdict: \*\*(\w)', note).group(1)
mv = re.search(r'## \(i\) Expected verdict\s+(\w)', own).group(1)
item('verdict: mine %s, sealed note %s' % (mv, nv), mv == nv == 'B')
item('N0: the own-cell shortcut FAILS at stage 11 (sixteen odd cells off Gamma_11); mine (g)1 the same',
     'The own-cell shortcut FAILS at stage 11: sixteen odd cells lie off Γ₁₁' in note
     and 'The own-cell lemma does NOT settle stage 11: 16 stage-11 odd cells lie off Gamma_11' in ownflat)
item('N0: the 64 half-edges are a complete candidate presentation, each treated by itself, no identification; mine (g)2',
     'so the 64 half-edges at those cells are a complete candidate presentation, and each of the 64 is treated by itself' in note
     and 'no identification of duplicate representatives or of mirror-related components is made or needed' in note
     and 'No identification of duplicate representatives and no mirror identification is used' in ownflat)
item('N0: the gate is NOT reached, lap 11 is not applied; mine (h) the same',
     "the commission's stage-12 gate is NOT reached: lap 11 is not applied" in note
     and "The gate of the commission's section 3 is NOT reached: lap 11 is not applied" in ownflat)
item('N0: stage 10 is 0 on blankEast (3 + 1), 2 on the other twelve block cells, 0 elsewhere; rotors right on the twelve; '
     'mine (b) the same',
     'σ₁₀ is 0 on `blankEast` (3 + 1 = 0 in `Fin 4`), 2 on the other twelve cells of the block' in note
     and '(3 : Fin 4) + increment 1 = 0' in ownflat and 'the value 2 on the twelve block cells off east' in ownflat
     and E[4] == (True, 12))
box32 = {(x, y) for x in range(-3, 3) for y in range(-3, 3)}
item('N0: lap 10 returns at 44; its 34 cells = the box [-3, 2]^2 without (2, -1) and (2, 0); mine (c) the same',
     'first returns at 44' in note and 'the 34 cells are the box [-3, 2] × [-3, 2] without (2, -1) and (2, 0)' in note
     and set(c10) == box32 - {(2, -1), (2, 0)} and 'not (2,0), not (2,-1)' in ownflat)
twice_note = {(0, 0), (0, -1), (-2, -2), (-2, 1), (-1, -2), (-1, 1), (0, -2), (0, 1), (1, -2), (1, 1)}
item('N0: the ten cells passed twice by lap 10; mine (E7) the same ten',
     set(E[7][5]) == twice_note and 'Ten cells are passed twice' in note)
item('N0: stage 11 = 3 on blankThree11, 2 on blankTwo11, 1 on blankOne11, 0 elsewhere; eight visited cells of symbol 0; '
     'rotors right on six cells; mine (c), (d), (e) the same',
     'eight VISITED cells carry the symbol 0 at stage 11' in note and 'the eight block cells of symbol 0 are visited' in ownflat
     and len({c for c in v11 if f11(c) == 0}) == 8 and E[10] == (True, 6))
item('N0: the frozen stage-11 period 20, 18 cells, (0, 0) and (0, -1) twice; mine (e) the same',
     'first return at 20; its 20 entry half-edges lie in 18 distinct cells, (0, 0) and (0, -1) twice' in note
     and {c for c, k in c11.items() if k == 2} == {(0, 0), (0, -1)} and len(c11) == 18)
on8_note = set(D3) | {(-3, -1), (-3, 0), (1, -1), (1, 0)}
item('N0: eight odd cells ON Gamma_11 (blankThree11 and (-3,-1), (-3,0), (1,-1), (1,0)); mine (f) the same eight',
     odd11 & set(c11) == on8_note and len(on8_note) == 8)
item('N0: the sixteen off cells carry the symbol 1, lie outside the block and are visited (V11); mine (f), (d) the same',
     all(f11(c) == 1 and c not in block and c in v11 for c in D8))
item('N0: not checked - not needed: (a)1, (a)2 beyond own cell, (a)3, (a)4, mirror line, half-plane, corners; mine: the same '
     'clauses unused',
     'Not checked — not needed for exclusion: the first conjunct of `StageAnchorFree`'.replace('—', '-') in note
     and 'Not used: (a)1 anywhere and (a)2 beyond p\'s own cell' in ownflat
     and '| (b) mirror-line avoidance, `MeetsLine` | not checked--not needed for exclusion | -- |' in ownflat,
     form="my scratch ALSO evaluated (a)1 and (a)2 on the 18 loops as an alternative (E17, E19; not used); the note and "
          "the fixed statements do not evaluate them")
item('N0: [S21] 13 <= r is a symbolic lower bound only; mine (i) the same',
     'any occurrence has 13 ≤ r' in note and 'authorises no evaluation of stage 13' in ownflat)
n_ok = sum(1 for _, ok, _ in results if ok)
n_form = sum(1 for _, ok, f in results if ok and f)
print('SUMMARY: %d items, %d agree (%d of them FORM: same content, different form), %d differ'
      % (len(results), n_ok, n_form, len(results) - n_ok))
sys.exit(0 if n_ok == len(results) else 1)
