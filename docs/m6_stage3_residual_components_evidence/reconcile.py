"""Mechanical reconciliation of the agent's blind classification (own_classification.md, read-only) with the fixed
definitions of statements_s9.md and the sealed note's table (sealed_note.md, N0).
Usage: python3 -I reconcile.py <own_classification.md> <statements_s9.md> <sealed_note.md>
Prints AGREE / DIFFER per item and a summary; exit 0 if everything agrees, 1 otherwise."""
import hashlib, re, sys

own_p, st_p, note_p = sys.argv[1:4]
OWN_SHA = '378c463125a335341e884642a5a4a196c3abd0afcc5a8f5d72d5e89aa116d666'
ST_SHA = '77c8664d008ee5dfc712638870c0a4f0ace26201da55ab1558bf0b054f9d8508'
NOTE_SHA = '6590173585f96b67f00733e2346ecc4fe795c1e2145315c4a126e53855e873f5'
raw = {k: open(p, 'rb').read() for k, p in (('own', own_p), ('st', st_p), ('note', note_p))}
assert hashlib.sha256(raw['own']).hexdigest() == OWN_SHA, 'own_classification sha256'
assert hashlib.sha256(raw['st']).hexdigest() == ST_SHA, 'statements sha256'
assert hashlib.sha256(raw['note']).hexdigest() == NOTE_SHA, 'sealed note sha256'
own = raw['own'].decode('utf-8')
st = raw['st'].decode('utf-8')
note = raw['note'].decode('utf-8').replace('−', '-')

results = []
def item(name, ok, detail=''):
    results.append((name, ok))
    print(('AGREE  ' if ok else 'DIFFER ') + name + ((' :: ' + detail) if detail else ''))

SIDE = {'N': 'north', 'E': 'east', 'S': 'south', 'W': 'west'}
def cell(s):
    a, b = s.strip('()').split(',')
    return (int(a), int(b))

# ---- 1. my classification: components (section (d)), corner cells (c), table (g), mirror (f), inner (f), verdict (i)
sec_d = own[own.index('## (d)'):own.index('## (e)')]
bul = re.split(r'\n- (?=C\d+ rep)', '\n' + sec_d)
mine = {}
for b in bul[1:]:
    b = ' '.join(b.split())
    m = re.match(r'C(\d+) rep <(\(-?\d+,-?\d+\)),([NESW])>: (.*?) \| (.*?); cells (.*?); vertex', b)
    assert m, b[:80]
    i = int(m.group(1))
    hes = re.findall(r'(\(-?\d+,-?\d+\))([NESW])', m.group(4) + ' ' + m.group(5))
    cells = re.findall(r'\(-?\d+,-?\d+\)', m.group(6))
    mine[i] = {'rep': (cell(m.group(2)), SIDE[m.group(3)]),
               'hes': frozenset((cell(c), SIDE[s]) for c, s in hes),
               'cells': frozenset(cell(c) for c in cells)}
item('own: twelve components parsed, eight half-edges and four cells each', len(mine) == 12 and all(
    len(v['hes']) == 8 and len(v['cells']) == 4 for v in mine.values()), str(len(mine)))
sec_c = own[own.index('## (c)'):own.index('## (d)')]
mc = re.search(r'block corners:\s*(.*?)\(E13', ' '.join(sec_c.split()))
own_corners = {}
for c, s1, s2 in re.findall(r'\((-?\d+, -?\d+)\) (north|east|south|west) \+ (north|east|south|west)', mc.group(1)):
    own_corners[cell(c.replace(' ', ''))] = frozenset([s1, s2])
own_v3 = frozenset((x, y) for x in range(-2, 2) for y in range(-2, 2))
assert 'the sixteen cells of [-2, 1] x [-2, 1]' in ' '.join(sec_c.split())
sec_g = own[own.index('## (g)'):own.index('## (h)')]
tab = {}
for row in re.findall(r'^\| (\d+) \| (.*?) \|$', sec_g, flags=re.M):
    i = int(row[0])
    f = [x.strip() for x in row[1].split(' | ')]
    assert len(f) == 6, row
    tab[i] = {'allodd': f[0][0], 'visited': f[1][0], 'offgamma': f[2][0], 'notml': f[3][0], 'above': f[4][0],
              'cornerfree': f[5][0], 'cornercell': (cell(re.search(r'\(-?\d+,-?\d+\)', f[5]).group(0)) if f[5][0] == 'F' else None),
              'cornersides': (frozenset(SIDE[x] for x in re.search(r'([NESW])\+([NESW])', f[5]).groups()) if f[5][0] == 'F' else None),
              'oddbad': [cell(x) for x in re.findall(r'\(-?\d+,-?\d+\)', f[0])]}
item('own: table (g) has twelve rows', sorted(tab) == list(range(12)))
sec_f = ' '.join(own[own.index('## (f)'):own.index('## (g)')].split())
pairs = re.findall(r'C(\d+) <-> C(\d+)', sec_f)
own_mirror = {}
for a, b in pairs:
    own_mirror[int(a)] = int(b); own_mirror[int(b)] = int(a)
selfm = re.search(r'C(\d+) and C(\d+) are their own mirror images', sec_f)
for x in selfm.groups():
    own_mirror[int(x)] = int(x)
item('own: mirror map total on the twelve', sorted(own_mirror) == list(range(12)))
inner_own = set(int(x) for x in re.search(r'C(\d+), C(\d+), C(\d+), C(\d+) each SHARE A CELL', sec_f).groups())
own_verdict = re.search(r'## \(i\) Expected verdict\s*\n\s*\n(\w)', own).group(1)

# ---- 2. the fixed definitions (statements_s9.md), extracted by regex and evaluated by a mechanical transliteration
def block(label):
    m = re.search(r'\*\*\[' + label + r'\] (\w+)\*\*\n\n```lean\n(.*?)\n```', st, flags=re.S)
    return m.group(1), m.group(2)
def lean_to_py(expr):
    e = expr.replace('⟨', '(').replace('⟩', ')')
    e = re.sub(r'Side\.(north|east|south|west)', r"'\1'", e)
    e = re.sub(r'\bc\.1\b', 'c[0]', e)
    e = re.sub(r'\bc\.2\b', 'c[1]', e)
    return e
def body(label, prefix):
    _, b = block(label)
    assert b.startswith(prefix), (label, b[:60])
    return ' '.join(b[len(prefix):].split())
loopHalfEdges = eval('lambda c: ' + lean_to_py(body('D2', 'def loopHalfEdges (c : Cell) : List LatticeHalfEdge :=')))
loopCells = eval('lambda c: ' + lean_to_py(body('D3', 'def loopCells (c : Cell) : List Cell :=')))
inner = eval(lean_to_py(body('D4', 'def stage3InnerAnchors : List Cell :=')))
outer = eval(lean_to_py(body('D5', 'def stage3OuterAnchors : List Cell :=')))
assert body('D6', 'def stage3Anchors : List Cell :=') == 'stage3InnerAnchors ++ stage3OuterAnchors'
anchors = inner + outer
mirrorAnchor = eval('lambda c: ' + lean_to_py(body('D7', 'def mirrorAnchor (c : Cell) : Cell :=')))
corners = eval(lean_to_py(body('D8', 'def stage3Corners : List Cell :=')))
even = eval(lean_to_py(body('D9', 'def stage3EvenCells : List (Cell × Cell) :=')))
cornercells = eval(lean_to_py(body('D10', 'def stage3CornerCells : List (Cell × Cell × Side × Side) :=')))
cornerfree = eval(lean_to_py(body('D11', 'def stage3CornerFreeAnchors : List Cell :=')))

# match each fixed anchor with one of my components by the half-edge SET
match = {}
for c in anchors:
    hs = frozenset(loopHalfEdges(c))
    ids = [i for i, v in mine.items() if v['hes'] == hs]
    match[c] = ids[0] if len(ids) == 1 else None
    item('component of anchor %s: loopHalfEdges = half-edge set of my C%s' % (c, ids), len(ids) == 1)
    if len(ids) == 1:
        v = mine[ids[0]]
        item('  loopCells %s = my cell set of C%d' % (c, ids[0]), frozenset(loopCells(c)) == v['cells'])
        item('  my representative %s lies in loopHalfEdges %s' % (v['rep'], c), v['rep'] in hs)
item('anchors <-> my components is a bijection (12)', sorted(i for i in match.values() if i is not None) == list(range(12)))
item('inner anchors = my components sharing a cell with the origin component',
     set(match[c] for c in inner) == inner_own, str(sorted(match[c] for c in inner)))
for c in anchors:
    item('mirror of anchor %s: mirrorAnchor = %s, my mirror partner of C%d = C%d' % (c, mirrorAnchor(c), match[c], own_mirror[match[c]]),
         match[mirrorAnchor(c)] == own_mirror[match[c]])
item('stage3Corners = my corner cells of V3 (as sets)', frozenset(corners) == frozenset(own_corners), str(sorted(own_corners)))
for (a, w) in even:
    i = match[a]
    item('even cell %s of anchor %s is a parity-0 cell of my C%d (my table (g) lists it as offending)' % (w, a, i),
         w in mine[i]['cells'] and not (-2 <= w[0] <= 1 and -2 <= w[1] <= 1 and (w[0] in (-2, 1) or w[1] in (-2, 1))) and w in tab[i]['oddbad'])
for (a, w, s, t) in cornercells:
    i = match[a]
    item('corner (%s, %s, %s, %s): my C%d corner cell %s sides %s' % (a, w, s, t, i, tab[i]['cornercell'], sorted(tab[i]['cornersides'] or [])),
         tab[i]['cornerfree'] == 'F' and tab[i]['cornercell'] == w and tab[i]['cornersides'] == frozenset([s, t])
         and own_corners.get(w) == frozenset([s, t]))
item('stage3CornerFreeAnchors = anchors of my corner-free components',
     frozenset(match[c] for c in cornerfree) == frozenset(i for i in range(12) if tab[i]['cornerfree'] == 'H'))
item('every anchor appears in stage3CornerCells or stage3CornerFreeAnchors',
     all(c in [t[0] for t in cornercells] or c in cornerfree for c in anchors))
for c in anchors:
    i = match[c]
    item('S18 shape at %s: (meets the line <-> c.2 = 0) vs my table' % (c,), (c[1] == 0) == (tab[i]['notml'] == 'F'))
    item('S19 shape at %s: (above <-> 1 <= c.2) vs my table' % (c,), (1 <= c[1]) == (tab[i]['above'] == 'H'))
    item('inner/outer at %s vs my visited and off-Gamma columns' % (c,),
         (c in inner) == (tab[i]['visited'] == 'H' and tab[i]['offgamma'] == 'F') and
         (c in outer) == (tab[i]['visited'] == 'F' and tab[i]['offgamma'] == 'H'))
    item('all-odd fails at %s in my table' % (c,), tab[i]['allodd'] == 'F')

# ---- 3. the sealed note's table (N0)
rows = re.findall(r'^  - \((-?\d+), (-?\d+)\): (.*)$', note, flags=re.M)
item('sealed note: twelve table rows', len(rows) == 12, str(len(rows)))
for a, b, rest in rows:
    c = (int(a), int(b))
    f = [x.strip() for x in rest.split(' | ')]
    i = match[c]
    cells_n = frozenset(cell(x) for x in re.findall(r'\(-?\d+,-?\d+\)', f[0]))
    item('note row %s: cells = my C%d cells' % (c, i), cells_n == mine[i]['cells'])
    ev = cell(re.search(r'\(-?\d+,-?\d+\)', f[1]).group(0))
    item('note row %s: even cell %s offending in my table' % (c, ev), ev in tab[i]['oddbad'])
    item('note row %s: visited "%s" vs mine %s' % (c, f[2], tab[i]['visited']), (f[2] == 'all visited') == (tab[i]['visited'] == 'H'))
    item('note row %s: off Gamma "%s" vs mine %s' % (c, f[3][:20], tab[i]['offgamma']), (f[3] == 'yes') == (tab[i]['offgamma'] == 'H'))
    item('note row %s: meets "%s" vs mine (not ML) %s' % (c, f[4], tab[i]['notml']), (f[4].lower() == 'yes') == (tab[i]['notml'] == 'F'))
    item('note row %s: above "%s" vs mine %s' % (c, f[5], tab[i]['above']), (f[5] == 'yes') == (tab[i]['above'] == 'H'))
    if f[6] == 'corner-free':
        item('note row %s: corner-free vs mine %s' % (c, tab[i]['cornerfree']), tab[i]['cornerfree'] == 'H')
    else:
        m = re.match(r'corner (\(-?\d+,-?\d+\)) (\w), (\w)', f[6])
        item('note row %s: corner %s %s,%s vs mine %s' % (c, m.group(1), m.group(2), m.group(3), tab[i]['cornercell']),
             tab[i]['cornercell'] == cell(m.group(1)) and tab[i]['cornersides'] == frozenset([SIDE[m.group(2)], SIDE[m.group(3)]]))
v3_note = 'V₃ is the 4 × 4 block: the core and the ring, sixteen cells' in note
item('sealed note: V3 = the sixteen-cell block = my V3', v3_note and len(own_v3) == 16)
note_verdict = re.search(r'Expected verdict: \*\*(\w)', note).group(1)
item('verdict: mine %s, sealed note %s' % (own_verdict, note_verdict), own_verdict == note_verdict == 'B')
self_note = re.search(r'two self-mirror loops, \((-?\d+), (-?\d+)\) and \((-?\d+), (-?\d+)\)', note).groups()
sm = {(int(self_note[0]), int(self_note[1])), (int(self_note[2]), int(self_note[3]))}
item('self-mirror loops: note %s vs mine %s' % (sorted(sm), sorted(i for i in range(12) if own_mirror[i] == i)),
     frozenset(match[c] for c in sm) == frozenset(i for i in range(12) if own_mirror[i] == i))

n_ok = sum(1 for _, ok in results if ok)
print('SUMMARY: %d items, %d agree, %d differ' % (len(results), n_ok, len(results) - n_ok))
sys.exit(0 if n_ok == len(results) else 1)
