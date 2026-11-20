"""Statement-audit aid (step 3): print, for every formula the commission writes out in Lean-like text, the commission's
text and the fixed statement(s) of statements_s13zf.md that carry it, both NORMALISED to one token language, and whether
the normalised texts are equal. Normalisation: on the commission side σ -> S, V -> V, δ -> D, p -> P (whole tokens);
on the fixed side `lapIter 13 blank` -> S, `visitedIter 13 blank emptyVisited` -> V, `stage13Change` -> D,
`stage13Candidate` -> P; on both sides binder type ascriptions `(names : Type)` -> names, parentheses around a single
token dropped, a trailing `.`/`;` and the list dash dropped, `δ p = 1, hence δ ≠ …` split into its two claims, and
whitespace collapsed. The script reads exactly the two files named on the command line and prints them at the end.
Usage: python3 -I audit_compare.py <commission_s13zf.txt> <statements_s13zf.md>"""
import re, sys
OPENED = []
def rd(p):
    OPENED.append(p)
    return open(p, encoding='utf-8').read()
com_path, st_path = sys.argv[1], sys.argv[2]
com = rd(com_path).split('\n')
st = rd(st_path)
blocks = dict(re.findall(r'\*\*\[((?:D|S)\d+)\] [A-Za-z0-9_]+\*\*\s*\n\s*\n```lean\n(.*?)\n```', st, flags=re.S))
def fixed(i):
    t = blocks[i].strip()
    if i.startswith('S'):
        assert t.startswith('(') and t.endswith(' : Prop)'), i
        t = t[1:-len(' : Prop)')]
    return t
def norm(t, side):
    if side == 'C':
        t = re.sub(r'(?<![\w₀])σ′(?![\w₀])', 'S2', t)
        t = re.sub(r'(?<![\w₀])σ(?![\w₀′])', 'S', t)
        t = re.sub(r'(?<![\w₀])δ(?![\w₀])', 'D', t)
        t = re.sub(r'(?<![\w₀.])p(?![\w₀])', 'P', t)
    else:
        t = t.replace('visitedIter 13 blank emptyVisited', 'V').replace('lapIter 13 blank', 'S')
        t = re.sub(r'\bstage13Change\b', 'D', t)
        t = re.sub(r'\bstage13Candidate\b', 'P', t)
        t = re.sub(r'\bstage13Alternative\b', 'S2', t)
    t = re.sub(r'\(([\w₀ ]+) : (?:Nat|Int|Cell|Side|LatticeHalfEdge|Labels)\)', r'\1', t)
    t = re.sub(r'∀ ([\w₀ ]+) : (?:Nat|Int|Cell|Side|LatticeHalfEdge|Labels),', r'∀ \1,', t)
    for _ in range(3):
        t = re.sub(r'\(([\w₀]+)\)', r'\1', t)
    t = t.strip().lstrip('-').strip().rstrip('.;').strip()
    return re.sub(r'\s+', ' ', t)
PAIRS = [
    ('§4 line 77 (first claim)', [77], 'S4', lambda s: s.split(', hence')[0]),
    ('§4 line 77 (second claim)', [77], 'S5', lambda s: 'D ' + s.split(', hence D ')[1] if ', hence D ' in s else s),
    ('§4 line 78', [78], 'S6', None),
    ('§4 line 79', [79], 'S7', None),
    ('§4 line 80', [80], 'S8', None),
    ('§5 line 112 (corner conclusion)', [112], 'S19', None),
    ('§5 lines 115-117 (column runs)', [115, 116, 117], 'S20', None),
    ('§5 lines 120-122 (row runs)', [120, 121, 122], 'S21', None),
    ('§5 lines 135-137 (half-columns, stronger form)', [135, 136, 137], 'S22', None),
    ('§6 line 165 (bundled counterexample)', [165], 'S28', None),
    ('§6 line 168 (negation, runs)', [168], 'S29', None),
    ('§6 lines 171-173 (negation, all families)', [171, 172, 173], 'S30', None),
]
neq = 0
for title, lines, sid, post in PAIRS:
    ctext = ' '.join(com[n - 1] for n in lines)
    c = norm(ctext, 'C')
    if post:
        c = post(c)
    f = norm(fixed(sid), 'F')
    eq = (c == f)
    neq += not eq
    print(f'== {title} vs [{sid}]: normalised texts equal: {eq}')
    print(f'   commission: {c}')
    print(f'   fixed     : {f}')
print('pairs compared:', len(PAIRS), '; unequal after normalisation:', neq)
print('files opened (%d):' % len(OPENED))
for p in OPENED:
    print('  ' + p)
