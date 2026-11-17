"""Conformance file generator of the m6-stage3-oc-witness milestone. Adapted from the previous milestone's
make_conformance.py (docs/m6_collision_constraints_evidence/). Extracts, BY SCRIPT, the statement texts [S1]-[S41]
and the definition texts [D1]-[D7] from the fenced ```lean blocks that follow the bold labels **[S<n>] <name>** /
**[D<n>] <name>** of the fixed statements file statements_s9.md (sha256 checked), checks that each [S] block is
`(<statement> : Prop)`, writes the extracted texts to brief_statements.txt, and writes a Lean file with, for each
statement, `#check (<block>)` and `example : <statement> := <theorem name>` (the bare name), each preceded by
`open TurmiteLean TurmiteLean.Parity Classical in` (Classical open, so that each `if` elaborates with the instance
the module used); then, for each definition, an rfl-level example built from its block (the constant equals its
block's body ascribed to its block's declared type: `example : <name> = (<body> : <type>) := rfl`); then, for each
definition, `#check (<declared type of the block> : Type)` (read by the scope scan, check (d)).
With --negative it writes instead the ten Lean-level negative controls N1-N10 of the brief (each must FAIL to
elaborate; none evaluates anything beyond stage 3): N1 [S28] with (-1, 1) replaced by the doubly passed cell (-1, 0)
in both conjuncts; N2 [S27] with `¬ ` deleted; N3 [S21] with blankStage3 replaced by blankStage2; N4 [S21] with
`lapIter 3 blank` replaced by `lapIter 2 blank` (an index shift); N5 [S14] with 2 and 1 exchanged; N6 [S10] with 20
replaced by 4; N7 [S33] with 28 replaced by 24; N8 [S31] with blankRing replaced by blankCore; N9 [S26] with (-1, 1)
replaced by the doubly passed cell (-1, 0); N10 [S24] with the value 1 replaced by 3.
Usage: python3 -I make_conformance.py <statements_s9.md> <out .lean> <brief_statements.txt> [--negative]"""
import sys, re, hashlib
src, out, stmts_out = sys.argv[1], sys.argv[2], sys.argv[3]
negative = '--negative' in sys.argv[4:]
data = open(src, 'rb').read()
STATEMENTS_SHA = 'fece794badb01232de6ddb5cb06ff7a16260d206b00f43b8db1ca96bb83fa62d'
assert hashlib.sha256(data).hexdigest() == STATEMENTS_SHA, 'not the fixed statements file'
text = data.decode('utf-8')
sec9 = text[text.index('## 9. The fixed statements'):]
found = re.findall(r'\*\*\[((?:D|S)\d+)\] ([A-Za-z0-9_]+)\*\*\n\n```lean\n(.*?)\n```', sec9, flags=re.S)
labels = [f[0] for f in found]
assert labels == (['S1', 'S2', 'S3'] + ['D%d' % k for k in range(1, 8)] + ['S%d' % k for k in range(4, 42)]), labels
blocks = {lab: (name, blk) for lab, name, blk in found}
assert len({blk for _, blk in blocks.values()}) == 48, 'duplicate block'
for lab, (name, blk) in blocks.items():
    if lab.startswith('S'):
        assert blk.startswith('(') and blk.endswith(' : Prop)') and '\n' not in blk, (lab, blk[:40], blk[-20:])
    else:
        assert blk.startswith('def ' + name + ' : '), lab
with open(stmts_out, 'w', encoding='utf-8') as f:
    f.write('Statement and definition texts extracted by make_conformance.py from the fixed statements file statements_s9.md\n')
    f.write('(sha256 %s); each [S] block is (<statement> : Prop), each [D] block is the definition source.\n\n' % STATEMENTS_SHA)
    for lab in labels:
        name, blk = blocks[lab]
        f.write('[%s] %s\n%s\n\n' % (lab, name, blk))
def stmt(lab):
    return blocks[lab][1][1:-len(' : Prop)')]
def sub(lab, old, new, count=1, s=None):
    s = stmt(lab) if s is None else s
    assert s.count(old) == count, (lab, old, s.count(old))
    return s.replace(old, new)
def parse_def(lab):
    name, blk = blocks[lab]
    head, body = blk.split(' :=', 1)
    assert head.startswith('def ' + name + ' : '), lab
    typ = head[len('def ' + name + ' : '):]
    assert '(' not in typ and ')' not in typ, (lab, typ)
    return name, typ, ' '.join(l.strip() for l in body.strip().split('\n'))
SLABS = ['S%d' % k for k in range(1, 42)]
DLABS = ['D%d' % k for k in range(1, 8)]
OPEN = 'open TurmiteLean TurmiteLean.Parity Classical in'
lines = ['import TurmiteLean.Parity.All', '']
if not negative:
    for lab in SLABS:
        name, blk = blocks[lab]
        lines += [f'-- [{lab}] {name}: the block of the fixed statements file, verbatim', OPEN,
                  f'#check {blk}', f'-- [{lab}]: the theorem {name} has exactly this statement',
                  OPEN, f'example : {stmt(lab)} := {name}', '']
    for lab in DLABS:
        name, typ, body = parse_def(lab)
        lines += [f'-- [{lab}] {name}: the constant equals the body of its block (definitional)', OPEN,
                  f'example : {name} = ({body} : {typ}) := rfl', '']
    for lab in DLABS:
        name, typ, body = parse_def(lab)
        lines += [f'-- [{lab}] {name}: the declared type of its block', OPEN, f'#check ({typ} : Type)', '']
else:
    controls = [
        ('N1 [S28] with the cell (-1, 1) replaced by the doubly passed cell (-1, 0) in both conjuncts',
         sub('S28', '(-1, 1)', '(-1, 0)', count=2), 'stage3_odd_cell_off_origin_curve'),
        ('N2 [S27] with `¬ ` deleted',
         sub('S27', '¬ ', ''), 'stage3_witness_not_gammaCell'),
        ('N3 [S21] with `blankStage3` replaced by `blankStage2`',
         sub('S21', 'blankStage3', 'blankStage2'), 'lapIter_three_blank'),
        ('N4 [S21] with `lapIter 3 blank` replaced by `lapIter 2 blank` (an index shift)',
         sub('S21', 'lapIter 3 blank', 'lapIter 2 blank'), 'lapIter_three_blank'),
        ('N5 [S14] with the visit counts 2 and 1 exchanged',
         sub('S14', 'then 2 else if x ∈ blankRing then 1 else 0', 'then 1 else if x ∈ blankRing then 2 else 0'),
         'visitCount_blankStage2'),
        ('N6 [S10] with `20` replaced by `4`',
         sub('S10', 'lap.length = 20', 'lap.length = 4'), 'exists_lap_blankStage2'),
        ('N7 [S33] with `28` replaced by `24`',
         sub('S33', '= 28', '= 24'), 'returnTime_three_blank'),
        ('N8 [S31] with `blankRing` replaced by `blankCore`',
         sub('S31', 'blankRing', 'blankCore'), 'stage3_witness_iff'),
        ('N9 [S26] with the cell (-1, 1) replaced by the doubly passed cell (-1, 0)',
         sub('S26', '(-1, 1)', '(-1, 0)'), 'stage3_witness_sides_off'),
        ('N10 [S24] with the value `1` replaced by `3`',
         sub('S24', '(-1, 1) = 1', '(-1, 1) = 3'), 'stage3_witness_symbol'),
    ]
    for k, (label, s, name) in enumerate(controls, 1):
        lines += [f'-- negative control {label}; must NOT be {name}', OPEN, f'example : {s} := {name}', '']
open(out, 'w', encoding='utf-8').write('\n'.join(lines) + '\n')
print('wrote', out, 'from', len(blocks), 'extracted blocks', '(negative controls)' if negative else '')
for lab in labels:
    name, blk = blocks[lab]
    print(f'  [{lab}] {name}: {len(blk)} characters, sha256 {hashlib.sha256(blk.encode()).hexdigest()[:16]}')
