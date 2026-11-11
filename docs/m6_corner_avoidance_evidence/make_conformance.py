"""Conformance file generator (layer (i) of the statement correspondence; m6-corner-avoidance). Adapted from the
previous milestone's make_conformance.py. Extracts, BY SCRIPT, the statement texts [S1]-[S28] and the definition text
[D1] from the fenced ```lean blocks that follow the bold labels **[S<n>] <name>** / **[D<n>] <name>** of section 9 of
the milestone's brief (sha256 checked), checks that each [S] block is `(<statement> : Prop)`, writes the extracted
texts to brief_statements.txt, and writes a Lean file with, for each statement, `#check (<block>)` and
`example : <statement> := <theorem name>` (the bare name), each preceded by `open TurmiteLean TurmiteLean.Parity in`.
With --negative it writes instead the seven Lean-level negative controls of the brief (each must FAIL to elaborate):
[S10] without `neighbour c t ∉ walkFootprint σ₀ a b →` (one absent neighbour is not a corner); [S9] without
`s ≠ t.opposite →` (opposite sides are not a corner); [S3] without the west/north disjunct (all four pairs); [S19]
with its conclusion replaced by `… = 1`; [S26] with `n < returnTime …` replaced by `n ≤ returnTime …` (the closing
arrival is excluded); [S26] without the visited-set hypothesis; [S27] with its conclusion replaced by `False`
(corner avoidance is not collision exclusion).
Usage: python3 -I make_conformance.py <brief.md> <out .lean> <brief_statements.txt> [--negative]"""
import sys, re, hashlib
src, out, stmts_out = sys.argv[1], sys.argv[2], sys.argv[3]
negative = '--negative' in sys.argv[4:]
data = open(src, 'rb').read()
BRIEF_SHA = 'd796df20b133961e9bcf110a19dee86d1003867c1e2c9891a0501d9e9a95dc4b'
assert hashlib.sha256(data).hexdigest() == BRIEF_SHA, 'not the milestone brief'
text = data.decode('utf-8')
sec9 = text[text.index('## 9. The fixed statements'):]
found = re.findall(r'\*\*\[((?:D|S)\d+)\] ([A-Za-z0-9_]+)\*\*\n```lean\n(.*?)\n```', sec9, flags=re.S)
labels = [f[0] for f in found]
assert labels == ['D1'] + ['S%d' % k for k in range(1, 29)], labels
blocks = {lab: (name, blk) for lab, name, blk in found}
assert len({blk for _, blk in blocks.values()}) == 29, 'duplicate block'
for lab, (name, blk) in blocks.items():
    if lab.startswith('S'):
        assert blk.startswith('(') and blk.endswith(' : Prop)'), (lab, blk[:40], blk[-20:])
    else:
        assert blk.startswith('def ' + name + ' '), lab
with open(stmts_out, 'w', encoding='utf-8') as f:
    f.write('Statement and definition texts extracted by make_conformance.py from section 9 of the brief\n')
    f.write('(sha256 %s); each [S] block is (<statement> : Prop), the [D] block is the definition source.\n\n' % BRIEF_SHA)
    for lab in labels:
        name, blk = blocks[lab]
        f.write('[%s] %s\n%s\n\n' % (lab, name, blk))
def stmt(lab):
    return blocks[lab][1][1:-len(' : Prop)')]
def sub(lab, old, new):
    s = stmt(lab)
    assert s.count(old) == 1, (lab, old)
    return s.replace(old, new)
lines = ['import TurmiteLean.Parity.All', '']
if not negative:
    for lab in labels[1:]:
        name, blk = blocks[lab]
        lines += [f'-- [{lab}] {name}: the block of section 9 of the brief, verbatim', 'open TurmiteLean TurmiteLean.Parity in',
                  f'#check {blk}', f'-- [{lab}]: the theorem {name} has exactly this statement',
                  'open TurmiteLean TurmiteLean.Parity in', f'example : {stmt(lab)} := {name}', '']
else:
    controls = [
        ('[S10] without `neighbour c t ∉ walkFootprint σ₀ a b →` (one absent neighbour is not a corner)',
         sub('S10', 'neighbour c t ∉ walkFootprint σ₀ a b →', ''), 'corner_visit_count'),
        ('[S9] without `s ≠ t.opposite →` (opposite sides are not a corner)',
         sub('S9', 's ≠ t.opposite →', ''), 'corner_visit_reads_agree'),
        ('[S3] without the west/north disjunct (all four pairs)',
         sub('S3', '(D (neighbour c Side.south) = false ∧ D (neighbour c Side.west) = false) ∨\n'
                   '       (D (neighbour c Side.west) = false ∧ D (neighbour c Side.north) = false)))',
             '(D (neighbour c Side.south) = false ∧ D (neighbour c Side.west) = false)))'), 'isCornerCell_iff_pairs'),
        ('[S19] with its conclusion replaced by `departureCount … c = 1`',
         sub('S19', 'departureCount blank 0 (returnTime blank blank_blockAligned.finiteRotorSupport k) c = 1 ∨\n'
                    '    departureCount blank 0 (returnTime blank blank_blockAligned.finiteRotorSupport k) c = 2',
             'departureCount blank 0 (returnTime blank blank_blockAligned.finiteRotorSupport k) c = 1'),
         'blank_corner_departureCount'),
        ('[S26] with `n < returnTime … j` replaced by `n ≤ returnTime … j` (the closing arrival is excluded)',
         sub('S26', 'n < returnTime blank blank_blockAligned.finiteRotorSupport j',
             'n ≤ returnTime blank blank_blockAligned.finiteRotorSupport j'), 'corner_avoidance'),
        ('[S26] without the visited-set hypothesis',
         sub('S26', 'visitedIter i blank emptyVisited = visitedIter j blank emptyVisited →', ''), 'corner_avoidance'),
        ('[S27] with its conclusion replaced by `False` (corner avoidance is not collision exclusion)',
         stmt('S27').split('IsCornerCell (visitedIter i blank emptyVisited) c →')[0]
           + 'IsCornerCell (visitedIter i blank emptyVisited) c → False', 'corner_avoidance_of_blankReturnDataEq'),
    ]
    assert stmt('S27').count('IsCornerCell (visitedIter i blank emptyVisited) c →') == 1
    for k, (label, s, name) in enumerate(controls, 1):
        lines += [f'-- negative control {k}: {label}; must NOT be {name}',
                  'open TurmiteLean TurmiteLean.Parity in', f'example : {s} := {name}', '']
open(out, 'w', encoding='utf-8').write('\n'.join(lines))
print('wrote', out, 'from', len(blocks), 'extracted blocks', '(negative controls)' if negative else '')
for lab in labels:
    name, blk = blocks[lab]
    print(f'  [{lab}] {name}: {len(blk)} characters, sha256 {hashlib.sha256(blk.encode()).hexdigest()[:16]}')
