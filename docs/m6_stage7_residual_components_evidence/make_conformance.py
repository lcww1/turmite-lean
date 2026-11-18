"""Conformance file generator of the m6-stage7-residual-components milestone. Adapted by this milestone's agent from
docs/m6_stage5_residual_components_evidence/make_conformance.py. Extracts, BY SCRIPT, the statement texts [S1]-[S18] and
the definition texts [D1]-[D2] from the fenced ```lean blocks that follow the bold labels **[S<n>] <name>** /
**[D<n>] <name>** of the fixed statements file statements_s9.md (sha256 checked), checks that each [S] block is
`(<statement> : Prop)`, writes the extracted texts to brief_statements.txt, and writes a Lean file with, for each statement
(label order), `#check <block>` and `example : <statement> := <theorem name>` (the bare name), each preceded by
`open TurmiteLean TurmiteLean.Parity Classical in`; then, for each definition (both are constants), the sealed note's form
`example : <name> = (<body> : SymbolField) := rfl`; then, for each definition, `#check (<declared type of the block> : Type)`
(read by the scope scan, check (d)).
With --negative it writes instead the fourteen Lean-level negative controls N1-N14 of the sealed note (each must FAIL to
elaborate; all inside the evaluation boundary; none names a stage beyond 7 and none applies a lap to the stage-7 field;
nothing is evaluated).
Usage: python3 -I make_conformance.py <statements_s9.md> <out .lean> <brief_statements.txt> [--negative]"""
import sys, re, hashlib
src, out, stmts_out = sys.argv[1], sys.argv[2], sys.argv[3]
negative = '--negative' in sys.argv[4:]
data = open(src, 'rb').read()
STATEMENTS_SHA = '777b44b5fe4a78d14881585a88f5cc9ab7ddbce2d11bd0dfe93c685802772926'
assert hashlib.sha256(data).hexdigest() == STATEMENTS_SHA, 'not the fixed statements file'
text = data.decode('utf-8')
sec9 = text[text.index('## 9. The fixed statements'):]
found = re.findall(r'\*\*\[((?:D|S)\d+)\] ([A-Za-z0-9_]+)\*\*\n\n```lean\n(.*?)\n```', sec9, flags=re.S)
labels = [f[0] for f in found]
assert labels == ['D1', 'D2'] + ['S%d' % k for k in range(1, 19)], labels
blocks = {lab: (name, blk) for lab, name, blk in found}
assert len({blk for _, blk in blocks.values()}) == 20, 'duplicate block'
for lab, (name, blk) in blocks.items():
    if lab.startswith('S'):
        assert blk.startswith('(') and blk.endswith(' : Prop)') and '\n' not in blk, (lab, blk[:40], blk[-20:])
    else:
        assert blk.startswith('def ' + name + ' : SymbolField := ') and '\n' not in blk, lab
with open(stmts_out, 'w', encoding='utf-8') as f:
    f.write('Statement and definition texts extracted by make_conformance.py from the fixed statements file statements_s9.md\n')
    f.write('(sha256 %s); each [S] block is (<statement> : Prop), each [D] block is the definition source.\n\n' % STATEMENTS_SHA)
    for lab in labels:
        name, blk = blocks[lab]
        f.write('[%s] %s\n%s\n\n' % (lab, name, blk))
def stmt(lab):
    return blocks[lab][1][1:-len(' : Prop)')]
def sub(lab, old, new, count=1):
    s = stmt(lab)
    assert s.count(old) == count, (lab, old, s.count(old))
    return s.replace(old, new)
SLABS = ['S%d' % k for k in range(1, 19)]
DLABS = ['D1', 'D2']
OPEN = 'open TurmiteLean TurmiteLean.Parity Classical in'
lines = ['import TurmiteLean.Parity.All', '']
if not negative:
    for lab in SLABS:
        name, blk = blocks[lab]
        lines += [f'-- [{lab}] {name}: the block of the fixed statements file, verbatim', OPEN,
                  f'#check {blk}', f'-- [{lab}]: the theorem {name} has exactly this statement',
                  OPEN, f'example : {stmt(lab)} := {name}', '']
    for lab in DLABS:
        name, blk = blocks[lab]
        body = blk[len('def ' + name + ' : SymbolField := '):]
        lines += [f'-- [{lab}] {name}: the constant equals the body of its block (definitional)', OPEN,
                  f'example : {name} = ({body} : SymbolField) := rfl', '']
    for lab in DLABS:
        name, blk = blocks[lab]
        lines += [f'-- [{lab}] {name}: the declared type of its block', OPEN, '#check (SymbolField : Type)', '']
else:
    controls = [
        ('N1 [S16] with the `¬ ` deleted', sub('S16', '¬ ', ''), 'stage7_no_allOddCornerFreeResidual'),
        ('N2 [S17] with `7` replaced by `5`', sub('S17', 'BlankResidualOccurrence 7 p', 'BlankResidualOccurrence 5 p'),
         'no_blankResidualOccurrence_seven'),
        ('N3 [S2] with `blankStage6` replaced by `blankStage5`', sub('S2', '= blankStage6', '= blankStage5'), 'lapIter_six_blank'),
        ('N4 [S7] with `lapIter 7 blank` replaced by `lapIter 6 blank`', sub('S7', 'lapIter 7 blank', 'lapIter 6 blank'),
         'lapIter_seven_blank'),
        ('N5 [S12] with ` ∨ x ∈ blankRing` deleted', sub('S12', ' ∨ x ∈ blankRing', ''), 'visitedIter_seven_blank'),
        ('N6 [S13] with `blankCore` replaced by `blankRing`', sub('S13', 'blankCore', 'blankRing'), 'stage7_odd_iff'),
        ('N7 [S14] with `blankCore` replaced by `blankRing`', sub('S14', 'blankCore', 'blankRing'), 'gammaCell_stage7_iff'),
        ('N8 [S10] with `then 1 else 0` replaced by `then 2 else 0`', sub('S10', 'then 1 else 0', 'then 2 else 0'),
         'visitCount_blankStage7'),
        ('N9 [S9] with `4` replaced by `20`', sub('S9', 'lap.length = 4', 'lap.length = 20'), 'exists_lap_blankStage7'),
        ('N10 [S18] with `9 ≤ r` replaced by `11 ≤ r`', sub('S18', '9 ≤ r', '11 ≤ r'), 'blankResidualOccurrence_lower_bound_nine'),
        ('N11 [S1] with `= blankStage6` replaced by `= blankStage7`', sub('S1', '= blankStage6', '= blankStage7'),
         'lapSymbols_blankStage5'),
        ('N12 [S8] with `blankCoreTrace` replaced by `blankStage2Trace`', sub('S8', 'blankCoreTrace', 'blankStage2Trace'),
         'itinerary_blankStage7_trace'),
        ('N13 [S6] with `= blankStage7` replaced by `= blankStage6`', sub('S6', '= blankStage7', '= blankStage6'),
         'lapSymbols_blankStage6'),
        ('N14 [S15] with the two sides of the implication exchanged',
         sub('S15', 'parity (lapIter 7 blank w) = 1 → GammaCell (lapIter 7 blank) w',
             'GammaCell (lapIter 7 blank) w → parity (lapIter 7 blank w) = 1'), 'no_odd_cell_off_origin_curve_stage7'),
    ]
    for label, s, name in controls:
        assert not re.search(r'(?<![\w\'])(lapIter|visitedIter)\s+([8-9]|\d\d)', s), (label, s)
        assert not re.search(r'lapSymbols\s+(blankStage7|\(lapIter 7)', s), (label, s)
        lines += [f'-- negative control {label}; must NOT be {name}', OPEN, f'example : {s} := {name}', '']
open(out, 'w', encoding='utf-8').write('\n'.join(lines) + '\n')
print('wrote', out, 'from', len(blocks), 'extracted blocks', '(negative controls)' if negative else '')
for lab in labels:
    name, blk = blocks[lab]
    print(f'  [{lab}] {name}: {len(blk)} characters, sha256 {hashlib.sha256(blk.encode()).hexdigest()[:16]}')
