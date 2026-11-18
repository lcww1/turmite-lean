"""Conformance file generator of the m6-stage5-residual-components milestone. Adapted from
docs/m6_stage3_residual_components_evidence/make_conformance.py. Extracts, BY SCRIPT, the statement texts [S1]-[S19] and
the definition texts [D1]-[D2] from the fenced ```lean blocks that follow the bold labels **[S<n>] <name>** /
**[D<n>] <name>** of the fixed statements file statements_s9.md (sha256 checked), checks that each [S] block is
`(<statement> : Prop)`, writes the extracted texts to brief_statements.txt, and writes a Lean file with, for each statement
(label order), `#check <block>` and `example : <statement> := <theorem name>` (the bare name), each preceded by
`open TurmiteLean TurmiteLean.Parity Classical in`; then, for each definition (both are constants), the sealed note's form
`example : <name> = (<body> : SymbolField) := rfl`; then, for each definition, `#check (<declared type of the block> : Type)`
(read by the scope scan, check (d)).
With --negative it writes instead the fourteen Lean-level negative controls N1-N14 of the sealed note (each must FAIL to
elaborate; all inside the evaluation boundary; none names a stage beyond 5; nothing is evaluated).
Usage: python3 -I make_conformance.py <statements_s9.md> <out .lean> <brief_statements.txt> [--negative]"""
import sys, re, hashlib
src, out, stmts_out = sys.argv[1], sys.argv[2], sys.argv[3]
negative = '--negative' in sys.argv[4:]
data = open(src, 'rb').read()
STATEMENTS_SHA = '87962cdc12db7a94b28e57e1c1652c817e330c999aafd1232ccdbffb7048eefa'
assert hashlib.sha256(data).hexdigest() == STATEMENTS_SHA, 'not the fixed statements file'
text = data.decode('utf-8')
sec9 = text[text.index('## 9. The fixed statements'):]
found = re.findall(r'\*\*\[((?:D|S)\d+)\] ([A-Za-z0-9_]+)\*\*\n\n```lean\n(.*?)\n```', sec9, flags=re.S)
labels = [f[0] for f in found]
assert labels == ['D1', 'D2'] + ['S%d' % k for k in range(1, 20)], labels
blocks = {lab: (name, blk) for lab, name, blk in found}
assert len({blk for _, blk in blocks.values()}) == 21, 'duplicate block'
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
SLABS = ['S%d' % k for k in range(1, 20)]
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
        ('N1 [S17] with the `¬ ` deleted', sub('S17', '¬ ', ''), 'stage5_no_allOddCornerFreeResidual'),
        ('N2 [S18] with `5` replaced by `3`', sub('S18', 'BlankResidualOccurrence 5 p', 'BlankResidualOccurrence 3 p'),
         'no_blankResidualOccurrence_five'),
        ('N3 [S9] with `blankStage4` replaced by `blankStage3`', sub('S9', '= blankStage4', '= blankStage3'), 'lapIter_four_blank'),
        ('N4 [S10] with `lapIter 5 blank` replaced by `lapIter 4 blank`', sub('S10', 'lapIter 5 blank', 'lapIter 4 blank'),
         'lapIter_five_blank'),
        ('N5 [S12] with ` ∨ x ∈ blankRing` deleted', sub('S12', ' ∨ x ∈ blankRing', ''), 'visitedIter_five_blank'),
        ('N6 [S13] with `blankRing` replaced by `blankCore`', sub('S13', 'blankRing', 'blankCore'), 'stage5_odd_iff'),
        ('N7 [S14] with ` ∨ x ∈ blankRing` deleted', sub('S14', ' ∨ x ∈ blankRing', ''), 'gammaCell_stage5_iff'),
        ('N8 [S6] with `then 2 else` replaced by `then 1 else`', sub('S6', 'then 2 else', 'then 1 else'), 'visitCount_blankStage5'),
        ('N9 [S4] with `20` replaced by `4`', sub('S4', '20', '4'), 'exists_lap_blankStage5'),
        ('N10 [S19] with `7 ≤ r` replaced by `9 ≤ r`', sub('S19', '7 ≤ r', '9 ≤ r'), 'blankResidualOccurrence_lower_bound'),
        ('N11 [S16] with `¬ GammaCell σ p.cell` replaced by `GammaCell σ p.cell`',
         sub('S16', '¬ GammaCell σ p.cell', 'GammaCell σ p.cell'), 'allOddCornerFreeResidual_own_cell'),
        ('N12 [S2] with `blankStage2Trace` replaced by `blankCoreTrace`', sub('S2', 'blankStage2Trace', 'blankCoreTrace'),
         'itinerary_blankStage5_trace'),
        ('N13 [S7] with `= blankStage4` replaced by `= blankStage5`', sub('S7', '= blankStage4', '= blankStage5'),
         'lapSymbols_blankStage3'),
        ('N14 [S15] with the two sides of the implication exchanged',
         sub('S15', 'parity (lapIter 5 blank w) = 1 → GammaCell (lapIter 5 blank) w',
             'GammaCell (lapIter 5 blank) w → parity (lapIter 5 blank w) = 1'), 'no_odd_cell_off_origin_curve_stage5'),
    ]
    for label, s, name in controls:
        assert not re.search(r'(?<![\w\'])(lapIter|visitedIter)\s+([6-9]|\d\d)', s), (label, s)
        lines += [f'-- negative control {label}; must NOT be {name}', OPEN, f'example : {s} := {name}', '']
open(out, 'w', encoding='utf-8').write('\n'.join(lines) + '\n')
print('wrote', out, 'from', len(blocks), 'extracted blocks', '(negative controls)' if negative else '')
for lab in labels:
    name, blk = blocks[lab]
    print(f'  [{lab}] {name}: {len(blk)} characters, sha256 {hashlib.sha256(blk.encode()).hexdigest()[:16]}')
