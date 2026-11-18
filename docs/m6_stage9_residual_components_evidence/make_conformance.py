"""Conformance file generator of the m6-stage9-residual-components milestone. Adapted by this milestone's agent from
docs/m6_stage7_residual_components_evidence/make_conformance.py. Extracts, BY SCRIPT, the statement texts [S1]-[S18] and
the definition texts [D1]-[D4] from the fenced ```lean blocks that follow the bold labels **[S<n>] <name>** /
**[D<n>] <name>** of the fixed statements file statements_s9.md (sha256 checked), checks that each [S] block is
`(<statement> : Prop)` and each [D] block is `def <name> : <type> := <body>`, writes the extracted texts to
brief_statements.txt, and writes a Lean file with, for each statement (label order), `#check <block>` and
`example : <statement> := <theorem name>` (the bare name), each preceded by `open TurmiteLean TurmiteLean.Parity Classical in`;
then, for each definition (all four are constants), the sealed note's form `example : <name> = (<body> : <type>) := rfl`
with name, type and body extracted from the block by script; then, for each definition, `#check (<type> : Type)` (read by
the scope scan, check (d)).
With --negative it writes instead the sixteen Lean-level negative controls N1-N16 of the sealed note (each must FAIL to
elaborate; all inside the evaluation boundary; none names a stage beyond 9 and none applies a lap to the stage-9 field;
nothing is evaluated). Its text is scanned by scope_scan.py (item (f)) BEFORE it is compiled.
Usage: python3 -I make_conformance.py <statements_s9.md> <out .lean> <brief_statements.txt> [--negative]"""
import sys, re, hashlib
src, out, stmts_out = sys.argv[1], sys.argv[2], sys.argv[3]
negative = '--negative' in sys.argv[4:]
data = open(src, 'rb').read()
STATEMENTS_SHA = '355fd3871eed58eccc6919066283d855cf9cefeb424e8ce1dbd2b0e344dc464f'
assert hashlib.sha256(data).hexdigest() == STATEMENTS_SHA, 'not the fixed statements file'
text = data.decode('utf-8')
sec9 = text[text.index('## 9. The fixed statements'):]
found = re.findall(r'\*\*\[((?:D|S)\d+)\] ([A-Za-z0-9_]+)\*\*\n\n```lean\n(.*?)\n```', sec9, flags=re.S)
labels = [f[0] for f in found]
assert labels == ['D1', 'D2', 'D3', 'D4'] + ['S%d' % k for k in range(1, 19)], labels
blocks = {lab: (name, blk) for lab, name, blk in found}
assert len({blk for _, blk in blocks.values()}) == 22, 'duplicate block'
DEFPARTS = {}
for lab, (name, blk) in blocks.items():
    if lab.startswith('S'):
        assert blk.startswith('(') and blk.endswith(' : Prop)') and '\n' not in blk, (lab, blk[:40], blk[-20:])
    else:
        m = re.fullmatch(r'def ' + re.escape(name) + r' : (.+?) := (.+)', blk)
        assert m and '\n' not in blk, lab
        DEFPARTS[lab] = (m.group(1), m.group(2))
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
DLABS = ['D1', 'D2', 'D3', 'D4']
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
        typ, body = DEFPARTS[lab]
        lines += [f'-- [{lab}] {name}: the constant equals the body of its block (definitional)', OPEN,
                  f'example : {name} = ({body} : {typ}) := rfl', '']
    for lab in DLABS:
        name, blk = blocks[lab]
        typ, body = DEFPARTS[lab]
        lines += [f'-- [{lab}] {name}: the declared type of its block', OPEN, f'#check ({typ} : Type)', '']
else:
    controls = [
        ('N1 [S16] with the `¬ ` deleted', sub('S16', '¬ ', ''), 'stage9_no_allOddCornerFreeResidual'),
        ('N2 [S17] with `9` replaced by `7`', sub('S17', 'BlankResidualOccurrence 9 p', 'BlankResidualOccurrence 7 p'),
         'no_blankResidualOccurrence_nine'),
        ('N3 [S2] with `blankStage8` replaced by `blankStage7`', sub('S2', '= blankStage8', '= blankStage7'),
         'lapIter_eight_blank'),
        ('N4 [S7] with `lapIter 9 blank` replaced by `lapIter 8 blank`', sub('S7', 'lapIter 9 blank', 'lapIter 8 blank'),
         'lapIter_nine_blank'),
        ('N5 [S12] with ` ∨ x ∈ blankRing` deleted', sub('S12', ' ∨ x ∈ blankRing', ''), 'visitedIter_nine_blank'),
        ('N6 [S13] with `blankEast` replaced by `blankCore`', sub('S13', 'blankEast', 'blankCore'), 'stage9_odd_iff'),
        ('N7 [S14] with `blankEast` replaced by `blankCore`', sub('S14', 'blankEast', 'blankCore'), 'gammaCell_stage9_iff'),
        ('N8 [S10] with `then 1 else 0` replaced by `then 2 else 0`', sub('S10', 'then 1 else 0', 'then 2 else 0'),
         'visitCount_blankStage9'),
        ('N9 [S9] with `4` replaced by `20`', sub('S9', 'lap.length = 4', 'lap.length = 20'), 'exists_lap_blankStage9'),
        ('N10 [S18] with `11 ≤ r` replaced by `r ≤ 11`', sub('S18', '11 ≤ r', 'r ≤ 11'),
         'blankResidualOccurrence_lower_bound_eleven'),
        ('N11 [S1] with `= blankStage8` replaced by `= blankStage9`', sub('S1', '= blankStage8', '= blankStage9'),
         'lapSymbols_blankStage7'),
        ('N12 [S8] with `blankEastTrace` replaced by `blankCoreTrace`', sub('S8', 'blankEastTrace', 'blankCoreTrace'),
         'itinerary_blankStage9_trace'),
        ('N13 [S6] with `= blankStage9` replaced by `= blankStage8`', sub('S6', '= blankStage9', '= blankStage8'),
         'lapSymbols_blankStage8'),
        ('N14 [S15] with the two sides of the implication exchanged',
         sub('S15', 'parity (lapIter 9 blank w) = 1 → GammaCell (lapIter 9 blank) w',
             'GammaCell (lapIter 9 blank) w → parity (lapIter 9 blank w) = 1'), 'no_odd_cell_off_origin_curve_stage9'),
        ('N15 [S3] with `blankEastTrace` replaced by `blankCoreTrace`', sub('S3', 'blankEastTrace', 'blankCoreTrace'),
         'itinerary_blankStage8_trace'),
        ('N16 [S5] with `blankEast` replaced by `blankCore`', sub('S5', 'blankEast', 'blankCore'), 'visitCount_blankStage8'),
    ]
    assert len(controls) == 16
    for label, s, name in controls:
        assert not re.search(r'(?<![\w\'])(lapIter|visitedIter|BlankResidualOccurrence)\s+(\d\d+)', s), (label, s)
        assert not re.search(r'lapSymbols\s+(blankStage9|\(lapIter 9)', s), (label, s)
        assert not re.search(r'lapVisited\s+(blankStage9|\(lapIter 9)', s), (label, s)
        lines += [f'-- negative control {label}; must NOT be {name}', OPEN, f'example : {s} := {name}', '']
open(out, 'w', encoding='utf-8').write('\n'.join(lines) + '\n')
print('wrote', out, 'from', len(blocks), 'extracted blocks', '(negative controls)' if negative else '')
for lab in labels:
    name, blk = blocks[lab]
    print(f'  [{lab}] {name}: {len(blk)} characters, sha256 {hashlib.sha256(blk.encode()).hexdigest()[:16]}')
