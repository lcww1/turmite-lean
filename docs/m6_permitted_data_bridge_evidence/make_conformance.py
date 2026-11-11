"""Conformance file generator (layer (i) of the statement correspondence; m6-permitted-data-bridge).
Extracts, BY SCRIPT, the statement texts [S1]-[S17] and the definition texts [D1], [D2] from the fenced ```lean
blocks that follow the bold labels **[S<n>] <name>** / **[D<n>] <name>** of section 9 of the milestone's brief
(sha256 checked), checks that each [S] block is `(<statement> : Prop)`, writes the extracted texts to
brief_statements.txt, and writes a Lean file with, for each statement, `#check (<block>)` and
`example : <statement> := <theorem name>` (the bare name), each preceded by `open TurmiteLean TurmiteLean.Parity in`.
With --negative it writes instead the three Lean-level negative controls ([S4] with an inserted `i % 2 = 1 →`, [S9]
with `∃ e` replaced by `∀ e`, [S13] with `↔` replaced by `→`), each of which must FAIL to elaborate.
Usage: python3 -I make_conformance.py <brief.md> <out .lean> <brief_statements.txt> [--negative]"""
import sys, re, hashlib
src, out, stmts_out = sys.argv[1], sys.argv[2], sys.argv[3]
negative = '--negative' in sys.argv[4:]
data = open(src, 'rb').read()
BRIEF_SHA = 'b9309ecade2b7973b5603e5591496ec3f2b9961f53e763542102c878fc8594b8'
assert hashlib.sha256(data).hexdigest() == BRIEF_SHA, 'not the milestone brief'
text = data.decode('utf-8')
sec9 = text[text.index('## 9. The fixed statements'):]
found = re.findall(r'\*\*\[((?:D|S)\d+)\] ([A-Za-z0-9_]+)\*\*\n```lean\n(.*?)\n```', sec9, flags=re.S)
labels = [f[0] for f in found]
assert labels == ['D1', 'D2'] + ['S%d' % k for k in range(1, 18)], labels
blocks = {lab: (name, blk) for lab, name, blk in found}
assert len({blk for _, blk in blocks.values()}) == 19, 'duplicate block'
for lab, (name, blk) in blocks.items():
    if lab.startswith('S'):
        assert blk.startswith('(') and blk.endswith(' : Prop)'), (lab, blk[:40], blk[-20:])
    else:
        assert blk.startswith('def ' + name + ' '), lab
with open(stmts_out, 'w', encoding='utf-8') as f:
    f.write('Statement and definition texts extracted by make_conformance.py from section 9 of the brief\n')
    f.write('(sha256 %s); each [S] block is (<statement> : Prop), each [D] block is the definition source.\n\n' % BRIEF_SHA)
    for lab in labels:
        name, blk = blocks[lab]
        f.write('[%s] %s\n%s\n\n' % (lab, name, blk))
lines = ['import TurmiteLean.Parity.All', '']
if not negative:
    for lab in labels[2:]:
        name, blk = blocks[lab]
        stmt = blk[1:-len(' : Prop)')]
        lines += [f'-- [{lab}] {name}: the block of section 9 of the brief, verbatim', 'open TurmiteLean TurmiteLean.Parity in',
                  f'#check {blk}', f'-- [{lab}]: the theorem {name} has exactly this statement',
                  'open TurmiteLean TurmiteLean.Parity in', f'example : {stmt} := {name}', '']
else:
    s4 = blocks['S4'][1][1:-len(' : Prop)')]
    assert s4.count('Bool),\n    RealisesArcs R blank i →') == 1
    s4m = s4.replace('Bool),\n    RealisesArcs R blank i →', 'Bool),\n    i % 2 = 1 → RealisesArcs R blank i →')
    s9 = blocks['S9'][1][1:-len(' : Prop)')]
    assert s9.count('∃ e : LatticeHalfEdge,') == 1
    s9m = s9.replace('∃ e : LatticeHalfEdge,', '∀ e : LatticeHalfEdge,')
    s13 = blocks['S13'][1][1:-len(' : Prop)')]
    assert s13.count('↔') == 1
    s13m = s13.replace('↔', '→')
    lines += ['-- negative control 1: [S4] with an inserted hypothesis `i % 2 = 1 →` must NOT be blankReturnDataEq_of_package',
              'open TurmiteLean TurmiteLean.Parity in', f'example : {s4m} := blankReturnDataEq_of_package', '',
              '-- negative control 2: [S9] with `∃ e` replaced by `∀ e` must NOT be collision_label_witness',
              'open TurmiteLean TurmiteLean.Parity in', f'example : {s9m} := collision_label_witness', '',
              '-- negative control 3: [S13] with `↔` replaced by `→` must NOT be determinedByData_iff_oddBlankReturnDataInjective',
              'open TurmiteLean TurmiteLean.Parity in', f'example : {s13m} := determinedByData_iff_oddBlankReturnDataInjective', '']
open(out, 'w', encoding='utf-8').write('\n'.join(lines))
print('wrote', out, 'from', len(blocks), 'extracted blocks', '(negative controls)' if negative else '')
for lab in labels:
    name, blk = blocks[lab]
    print(f'  [{lab}] {name}: {len(blk)} characters, sha256 {hashlib.sha256(blk.encode()).hexdigest()[:16]}')
