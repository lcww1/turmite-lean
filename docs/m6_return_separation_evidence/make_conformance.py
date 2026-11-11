"""Appendix B conformance file generator (layer (i) of the statement correspondence; m6-return-separation).
Extracts, BY SCRIPT, the five statement texts from the fenced ```lean blocks that follow the bold labels REC, A0,
A1, VISITS and COR-FIELDS of Appendix B in the baseline blob of docs/m6_actual_return_collisions_report.md (saved
with `git -C <repository> show 02eced84…:docs/m6_actual_return_collisions_report.md`), checks that each block is
`(<statement> : Prop)`, and writes a Lean file with, for each statement, `#check (<block> : Prop)` and
`example : <statement> := <theorem name>` (the bare name), each preceded by `open TurmiteLean TurmiteLean.Parity in`.
With --negative it writes instead the two Lean-level negative controls (an inserted hypothesis in A0 and in REC),
each of which must FAIL to elaborate.
Usage: python3 -I make_conformance.py <baseline report> <out .lean> [--negative]"""
import sys, re, hashlib
src, out = sys.argv[1], sys.argv[2]
negative = '--negative' in sys.argv[3:]
data = open(src, 'rb').read()
assert hashlib.sha256(data).hexdigest() == 'ba70ffec0cd5f78ae5b100bb70102b6dbf3d95d47bbb696b0b7a16bb65ea59ad', 'not the baseline blob'
text = data.decode('utf-8')
appB = text[text.index('## Appendix B'):]
labels = {'REC': 'returns_label_separation', 'A0': 'core_state_no_repeat', 'A1': 'extremal_single_visit',
          'VISITS': 'W_symbols_interval', 'COR-FIELDS': 'blank_stage_field_injective'}
blocks = {}
for lab in labels:
    m = re.search(r'^\*\*' + re.escape(lab) + r' \([^\n]*\n```lean\n(.*?)\n```', appB, re.M | re.S)
    assert m, lab
    blk = m.group(1)
    assert blk.startswith('(') and blk.endswith(' : Prop)'), (lab, blk[:40], blk[-20:])
    assert blk not in blocks.values(), ('duplicate block', lab)
    blocks[lab] = blk
lines = ['import TurmiteLean.Parity.All', '']
if not negative:
    for lab, name in labels.items():
        blk = blocks[lab]; stmt = blk[1:-len(' : Prop)')]
        lines += [f'-- {lab}: the Appendix B block, verbatim', 'open TurmiteLean TurmiteLean.Parity in', f'#check {blk}',
                  f'-- {lab}: the theorem {name} has exactly this statement', 'open TurmiteLean TurmiteLean.Parity in',
                  f'example : {stmt} := {name}', '']
else:
    a0 = blocks['A0'][1:-len(' : Prop)')]
    assert a0.count('(a b : Nat), a < b →') == 1
    a0m = a0.replace('(a b : Nat), a < b →', '(a b : Nat), BlockAligned σ₀ → a < b →')
    rec = blocks['REC'][1:-len(' : Prop)')]
    assert rec.count('(i j : Nat), i < j →') == 1
    recm = rec.replace('(i j : Nat), i < j →', '(i j : Nat), i % 2 = 1 → i < j →')
    lines += ['-- negative control 1: A0 with an inserted hypothesis `BlockAligned σ₀ →` must NOT be core_state_no_repeat',
              'open TurmiteLean TurmiteLean.Parity in', f'example : {a0m} := core_state_no_repeat', '',
              '-- negative control 2: REC with an inserted `i % 2 = 1 →` must NOT be returns_label_separation',
              'open TurmiteLean TurmiteLean.Parity in', f'example : {recm} := returns_label_separation', '']
open(out, 'w', encoding='utf-8').write('\n'.join(lines))
print('wrote', out, 'with', len(blocks), 'extracted blocks', '(negative controls)' if negative else '')
for lab, blk in blocks.items():
    print(f'  {lab}: {len(blk)} characters, sha256 {hashlib.sha256(blk.encode()).hexdigest()[:16]}')
