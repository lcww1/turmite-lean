"""Negative control NC2 of the scope scan (m6-stage3-oc-witness): writes a COPY of a printed-statements file in which the
`¬` of the printed [S28] (stage3_odd_cell_off_origin_curve) is removed. Reads one file, writes the copy only.
Adapted from docs/m6_collision_constraints_evidence/scope_nc2.py.
Usage: python3 -I scope_nc2.py <theorem_statements.txt> <out copy>"""
import re, sys
src, out = sys.argv[1], sys.argv[2]
t = open(src, encoding='utf-8').read()
key = '\nTurmiteLean.Parity.stage3_odd_cell_off_origin_curve :'
assert t.count(key) == 1
start = t.index(key) + 1
m = re.compile(r'\n@?TurmiteLean\.Parity\.').search(t, start + 1)
end = m.start() if m else len(t)
block = t[start:end]
assert block.count('¬') == 1, block.count('¬')
new_block = block.replace('¬', '')
open(out, 'w', encoding='utf-8').write(t[:start] + new_block + t[end:])
print('removed the single ¬ from the printed stage3_odd_cell_off_origin_curve:')
print('  before:', ' '.join(block.split()))
print('  after: ', ' '.join(new_block.split()))
