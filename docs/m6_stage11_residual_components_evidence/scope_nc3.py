"""Negative control NC3 of the scope scan (m6-stage11-residual-components): writes a COPY of a printed-statements file
in which the `¬` of the printed [S19] (stage11_no_allOddCornerFreeResidual) is removed. Reads one file, writes the copy
only. Adapted by this milestone's agent from docs/m6_stage9_residual_components_evidence/scope_nc3.py.
Usage: python3 -I scope_nc3.py <theorem_statements.txt> <out copy>"""
import re, sys
src, out = sys.argv[1], sys.argv[2]
t = open(src, encoding='utf-8').read()
key = '\nTurmiteLean.Parity.stage11_no_allOddCornerFreeResidual :'
assert t.count(key) == 1
start = t.index(key) + 1
m = re.compile(r'\n@?TurmiteLean\.Parity\.').search(t, start + 1)
end = m.start() if m else len(t)
block = t[start:end]
assert block.count('¬') == 1, block.count('¬')
new_block = block.replace('¬', '')
open(out, 'w', encoding='utf-8').write(t[:start] + new_block + t[end:])
print('removed the single ¬ from the printed stage11_no_allOddCornerFreeResidual:')
print('  before:', ' '.join(block.split()))
print('  after: ', ' '.join(new_block.split()))
