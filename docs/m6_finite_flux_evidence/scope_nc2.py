"""Negative control 2 of the scope scan (m6-finite-flux): writes a COPY of a printed-statements file in which the
upper boundary term of the printed [S15] (column_visit_flux) is removed: the text from " -" before "(-1) ^ L *" to the
end of that statement's block. Usage: python3 -I scope_nc2.py <theorem_statements.txt> <out copy>"""
import re, sys
src, out = sys.argv[1], sys.argv[2]
t = open(src, encoding='utf-8').read()
start = t.index('\nTurmiteLean.Parity.column_visit_flux :') + 1
m = re.compile(r'\nTurmiteLean\.Parity\.').search(t, start + 1)
end = m.start() if m else len(t)
block = t[start:end]
i = block.index(' -\n      (-1) ^ L *')
assert block.count('(-1) ^ L *') == 1
new_block = block[:i] + ('\n' if block.endswith('\n') else '')
assert 'side := TurmiteLean.Side.south }' in new_block and '↑L' not in new_block.split('fun a =>', 1)[1]
open(out, 'w', encoding='utf-8').write(t[:start] + new_block + t[end:])
print('removed from the printed column_visit_flux:', repr(block[i:][:200]))
