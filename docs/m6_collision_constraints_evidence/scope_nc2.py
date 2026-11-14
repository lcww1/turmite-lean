"""Negative control NC2 of the scope scan (m6-collision-constraints): writes a COPY of a printed-statements file in
which the same-visited-set conjunct of the printed [S47] (column_run_excludes_changed_return) is removed: the text
from " ∧" before "TurmiteLean.Parity.visitedIter s" to the end of that statement's block. Reads one file, writes
the copy only. Usage: python3 -I scope_nc2.py <theorem_statements.txt> <out copy>"""
import re, sys
src, out = sys.argv[1], sys.argv[2]
t = open(src, encoding='utf-8').read()
key = '\nTurmiteLean.Parity.column_run_excludes_changed_return :'
assert t.count(key) == 1
start = t.index(key) + 1
m = re.compile(r'\n@?TurmiteLean\.Parity\.').search(t, start + 1)
end = m.start() if m else len(t)
block = t[start:end]
cut = ' ∧\n              TurmiteLean.Parity.visitedIter s TurmiteLean.Parity.blank TurmiteLean.Parity.emptyVisited ='
assert block.count(cut) == 1, block.count(cut)
i = block.index(cut)
new_block = block[:i]
assert new_block.rstrip().endswith('TurmiteLean.Parity.changedField (TurmiteLean.Parity.lapIter r TurmiteLean.Parity.blank) δ')
open(out, 'w', encoding='utf-8').write(t[:start] + new_block + t[end:])
print('removed from the printed column_run_excludes_changed_return:', repr(block[i:]))
