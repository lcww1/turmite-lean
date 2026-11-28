#!/usr/bin/env python3
"""Phase 3, Task 1 preparation: probe part 1 of EV/theorem_correspondence.md (read only).
Prints its headings, the header row of part 1, the row count, every distinct hypothesis item
with its [kind] tag and the number of rows that carry it, and the witness / range cells.
"""
import re
from collections import Counter, OrderedDict
from pathlib import Path

EV = Path('/Users/liamwelsh/Claude/turmite-lean/docs/m2_plateau_terminal_sliding_evidence')
lines = (EV / 'theorem_correspondence.md').read_text().splitlines()
for n, l in enumerate(lines, 1):
    if l.startswith('#'):
        print('%4d %s' % (n, l[:150]))
# part 1 = from the first heading that starts with '## 1' to the next '## ' heading
start = next(n for n, l in enumerate(lines) if re.match(r'^## (Part )?1\b', l))
end = next(n for n in range(start + 1, len(lines)) if lines[n].startswith('## '))
part = lines[start:end]
rows = [l for l in part if l.startswith('|')]
print('part 1: lines %d-%d; table lines %d' % (start + 1, end, len(rows)))
print('header:', rows[0][:400])
print('separator:', rows[1][:120])
body = rows[2:]
print('body rows:', len(body))


def cells(row):
    # split on ' | ' between the outer bars; cells contain no bare '|' except inside backticks?
    inner = row.strip()
    assert inner.startswith('|') and inner.endswith('|'), row[:80]
    inner = inner[1:-1]
    parts, cur, tick = [], '', False
    for ch in inner:
        if ch == '`':
            tick = not tick
        if ch == '|' and not tick:
            parts.append(cur.strip())
            cur = ''
        else:
            cur += ch
    parts.append(cur.strip())
    return parts


hyp_items = OrderedDict()
ncols = Counter()
for r in body:
    c = cells(r)
    ncols[len(c)] += 1
    for decl_h in c[3].split(' ‖ '):
        for item in decl_h.split(' · '):
            item = item.strip()
            hyp_items.setdefault(item, 0)
            hyp_items[item] += 1
print('column counts:', dict(ncols))
print('distinct hypothesis items:', len(hyp_items))
for item, cnt in hyp_items.items():
    print('  %3d  %s' % (cnt, item[:300]))
for r in body:
    c = cells(r)
    print('ROW', c[0][:60], '||', c[1][:80], '||', c[2][:40])
    print('   witness:', c[4][:260])
    print('   range  :', c[5][:260])
    print('   relation:', c[7][:200])
