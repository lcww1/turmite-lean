#!/usr/bin/env python3
"""Orchestrator (plateau mask arcs and slide failure): generate my own conformance file from my fixed-statement file.

usage: python3 -I make_conform_orch.py <targets_fixed.lean> <out.lean> <root module> [<second root module> ...]
(out must not exist)
Every `#check (PROP : Prop)` of the targets file becomes `example : PROP := @<name>`, the name being the one in the
comment line above it ("-- F2 returnMask_arcs_before_firstSinglePass"), in the file's order; every name gets
`#check @name`, `#check (PROP : Prop)` again (so that the two printed forms can be compared line by line) and
`#print axioms name`. The output defines nothing and proves nothing new: each example is closed by the subagent's own
theorem. No stage is constructed or evaluated."""
import os
import re
import sys

src, out = sys.argv[1:3]
roots = sys.argv[3:]
assert roots and not os.path.exists(out)
text = open(src, encoding='utf-8').read()
NS = 'TurmiteLean.Highways.PlateauSlideFailure'
OPEN = 'open TurmiteLean.Parity PlateauSeparation PlateauFirstContact'
assert text.count(OPEN + '\n') == 1
body = text[text.index('namespace ' + NS):text.index('end ' + NS)]
blocks = []
for l in body.split('\n'):
    if l[:1] not in ('', ' '):
        blocks.append([l])
    elif l.strip() and blocks:
        blocks[-1].append(l)
checks, names = [], []
last = None
for blk in blocks:
    s = '\n'.join(blk)
    m = re.match(r'^-- (F2|F3a|F3b) ([A-Za-z0-9_]+)( \(.*\))?$', s)
    if m:
        last = m.group(2)
    if s.startswith('#check ('):
        m2 = re.search(r':\s*Prop\)\s*$', s)   # the closing ': Prop)' may be wrapped onto its own line
        assert m2, s
        assert last is not None, s[:60]
        checks.append(s[len('#check ('):m2.start()].rstrip())
        names.append(last)
        last = None
assert names == ['returnMask_arcs_before_firstSinglePass', 'two_step_slide_fails_iff', 'two_step_slide_fails_iff_of_lt'], names
assert len(checks) == 3
o = ['import ' + r for r in roots] + ['',
     '/-! Orchestrator conformance check (plateau mask arcs and slide failure): each fixed proposition of',
     '`targets_fixed.lean`, verbatim, is closed by the subagent\'s theorem of the agreed name. Nothing here is evaluated;',
     'no stage, return time or tour is computed. -/',
     'namespace ' + NS,
     OPEN, '']
for name, prop in zip(names, checks):
    o.append('example : %s := @%s' % (prop, name))
o.append('')
for name, prop in zip(names, checks):
    o.append('-- ##### target, then theorem: %s' % name)
    o.append('#check (%s : Prop)' % prop)
    o.append('#check @%s' % name)
    o.append('#print axioms %s' % name)
o.append('')
o.append('end ' + NS)
open(out, 'w', encoding='utf-8').write('\n'.join(o) + '\n')
print('written %s: %d examples for theorems; names: %s' % (out, len(names), ', '.join(names)))
