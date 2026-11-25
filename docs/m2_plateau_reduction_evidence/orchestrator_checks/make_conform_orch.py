#!/usr/bin/env python3
"""Orchestrator: generate my own conformance file from my fixed-statement file.

usage: python3 -I make_conform_orch.py <targets_fixed.lean> <out.lean>   (out must not exist)
Every `#check (PROP : Prop)` of the targets file becomes `example : PROP := @<name>` with the name of the brief's
table, in the file's order; the seven definitions become `rfl` examples against my own text plus `#print`; every
name gets `#check @name` and `#print axioms name`. The output defines nothing and proves nothing new: each example
is closed by the subagent's own theorem or by `rfl`."""
import os
import re
import sys

src, out = sys.argv[1:3]
assert not os.path.exists(out)
NAMES = ['finish_eq_T_firstReturn', 'start_eq_T_lastReturn', 'zeroGap_eq',
         'footprint_nodup', 'footprint_length', 'mem_footprint',
         'area_of_mem_interval', 'area_eq_iff_mem_interval', 'area_eq_iff_presented', 'plateau_correspondence',
         'firstReturn_le_lastReturn_succ', 'empty_iff_same_tour', 'empty_no_return', 'singleton_return',
         'proper_interval', 'zeroGap_eq_zero_iff',
         'presenting_length', 'equal_visited_same_plateau', 'odd_collision_same_plateau',
         'zeroGap_lt', 'Z_zero', 'three_Z_lt', 'first_hits_le', 'time_lt_area_exp',
         'gap_of_equalVisited', 'equalVisited_of_gap', 'zeroWork_of_gap', 'gap_of_zeroWork', 'timeArea_of_zeroWork',
         'zeroWork_of_timeArea',
         'equalVisitedBound_iff_gapBound', 'gapBound_imp_zeroWorkBound', 'zeroWorkBound_imp_gapBound',
         'zeroWorkBound_iff_timeAreaBound', 'polynomial_bounds_equivalent']
text = open(src, encoding='utf-8').read()
body = text[text.index('namespace TurmiteLean.Highways.Plateau'):text.index('end TurmiteLean.Highways.Plateau')]
blocks = []
for l in body.split('\n'):
    if l[:1] not in ('', ' '):
        blocks.append([l])
    elif l.strip() and blocks:
        blocks[-1].append(l)
checks, defs = [], []
for blk in blocks:
    s = '\n'.join(blk)
    if s.startswith('#check ('):
        assert s.rstrip().endswith(': Prop)'), s
        s = s[len('#check ('):]
        checks.append(s[:s.rindex(': Prop)')].rstrip())
    elif re.match(r'^(noncomputable )?def ', s):
        defs.append(s)
assert len(checks) == len(NAMES) == 35, (len(checks), len(NAMES))
assert len(defs) == 7, len(defs)
o = ['import TurmiteLean.Highways.Plateau.Exponential', 'import TurmiteLean.Highways.Plateau.Polynomial', '',
     '/-! Orchestrator conformance check (plateau reduction): each fixed proposition of `targets_fixed.lean`, verbatim,',
     'is closed by the subagent\'s theorem of the agreed name; the seven definitions are compared with my text by `rfl`.',
     'Nothing here is evaluated; no trajectory, return time or tour is computed. -/',
     'namespace TurmiteLean.Highways.Plateau',
     'open TurmiteLean.Parity GrowthClock AreaClock ZeroTours Footprint PrefixClock', '']
defnames = []
for d in defs:
    m = re.match(r'^(?:noncomputable )?def (\w+) \((\w+) : Nat\) : (\w+(?: \w+)?) :=\s*(.*)$', d, re.S)
    assert m, d
    name, var, ty, rhs = m.group(1), m.group(2), m.group(3), m.group(4).strip()
    defnames.append(name)
    o.append('example : %s = fun (%s : Nat) => (%s : %s) := rfl' % (name, var, rhs if '\n' not in rhs else '\n  ' + rhs, ty))
    o.append('#print %s' % name)
o.append('')
for name, prop in zip(NAMES, checks):
    o.append('example : %s := @%s' % (prop, name))
o.append('')
for name in defnames + NAMES:
    o.append('#check @%s' % name)
    o.append('#print axioms %s' % name)
o.append('')
o.append('end TurmiteLean.Highways.Plateau')
open(out, 'w', encoding='utf-8').write('\n'.join(o) + '\n')
print('written %s: %d examples for theorems, %d rfl examples for definitions (%s)' % (out, len(NAMES), len(defs), ', '.join(defnames)))
