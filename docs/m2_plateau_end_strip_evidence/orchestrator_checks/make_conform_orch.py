#!/usr/bin/env python3
"""Orchestrator (plateau end strip): generate my own conformance file from my fixed-statement file.

usage: python3 -I make_conform_orch.py <targets_fixed.lean> <out.lean>   (out must not exist)
Every `#check (PROP : Prop)` of the targets file becomes `example : PROP := @<name>` with the name of the brief's
table, in the file's order; the two definitions become `rfl` examples against my own text plus `#print`; every
name gets `#check @name` and `#print axioms name`. The output defines nothing and proves nothing new: each example
is closed by the subagent's own theorem or by `rfl`. No stage is constructed or evaluated."""
import os
import sys

src, out = sys.argv[1:3]
assert not os.path.exists(out)
NAMES = ['labelDifference_admissible', 'field_eq_toggle', 'returnMask_visitCount_zero',
         'returnMask_visitCount_one_zero', 'returnMask_not_companion', 'returnMask_visitCount_two_zero',
         'returnMask_off_origin_curves', 'field_shadow', 'visitCount_shadow', 'visited_shadow',
         'same_plateau_visited_eq', 'firstReturn_odd', 'lastReturn_even', 'firstReturn_ne_lastReturn',
         'nonempty_proper', 'end_strip_records_ne', 'collision_margin', 'collision_margin_odd',
         'collision_margin_exists',
         'equal_visited_mem_plateau', 'end_strip_isolated', 'last_odd_return_mem', 'last_odd_return_isolated',
         'third_last_odd_return_mem', 'third_last_odd_return_isolated',
         'H4_lower', 'H4_unbounded', 'tour_H4_mono', 'tour_H4_unbounded', 'tour_H4_strict_increase',
         'late_nonempty_plateau', 'infinitely_many_isolated_odd_returns']
DEFS = ['labelDifference', 'returnMask']
text = open(src, encoding='utf-8').read()
NS = 'TurmiteLean.Highways.PlateauSeparation'
body = text[text.index('namespace ' + NS):text.index('end ' + NS)]
blocks = []
for l in body.split('\n'):
    if l[:1] not in ('', ' '):
        blocks.append([l])
    elif l.strip() and blocks:
        blocks[-1].append(l)
checks, labels = [], []
last_comment = ''
for blk in blocks:
    s = '\n'.join(blk)
    if s.startswith('-- ') and not s.startswith('-- ====='):
        last_comment = s[3:].strip()
    if s.startswith('#check ('):
        assert s.rstrip().endswith(': Prop)'), s
        s = s[len('#check ('):]
        checks.append(s[:s.rindex(': Prop)')].rstrip())
        labels.append(last_comment)
assert len(checks) == len(NAMES) == 32, (len(checks), len(NAMES))
# the comment line above each #check names the theorem: "-- S1 labelDifference_admissible"
for name, lab in zip(NAMES, labels):
    assert lab.split()[1] == name, (name, lab)
assert text.count('noncomputable def labelDifference (i j : Nat) : Labels :=\n'
                  '  fun q => historyParity Parity.blank blank_blockAligned i q + historyParity Parity.blank blank_blockAligned j q\n') == 1
assert text.count('def returnMask (i j : Nat) : Cell → Prop := changeMask (labelDifference i j)\n') == 1
o = ['import TurmiteLean.Highways.PlateauSeparation.Infinitude', '',
     '/-! Orchestrator conformance check (plateau end strip): each fixed proposition of `targets_fixed.lean`, verbatim,',
     'is closed by the subagent\'s theorem of the agreed name; the two definitions are compared with my text by `rfl`.',
     'Nothing here is evaluated; no stage, return time or tour is computed. -/',
     'namespace ' + NS,
     'open TurmiteLean.Parity GrowthClock AreaClock ZeroTours Plateau', '',
     'example : labelDifference = fun (i j : Nat) => ((fun q => historyParity Parity.blank blank_blockAligned i q +',
     '    historyParity Parity.blank blank_blockAligned j q) : Labels) := rfl',
     '#print labelDifference',
     'example : returnMask = fun (i j : Nat) => (changeMask (labelDifference i j) : Cell → Prop) := rfl',
     '#print returnMask', '']
for name, prop in zip(NAMES, checks):
    o.append('example : %s := @%s' % (prop, name))
o.append('')
for name in DEFS + NAMES:
    o.append('#check @%s' % name)
    o.append('#print axioms %s' % name)
o.append('')
o.append('end ' + NS)
open(out, 'w', encoding='utf-8').write('\n'.join(o) + '\n')
print('written %s: %d examples for theorems, %d rfl examples for definitions (%s)' % (out, len(NAMES), len(DEFS), ', '.join(DEFS)))
