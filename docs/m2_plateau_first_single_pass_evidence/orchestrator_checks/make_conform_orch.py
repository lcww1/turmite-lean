#!/usr/bin/env python3
"""Orchestrator (plateau first single pass): generate my own conformance file from my fixed-statement file.

usage: python3 -I make_conform_orch.py <targets_fixed.lean> <out.lean>   (out must not exist)
Every `#check (PROP : Prop)` of the targets file becomes `example : PROP := @<name>` with the name of the brief's
table, in the file's order; the two definitions become `rfl` examples against my own text plus `#print`; every
name gets `#check @name` and `#print axioms name`. The output defines nothing and proves nothing new: each example
is closed by the subagent's own theorem or by `rfl`. No stage is constructed or evaluated."""
import os
import sys

src, out = sys.argv[1:3]
assert not os.path.exists(out)
NAMES = ['lapSymbols_toggleOn_iff', 'rotorOf_lapSymbols_toggleOn_ne_iff', 'no_double_pass_of_H1',
         'returnMask_nonempty', 'mask_cell_single_pass', 'single_pass_in_interval', 'firstSinglePass_exists',
         'firstSinglePass_unique', 'firstSinglePass_lt', 'firstSinglePass_three_le',
         'zero_below', 'field_shadow_upto', 'visitCount_shadow_upto', 'visited_shadow_upto', 'mask_not_double_at',
         'mask_positive_iff_singlePass', 'rotor_break', 'no_toggle_after', 'label_shadow_upto',
         'labelDifference_shift', 'first_single_pass_shadow',
         'labelDifference_zero_on_gamma', 'gap_bound', 'gap_bound_parity', 'gap_six', 'margin_bound',
         'margin_bound_parity', 'margin_five', 'contact_bounds_exists', 'first_single_pass_contact']
DEFS = ['SinglePass', 'FirstSinglePass']
text = open(src, encoding='utf-8').read()
NS = 'TurmiteLean.Highways.PlateauFirstContact'
OPEN = 'open TurmiteLean.Parity GrowthClock AreaClock ZeroTours Plateau PlateauSeparation'
assert text.count(OPEN + '\n') == 1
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
assert len(checks) == len(NAMES) == 30, (len(checks), len(NAMES))
# the comment line above each #check names the theorem: "-- L1 lapSymbols_toggleOn_iff"
for name, lab in zip(NAMES, labels):
    assert lab.split()[1] == name, (name, lab)
D1 = ('def SinglePass (i j k : Nat) (x : Cell) : Prop :=\n'
      '  returnMask i j x ∧ visitCount (lapIter (i + k) Parity.blank) x = 1\n')
D2 = ('def FirstSinglePass (i j τ : Nat) : Prop :=\n'
      '  (∃ x, SinglePass i j τ x) ∧ ∀ k, k < τ → ∀ x, ¬ SinglePass i j k x\n')
assert text.count(D1) == 1 and text.count(D2) == 1
o = ['import TurmiteLean.Highways.PlateauFirstContact.Bounds', '',
     '/-! Orchestrator conformance check (plateau first single pass): each fixed proposition of `targets_fixed.lean`,',
     'verbatim, is closed by the subagent\'s theorem of the agreed name; the two definitions are compared with my text',
     'by `rfl`. Nothing here is evaluated; no stage, return time or tour is computed. -/',
     'namespace ' + NS,
     OPEN, '',
     'example : SinglePass = fun (i j k : Nat) (x : Cell) =>',
     '    (returnMask i j x ∧ visitCount (lapIter (i + k) Parity.blank) x = 1) := rfl',
     '#print SinglePass',
     'example : FirstSinglePass = fun (i j τ : Nat) =>',
     '    ((∃ x, SinglePass i j τ x) ∧ ∀ k, k < τ → ∀ x, ¬ SinglePass i j k x) := rfl',
     '#print FirstSinglePass', '']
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
