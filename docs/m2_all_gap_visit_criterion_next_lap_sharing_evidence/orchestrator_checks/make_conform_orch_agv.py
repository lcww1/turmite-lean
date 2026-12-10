#!/usr/bin/env python3
"""Orchestrator (agv, the all-gap visit criterion and public next-lap sharing): generate my own contract check from
my fixed-statement file and my hand-written contract part. Text processing only; runs nothing.
usage: python3 -I make_conform_orch_agv.py <targets_fixed.lean> <conform_part2.lean.txt> <out.lean> real|precheck
       (out must not exist)
The two `#check (PROP : Prop)` commands of the targets file (names in the comment lines above them) become
  Part 1: `example : PROP := @name`, PROP copied verbatim;
  Part 2: the contract part, copied verbatim from its file (the commission's notation as local abbreviations;
          C1 to C14);
  Part 3: `#check (PROP : Prop)` and `#check @name`, with proof terms printed and plainly, and `#print axioms`.
Mode `real` imports the public import path of the new modules. Mode `precheck` imports only existing modules and
states the Part 2 examples in a section whose two hypotheses, named as the two theorems, are the fixed
propositions: it shows that my examples elaborate, before the modules exist; it has no Part 1 and no Part 3 and
proves nothing about the theorems. No stage is constructed or evaluated."""
import os, re, sys
src, p2, out, mode = sys.argv[1:5]
assert mode in ('real', 'precheck')
assert not os.path.exists(out)
text = open(src, encoding='utf-8').read()
part2 = open(p2, encoding='utf-8').read()
NS = 'TurmiteLean.Highways.PlateauAllGapSharing'
OLD = 'TurmiteLean.Highways.PlateauFirstContactVisitCount'
OPEN = 'open TurmiteLean.Parity PlateauSeparation PlateauFirstContact'
TARGETS = [('TA', 'topRight_cell_shares_iff_visit'), ('TB', 'topRight_cell_shares_of_onGamma_succ')]
assert text.count(OPEN + '\n') == 1
body = text[text.index('namespace ' + NS):text.index('end ' + NS)]
assert body.count('#check (') == len(TARGETS)
def prop(tag, name):
    head = '-- %s %s\n#check (' % (tag, name)
    assert body.count(head) == 1, head
    rest = body[body.index(head) + len(head):]
    m = re.search(r' : Prop\)\n', rest)
    return rest[:m.start()].rstrip()
P = {tag: prop(tag, name) for tag, name in TARGETS}
for tag in P:
    assert P[tag].startswith('∀ (u v ρ : Nat), u % 2 = 1 → v % 2 = 1 → u < v → BlankReturnDataEq u v → FirstSinglePass u v ρ →'), tag
assert part2.startswith('namespace AgvContract\n') and part2.rstrip('\n').endswith('end AgvContract')
OPENLINE = '  ' + NS + '\n'
assert part2.count(OPENLINE) == 1
n_ex = len(re.findall(r'(?m)^example ', part2))
labels = re.findall(r'(?m)^-- (C\d+):', part2)
assert labels == ['C%d' % i for i in range(1, len(labels) + 1)] and len(labels) == n_ex, (labels, n_ex)
if mode == 'real':
    o = ['import ' + NS + '.NextLapSharing',
         'import ' + OLD + '.ShortestGap',          # C12 and C13 use the accepted theorem of 0a9680af
         'import TurmiteLean.Highways.PlateauTopRightCell.FirstContact', '',
         '/-! Orchestrator contract check (the all-gap visit criterion and public next-lap sharing).',
         'Part 1: the two fixed propositions of `targets_fixed.lean`, verbatim, are closed by the theorems of the agreed',
         'names. Part 2: the commission\'s contracts, written in the commission\'s notation with eight local',
         'abbreviations, are closed by the two new theorems: both directions of A, the implication B, and the binding',
         'example, which obtains the existing cell of `topRight_cell_ne_first_contact` once and applies A and B to that',
         'very witness and its literal south side. Part 3 prints the targets and the theorems. Nothing here is',
         'evaluated; no stage, visit count, return time, walk, footprint, tiling or curve is computed. -/', '',
         'namespace ' + NS, OPEN, '',
         '-- Part 1']
    for tag, name in TARGETS:
        o += ['example : %s := @%s' % (P[tag], name), '']
    o += ['end ' + NS, ''] + part2.rstrip('\n').split('\n') + ['', 'namespace ' + NS, OPEN, '']
    for tag, name in TARGETS:
        o += ['-- Part 3: target, then theorem, proof terms printed (%s %s)' % (tag, name),
              'set_option pp.proofs true in', '#check (%s : Prop)' % P[tag],
              'set_option pp.proofs true in', '#check @%s' % name,
              '-- Part 3: target, then theorem, plain (%s %s)' % (tag, name),
              '#check (%s : Prop)' % P[tag], '#check @%s' % name, '#print axioms %s' % name, '']
    o += ['end ' + NS]
else:
    lines = part2.replace(OPENLINE, '').rstrip('\n').split('\n')
    assert lines[0] == 'namespace AgvContract' and lines[-1] == 'end AgvContract'
    k = next(i for i, l in enumerate(lines) if l == '')          # the blank line after the `open` block
    o = ['import ' + OLD + '.ShortestGap',
         'import TurmiteLean.Highways.PlateauTopRightCell.FirstContact', '',
         '/-! Orchestrator PRE-CHECK of the contract examples, made before the new modules exist. The two fixed',
         'propositions are HYPOTHESES of the section (named as the two theorems will be); nothing is proved about them.',
         'It only shows that the Part 2 examples elaborate against the existing modules. Nothing is evaluated. -/', '',
         'namespace AgvContractPrecheck'] + lines[1:k] + ['', 'section']
    for tag, name in TARGETS:
        o += ['variable (%s : %s)' % (name, P[tag])]
    o += ['include ' + ' '.join(name for _, name in TARGETS)] + lines[k:-1] + ['end', '', 'end AgvContractPrecheck']
open(out, 'w', encoding='utf-8').write('\n'.join(o) + '\n')
print('written %s (%s): %d lines; Part 2 has %d examples (%s to %s); %d targets' % (
    out, mode, '\n'.join(o).count('\n') + 1, n_ex, labels[0], labels[-1], len(TARGETS)))
