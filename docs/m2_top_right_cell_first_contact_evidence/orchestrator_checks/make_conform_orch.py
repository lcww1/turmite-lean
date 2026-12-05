#!/usr/bin/env python3
"""Orchestrator (the top-right footprint cell and first contact): generate my own conformance file from my
fixed-statement file. Text processing only; runs nothing.

usage: python3 -I make_conform_orch.py <targets_fixed.lean> <out.lean>      (out must not exist)

The one `#check (PROP : Prop)` of the targets file (its name is in the comment line above it,
"-- T1 topRight_cell_ne_first_contact") becomes
  (1) `example : PROP := @topRight_cell_ne_first_contact`, PROP copied verbatim;
then, written here from the COMMISSION'S notation (TopRight, t, F as local abbreviations of this file):
  (2) the contract for ordered odd u < v with BlankReturnDataEq u v and FirstSinglePass u v ρ;
  (3) the commissioned case: the further hypotheses 4 ≤ ρ and ¬ BlankReturnDataEq (u + 2) (v + 2);
  (4) the same at ρ = 4;
each closed by the published theorem applied to its hypotheses. Then `#check (PROP : Prop)` and `#check @name`,
once with proof terms printed and once plainly (so that the printed forms can be compared), and `#print axioms`.
The output proves nothing new: every example is closed by the subagent's own theorem. No stage is constructed or
evaluated."""
import os
import re
import sys

src, out = sys.argv[1:3]
assert not os.path.exists(out)
text = open(src, encoding='utf-8').read()
NS = 'TurmiteLean.Highways.PlateauTopRightCell'
OPEN = 'open TurmiteLean.Parity PlateauSeparation PlateauFirstContact'
NAME = 'topRight_cell_ne_first_contact'
assert text.count(OPEN + '\n') == 1
body = text[text.index('namespace ' + NS):text.index('end ' + NS)]
assert body.count('-- T1 ' + NAME + '\n#check (') == 1 and body.count('#check (') == 1
start = body.index('#check (') + len('#check (')
m = re.search(r':\s*Prop\)\s*$', body.rstrip())
assert m
prop = body[start:m.start()].rstrip()
assert prop.startswith('∀ (u v ρ : Nat),') and prop.endswith('c ≠ y)')

CONTRACT = '''∃ c : Cell, TopRight (F u v) c ∧
      departureCount Parity.blank (t u) (t v - t u) c = 1 ∧
      (∀ y : Cell, SinglePass u v %s y → c ≠ y)'''
o = ['import ' + NS + '.FirstContact', '',
     '/-! Orchestrator conformance check (the top-right footprint cell and first contact). Part 1: the fixed',
     'proposition of `targets_fixed.lean`, verbatim, is closed by the subagent\'s theorem of the agreed name. Part 2: the',
     'commission\'s statement contract, written in the commission\'s notation with three local abbreviations, is closed',
     'by the published theorem applied to its hypotheses — in general, in the commissioned case (4 ≤ ρ and failure of',
     'the immediate two-step slide) and at ρ = 4. Part 3 prints the target and the theorem. Nothing here is evaluated;',
     'no stage, return time, walk or footprint is computed. -/',
     '',
     'namespace ' + NS, OPEN, '',
     '-- Part 1',
     'example : %s := @%s' % (prop, NAME), '',
     'end ' + NS, '',
     'namespace TrfContract',
     'open TurmiteLean TurmiteLean.Parity TurmiteLean.Highways.PlateauSeparation',
     '  TurmiteLean.Highways.PlateauFirstContact TurmiteLean.Highways.PlateauTopRightCell', '',
     '/-- The commission: "TopRight merely abbreviates the displayed predicate." -/',
     'abbrev TopRight (F : List Cell) (c : Cell) : Prop :=',
     '  c ∈ F ∧ (∀ d ∈ F, d.2 ≤ c.2) ∧ (∀ d ∈ F, d.2 = c.2 → d.1 ≤ c.1)', '',
     '/-- The commission\'s t(r). -/',
     'noncomputable abbrev t (r : Nat) : Nat := returnTime Parity.blank blank_blockAligned.finiteRotorSupport r', '',
     '/-- The commission\'s F: the half-open walk footprint between the two return times. -/',
     'noncomputable abbrev F (u v : Nat) : List Cell := walkFootprint Parity.blank (t u) (t v)', '',
     '-- Part 2, the contract (the commission\'s c★ is written c)',
     'example (u v ρ : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1) (huv : u < v)',
     '    (h : BlankReturnDataEq u v) (hρ : FirstSinglePass u v ρ) :',
     '    ' + CONTRACT % 'ρ' + ' :=',
     '  %s u v ρ hu hv huv h hρ' % NAME, '',
     '-- Part 2, the commissioned case: 4 ≤ ρ and failure of the immediate two-step slide',
     'example (u v ρ : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1) (huv : u < v)',
     '    (h : BlankReturnDataEq u v) (hρ : FirstSinglePass u v ρ)',
     '    (_h4 : 4 ≤ ρ) (_hfail : ¬ BlankReturnDataEq (u + 2) (v + 2)) :',
     '    ' + CONTRACT % 'ρ' + ' :=',
     '  %s u v ρ hu hv huv h hρ' % NAME, '',
     '-- Part 2, the commissioned case at ρ = 4',
     'example (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1) (huv : u < v)',
     '    (h : BlankReturnDataEq u v) (hρ : FirstSinglePass u v 4)',
     '    (_hfail : ¬ BlankReturnDataEq (u + 2) (v + 2)) :',
     '    ' + CONTRACT % '4' + ' :=',
     '  %s u v 4 hu hv huv h hρ' % NAME, '',
     'end TrfContract', '',
     'namespace ' + NS, OPEN, '',
     '-- Part 3: target, then theorem, proof terms printed',
     'set_option pp.proofs true in',
     '#check (%s : Prop)' % prop,
     'set_option pp.proofs true in',
     '#check @%s' % NAME,
     '-- Part 3: target, then theorem, plain',
     '#check (%s : Prop)' % prop,
     '#check @%s' % NAME,
     '#print axioms %s' % NAME, '',
     'end ' + NS]
open(out, 'w', encoding='utf-8').write('\n'.join(o) + '\n')
print('written %s: %d lines; 4 examples; theorem name %s' % (out, len(o), NAME))
