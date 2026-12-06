#!/usr/bin/env python3
"""Orchestrator (lower-row separation and the equality case): generate my own contract check from my fixed-statement
file. Text processing only; runs nothing.
usage: python3 -I make_conform_orch_lrs.py <targets_fixed.lean> <out.lean>      (out must not exist)
The two `#check (PROP : Prop)` commands of the targets file (names in the comment lines above them) become
  Part 1: `example : PROP := @name`, PROP copied verbatim;
then, written here from the COMMISSION'S notation (TopRight, t, F, T, δ as local abbreviations of this file):
  Part 2: C1 the WHOLE four-conjunct contract, the cell chosen once; C2 the same at ρ = 4; C3 the contract with the
  two further hypotheses 4 ≤ ρ and ¬ BlankReturnDataEq (u + 2) (v + 2) (unused); C4 the boundary rows y.2 = −1 and
  c.2 = 0; C5 the support side of a first-contact cell; C6 the contract's fourth conjunct with an inhabited side;
each closed by the two published theorems (the existing topRight_cell_ne_first_contact and the new ones).
  Part 3: `#check (PROP : Prop)` and `#check @name`, with proof terms printed and plainly, and `#print axioms`.
The output proves nothing new. No stage is constructed or evaluated."""
import os, re, sys
src, out = sys.argv[1:3]
assert not os.path.exists(out)
text = open(src, encoding='utf-8').read()
NS = 'TurmiteLean.Highways.PlateauLowerRowSeparation'
OPEN = 'open TurmiteLean.Parity PlateauSeparation PlateauFirstContact'
N1, N2 = 'topRight_cell_not_connected_lower_support', 'singlePass_support_side'
assert text.count(OPEN + '\n') == 1
body = text[text.index('namespace ' + NS):text.index('end ' + NS)]
assert body.count('#check (') == 2
def prop(tag, name):
    head = '-- %s %s\n#check (' % (tag, name)
    assert body.count(head) == 1
    rest = body[body.index(head) + len(head):]
    m = re.search(r' : Prop\)\n', rest)
    return rest[:m.start()].rstrip()
P1, P2 = prop('T1', N1), prop('T2', N2)
assert P1.startswith('∀ (u v : Nat),') and P1.endswith('⟨c, s⟩ ⟨y, b⟩')
assert P2.startswith('∀ (u v ρ : Nat) (y : Cell),') and P2.endswith('⟨y, b⟩ = 1')
HYP = '(u v %s: Nat) (hu : u %% 2 = 1) (hv : v %% 2 = 1) (huv : u < v)\n    (h : BlankReturnDataEq u v)'
CONTRACT = '''∃ c : Cell, TopRight (F u v) c ∧
      departureCount Parity.blank (t u) (t v - t u) c = 1 ∧
      (∀ y : Cell, SinglePass u v %(r)s y → c ≠ y) ∧
      (∀ y : Cell, SinglePass u v %(r)s y → y.2 ≤ -1 →
        ∀ b : Side, δ u v ⟨y, b⟩ = 1 →
        ∀ s : Side, ¬ (T u).CurveConnected ⟨c, s⟩ ⟨y, b⟩)'''
PROOF = '''  obtain ⟨c, hc, hd, hne⟩ := topRight_cell_ne_first_contact u v %(r)s hu hv huv h hρ
  exact ⟨c, hc, hd, hne, fun y _ hy b hb s =>
    topRight_cell_not_connected_lower_support u v hu hv huv h c hc y hy b hb s⟩'''
o = ['import ' + NS + '.TopRightCell', 'import TurmiteLean.Highways.PlateauTopRightCell.FirstContact', '',
     '/-! Orchestrator contract check (lower-row separation). Part 1: the two fixed propositions of',
     '`targets_fixed.lean`, verbatim, are closed by the theorems of the agreed names. Part 2: the commission\'s contract,',
     'written in the commission\'s notation with five local abbreviations, is closed by the existing public theorem',
     '`topRight_cell_ne_first_contact` and the new one, the cell being chosen once. Part 3 prints the targets and the',
     'theorems. Nothing here is evaluated; no stage, return time, walk, footprint, tiling or curve is computed. -/', '',
     'namespace ' + NS, OPEN, '',
     '-- Part 1',
     'example : %s := @%s' % (P1, N1), '',
     'example : %s := @%s' % (P2, N2), '',
     'end ' + NS, '',
     'namespace LrsContract',
     'open TurmiteLean TurmiteLean.Parity TurmiteLean.Highways.PlateauSeparation',
     '  TurmiteLean.Highways.PlateauFirstContact TurmiteLean.Highways.PlateauTopRightCell',
     '  TurmiteLean.Highways.PlateauLowerRowSeparation', '',
     '/-- The commission: "TopRight F c abbreviates" the displayed predicate. -/',
     'abbrev TopRight (F : List Cell) (c : Cell) : Prop :=',
     '  c ∈ F ∧ (∀ d ∈ F, d.2 ≤ c.2) ∧ (∀ d ∈ F, d.2 = c.2 → d.1 ≤ c.1)', '',
     '/-- The commission\'s t(i). -/',
     'noncomputable abbrev t (i : Nat) : Nat := returnTime Parity.blank blank_blockAligned.finiteRotorSupport i', '',
     '/-- The commission\'s F: the actual half-open footprint between the two return times. -/',
     'noncomputable abbrev F (u v : Nat) : List Cell := walkFootprint Parity.blank (t u) (t v)', '',
     '/-- The commission\'s Tᵢ. -/',
     'noncomputable abbrev T (i : Nat) : Configuration := tiling (lapIter i Parity.blank)', '',
     '/-- The commission\'s δ. -/',
     'noncomputable abbrev δ (u v : Nat) : Labels := labelDifference u v', '',
     '-- C1: the whole contract (the commission\'s c★ is written c; it is chosen once, before y, b and s)',
     'example ' + HYP % 'ρ ' + ' (hρ : FirstSinglePass u v ρ) :',
     '    ' + CONTRACT % {'r': 'ρ'} + ' := by', PROOF % {'r': 'ρ'}, '',
     '-- C2: the whole contract at ρ = 4',
     'example ' + HYP % '' + ' (hρ : FirstSinglePass u v 4) :',
     '    ' + CONTRACT % {'r': '4'} + ' := by', PROOF % {'r': '4'}, '',
     '-- C3: the whole contract in the terminal ρ ≥ 4 setting (neither further hypothesis is used)',
     'example ' + HYP % 'ρ ' + ' (hρ : FirstSinglePass u v ρ)',
     '    (_h4 : 4 ≤ ρ) (_hfail : ¬ BlankReturnDataEq (u + 2) (v + 2)) :',
     '    ' + CONTRACT % {'r': 'ρ'} + ' := by', PROOF % {'r': 'ρ'}, '',
     '-- C4: the boundary rows, y.2 = −1 and c.2 = 0, every support side b and every side s',
     'example : ∀ (u v : Nat), u % 2 = 1 → v % 2 = 1 → u < v → BlankReturnDataEq u v →',
     '    ∀ c : Cell, TopRight (F u v) c → c.2 = 0 → ∀ y : Cell, y.2 = -1 →',
     '      ∀ b : Side, δ u v ⟨y, b⟩ = 1 → ∀ s : Side, ¬ (T u).CurveConnected ⟨c, s⟩ ⟨y, b⟩ :=',
     '  fun u v hu hv huv h c hc _ y hy b hb s =>',
     '    topRight_cell_not_connected_lower_support u v hu hv huv h c hc y (Int.le_of_eq hy) b hb s', '',
     '-- C5: SinglePass supplies a support side',
     'example (u v ρ : Nat) (y : Cell) (hy : SinglePass u v ρ y) : ∃ b : Side, δ u v ⟨y, b⟩ = 1 :=',
     '  singlePass_support_side u v ρ y hy', '',
     '-- C6: for the cell of the contract, every first-contact cell in a row ≤ −1 HAS a support side, and no side of',
     '-- the cell is connected to it',
     'example ' + HYP % 'ρ ' + ' (hρ : FirstSinglePass u v ρ) :',
     '    ∃ c : Cell, TopRight (F u v) c ∧ ∀ y : Cell, SinglePass u v ρ y → y.2 ≤ -1 →',
     '      ∃ b : Side, δ u v ⟨y, b⟩ = 1 ∧ ∀ s : Side, ¬ (T u).CurveConnected ⟨c, s⟩ ⟨y, b⟩ := by',
     '  obtain ⟨c, hc, _, _⟩ := topRight_cell_ne_first_contact u v ρ hu hv huv h hρ',
     '  refine ⟨c, hc, fun y hy hrow => ?_⟩',
     '  obtain ⟨b, hb⟩ := singlePass_support_side u v ρ y hy',
     '  exact ⟨b, hb, fun s => topRight_cell_not_connected_lower_support u v hu hv huv h c hc y hrow b hb s⟩', '',
     'end LrsContract', '',
     'namespace ' + NS, OPEN, '']
for P, N in ((P1, N1), (P2, N2)):
    o += ['-- Part 3: target, then theorem, proof terms printed (%s)' % N,
          'set_option pp.proofs true in', '#check (%s : Prop)' % P,
          'set_option pp.proofs true in', '#check @%s' % N,
          '-- Part 3: target, then theorem, plain (%s)' % N,
          '#check (%s : Prop)' % P, '#check @%s' % N, '#print axioms %s' % N, '']
o += ['end ' + NS]
open(out, 'w', encoding='utf-8').write('\n'.join(o) + '\n')
print('written %s: %d lines; 2 + 6 examples; theorem names %s, %s' % (out, '\n'.join(o).count('\n') + 1, N1, N2))
