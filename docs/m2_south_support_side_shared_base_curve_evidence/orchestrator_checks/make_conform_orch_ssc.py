#!/usr/bin/env python3
"""Orchestrator (the south support side of c* and a shared base curve at v = u + rho + 2): generate my own contract
check from my fixed-statement file. Text processing only; runs nothing.
usage: python3 -I make_conform_orch_ssc.py <targets_fixed.lean> <out.lean> real|precheck      (out must not exist)
The two `#check (PROP : Prop)` commands of the targets file (names in the comment lines above them) become
  Part 1: `example : PROP := @name`, PROP copied verbatim;
then, written here from the COMMISSION'S notation (TopRight, t, F, T, delta as local abbreviations of this file):
  Part 2: C1 contract A for a prescribed cell; C2 contract B for the same prescribed cell; C3 the commission's
  binding example (the EXISTING cell of topRight_cell_ne_first_contact, both results applied to that very witness,
  with c != y for the sharing contact); C4 A at that witness without the gap equality; C5 and C6 A and B with a
  SUCCESSFUL +2 slide among the hypotheses (unused: no failed slide is needed); C7 B at rho = 4 (v = u + 6);
  C8 the gap equality forces even rho (existing gap_bound_parity); C9 at rho = 4 the immediate slide fails
  (existing slide_requires_five);
  Part 3: `#check (PROP : Prop)` and `#check @name`, with proof terms printed and plainly, and `#print axioms`.
Mode `real` imports the two new modules. Mode `precheck` imports only existing modules and states the Part 2
examples in a section whose two hypotheses, named as the two theorems, are the fixed propositions: it shows that
my examples elaborate, before the modules exist; it has no Part 1 and no Part 3 and proves nothing about the
theorems. The output proves nothing new. No stage is constructed or evaluated."""
import os, re, sys
src, out, mode = sys.argv[1:4]
assert mode in ('real', 'precheck')
assert not os.path.exists(out)
text = open(src, encoding='utf-8').read()
NS = 'TurmiteLean.Highways.PlateauSouthSupportSide'
OPEN = 'open TurmiteLean.Parity PlateauSeparation PlateauFirstContact'
NA, NB = 'topRight_cell_south_support_side', 'topRight_cell_shared_base_curve'
assert text.count(OPEN + '\n') == 1
body = text[text.index('namespace ' + NS):text.index('end ' + NS)]
assert body.count('#check (') == 2
def prop(tag, name):
    head = '-- %s %s\n#check (' % (tag, name)
    assert body.count(head) == 1
    rest = body[body.index(head) + len(head):]
    m = re.search(r' : Prop\)\n', rest)
    return rest[:m.start()].rstrip()
PA, PB = prop('TA', NA), prop('TB', NB)
assert PA.startswith('∀ (u v : Nat),') and PA.endswith('labelDifference u v ⟨c, Side.south⟩ = 1')
assert PB.startswith('∀ (u v ρ : Nat),') and PB.endswith('⟨c, Side.south⟩ ⟨y, b⟩')
HYP = '(u v %s: Nat) (hu : u %% 2 = 1) (hv : v %% 2 = 1) (huv : u < v)\n    (h : BlankReturnDataEq u v)'
SHARE = '''∃ y : Cell, ∃ b : Side, SinglePass u v %(r)s y ∧ 0 ≤ y.2 ∧ δ u v ⟨y, b⟩ = 1 ∧
      (T u).CurveConnected ⟨c, Side.south⟩ ⟨y, b⟩'''
part2 = [
     '/-- The commission: "TopRight F c = c ∈ F ∧ (∀ d ∈ F, d.2 ≤ c.2) ∧ (∀ d ∈ F, d.2 = c.2 → d.1 ≤ c.1)". -/',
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
     '-- C1: contract A for a PRESCRIBED cell (the commission\'s c★ is written c): only the common return hypotheses',
     '-- and TopRight',
     'example ' + HYP % '' + ' (c : Cell) (hc : TopRight (F u v) c) :',
     '    δ u v ⟨c, Side.south⟩ = 1 :=',
     '  %s u v hu hv huv h c hc' % NA, '',
     '-- C2: contract B for the same prescribed cell',
     'example ' + HYP % 'ρ ' + ' (hρ : FirstSinglePass u v ρ) (hgap : v = u + ρ + 2)',
     '    (c : Cell) (hc : TopRight (F u v) c) :',
     '    ' + SHARE % {'r': 'ρ'} + ' :=',
     '  %s u v ρ hu hv huv h hρ hgap c hc' % NB, '',
     '-- C3: the commission\'s binding example. The EXISTING cell of topRight_cell_ne_first_contact is obtained once;',
     '-- both results are applied to that very witness; the sharing contact y differs from it.',
     'example ' + HYP % 'ρ ' + ' (hρ : FirstSinglePass u v ρ) (hgap : v = u + ρ + 2) :',
     '    ∃ c : Cell, TopRight (F u v) c ∧',
     '      departureCount Parity.blank (t u) (t v - t u) c = 1 ∧',
     '      (∀ y : Cell, SinglePass u v ρ y → c ≠ y) ∧',
     '      δ u v ⟨c, Side.south⟩ = 1 ∧',
     '      ∃ y : Cell, ∃ b : Side, SinglePass u v ρ y ∧ 0 ≤ y.2 ∧ δ u v ⟨y, b⟩ = 1 ∧',
     '        (T u).CurveConnected ⟨c, Side.south⟩ ⟨y, b⟩ ∧ c ≠ y := by',
     '  obtain ⟨c, hc, hd, hne⟩ := topRight_cell_ne_first_contact u v ρ hu hv huv h hρ',
     '  obtain ⟨y, b, hy, hrow, hb, hconn⟩ := %s u v ρ hu hv huv h hρ hgap c hc' % NB,
     '  exact ⟨c, hc, hd, hne, %s u v hu hv huv h c hc, y, b, hy, hrow, hb, hconn, hne y hy⟩' % NA, '',
     '-- C4: A at that existing witness WITHOUT the gap equality',
     'example ' + HYP % 'ρ ' + ' (hρ : FirstSinglePass u v ρ) :',
     '    ∃ c : Cell, TopRight (F u v) c ∧',
     '      departureCount Parity.blank (t u) (t v - t u) c = 1 ∧',
     '      (∀ y : Cell, SinglePass u v ρ y → c ≠ y) ∧',
     '      δ u v ⟨c, Side.south⟩ = 1 := by',
     '  obtain ⟨c, hc, hd, hne⟩ := topRight_cell_ne_first_contact u v ρ hu hv huv h hρ',
     '  exact ⟨c, hc, hd, hne, %s u v hu hv huv h c hc⟩' % NA, '',
     '-- C5: A with a SUCCESSFUL +2 slide among the hypotheses (it is not used: no failed slide is needed)',
     'example ' + HYP % '' + ' (_hslide : BlankReturnDataEq (u + 2) (v + 2))',
     '    (c : Cell) (hc : TopRight (F u v) c) :',
     '    δ u v ⟨c, Side.south⟩ = 1 :=',
     '  %s u v hu hv huv h c hc' % NA, '',
     '-- C6: B with a successful +2 slide among the hypotheses (it is not used)',
     'example ' + HYP % 'ρ ' + ' (hρ : FirstSinglePass u v ρ) (hgap : v = u + ρ + 2)',
     '    (_hslide : BlankReturnDataEq (u + 2) (v + 2)) (c : Cell) (hc : TopRight (F u v) c) :',
     '    ' + SHARE % {'r': 'ρ'} + ' :=',
     '  %s u v ρ hu hv huv h hρ hgap c hc' % NB, '',
     '-- C7: B at ρ = 4, where the gap equality reads v = u + 6 (no lower bound on ρ is a hypothesis of B)',
     'example ' + HYP % '' + ' (hρ : FirstSinglePass u v 4) (hgap : v = u + 6)',
     '    (c : Cell) (hc : TopRight (F u v) c) :',
     '    ' + SHARE % {'r': '4'} + ' :=',
     '  %s u v 4 hu hv huv h hρ (by omega) c hc' % NB, '',
     '-- C8 (scope, existing theorem only): the gap equality forces an even ρ',
     'example ' + HYP % 'ρ ' + ' (hρ : FirstSinglePass u v ρ) (hgap : v = u + ρ + 2) :',
     '    ρ % 2 = 0 := by',
     '  have hb := gap_bound_parity u v ρ hu hv huv h hρ',
     '  omega', '',
     '-- C9 (scope, existing theorem only): at ρ = 4 the immediate +2 slide fails',
     'example (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1) (h : BlankReturnDataEq u v)',
     '    (hρ : FirstSinglePass u v 4) : ¬ BlankReturnDataEq (u + 2) (v + 2) := by',
     '  intro hs',
     '  have h5 := slide_requires_five u v 4 hu hv h hρ hs',
     '  omega', '']
OPENS = ['open TurmiteLean TurmiteLean.Parity TurmiteLean.Highways.PlateauSeparation',
         '  TurmiteLean.Highways.PlateauFirstContact TurmiteLean.Highways.PlateauTopRightCell',
         '  TurmiteLean.Highways.PlateauTerminalSliding']
if mode == 'real':
    o = ['import ' + NS + '.SouthSide', 'import ' + NS + '.SharedBaseCurve',
         'import TurmiteLean.Highways.PlateauTopRightCell.FirstContact',
         'import TurmiteLean.Highways.PlateauTerminalSliding.Slide', '',
         '/-! Orchestrator contract check (the south support side of c★ and a shared base curve at v = u + ρ + 2).',
         'Part 1: the two fixed propositions of `targets_fixed.lean`, verbatim, are closed by the theorems of the agreed',
         'names. Part 2: the commission\'s two contracts, written in the commission\'s notation with five local',
         'abbreviations, are closed by the two new theorems; the binding example obtains the existing cell of',
         '`topRight_cell_ne_first_contact` and applies both to that very witness. Part 3 prints the targets and the',
         'theorems. Nothing here is evaluated; no stage, return time, walk, footprint, tiling or curve is computed. -/', '',
         'namespace ' + NS, OPEN, '',
         '-- Part 1',
         'example : %s := @%s' % (PA, NA), '',
         'example : %s := @%s' % (PB, NB), '',
         'end ' + NS, '',
         'namespace SscContract'] + OPENS + ['  ' + NS, ''] + part2 + ['end SscContract', '',
         'namespace ' + NS, OPEN, '']
    for P, N in ((PA, NA), (PB, NB)):
        o += ['-- Part 3: target, then theorem, proof terms printed (%s)' % N,
              'set_option pp.proofs true in', '#check (%s : Prop)' % P,
              'set_option pp.proofs true in', '#check @%s' % N,
              '-- Part 3: target, then theorem, plain (%s)' % N,
              '#check (%s : Prop)' % P, '#check @%s' % N, '#print axioms %s' % N, '']
    o += ['end ' + NS]
else:
    o = ['import TurmiteLean.Highways.PlateauLowerRowSeparation.TopRightCell',
         'import TurmiteLean.Highways.PlateauTopRightCell.FirstContact',
         'import TurmiteLean.Highways.PlateauTerminalSliding.Slide', '',
         '/-! Orchestrator PRE-CHECK of the contract examples, made before the new modules exist. The two fixed',
         'propositions are HYPOTHESES of the section (named as the two theorems will be); nothing is proved about them.',
         'It only shows that the Part 2 examples elaborate against the existing modules. Nothing is evaluated. -/', '',
         'namespace SscContractPrecheck'] + OPENS + ['open ' + NS.replace('PlateauSouthSupportSide', 'PlateauSeparation'), '',
         'section',
         'variable (%s : %s)' % (NA, PA),
         'variable (%s : %s)' % (NB, PB),
         'include %s %s' % (NA, NB), ''] + part2 + ['end', '', 'end SscContractPrecheck']
open(out, 'w', encoding='utf-8').write('\n'.join(o) + '\n')
print('written %s (%s): %d lines; Part 2 has 9 examples; theorem names %s, %s' % (out, mode, '\n'.join(o).count('\n') + 1, NA, NB))
