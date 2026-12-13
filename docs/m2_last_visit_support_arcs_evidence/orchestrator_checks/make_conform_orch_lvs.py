#!/usr/bin/env python3
"""Orchestrator (lvs, last visit and two support arcs): generate MY OWN conformance file from the fixed targets.
The six propositions are cut out of targets_fixed.lean by script (the text between `#check (` and ` : Prop)`), never
retyped. Writes one file (must not exist). Nothing is evaluated; every example is closed by the public theorems.
usage: python3 -I make_conform_orch_lvs.py <out .lean>"""
import os, pathlib, re, sys
out = sys.argv[1]; assert not os.path.exists(out)
SP = pathlib.Path('/private/tmp/claude-501/s/287161708042/scratchpad')
src = (SP / 'lvs_inputs_open/targets_fixed.lean').read_text(encoding='utf-8')
props = re.findall(r'^#check \((.*?) : Prop\)$', src, re.S | re.M)
assert len(props) == 6, len(props)
A, B, C, D, E1, E2 = props
NAMES = ['topRight_cell_north_history_eq_natParity_last_pass', 'topRight_cell_last_pass_exchanged',
         'topRight_cell_side_history_eq_natParity_last_pass', 'not_both_entry_sides_support_of_gap_three']
T = 'returnTime Parity.blank blank_blockAligned.finiteRotorSupport'
HC = f'''(hc : c ∈ walkFootprint Parity.blank ({T} u) ({T} v) ∧
        (∀ d ∈ walkFootprint Parity.blank ({T} u) ({T} v), d.2 ≤ c.2) ∧
        (∀ d ∈ walkFootprint Parity.blank ({T} u) ({T} v), d.2 = c.2 → d.1 ≤ c.1))'''
F1H = '(u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1) (huv : u < v) (h : BlankReturnDataEq u v) (c : Cell)\n    ' + HC
GAPH = ('(u v ρ : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1) (huv : u < v) (h : BlankReturnDataEq u v)\n'
        '    (hρ : FirstSinglePass u v ρ) (hgap : v = u + ρ + 3)')
VISIT = ('(∃ z : Cell, ∃ s : Side, (tiling (lapIter u Parity.blank)).CurveConnected ⟨c, Side.south⟩ ⟨z, s⟩ ∧\n'
         '        0 < visitCount (lapIter (u + ρ) Parity.blank) z)')
L = []
L.append('''import TurmiteLean.Highways.PlateauLastVisitSupportArcs.LastVisit
import TurmiteLean.Highways.PlateauLastVisitSupportArcs.SupportArcs
import TurmiteLean.Highways.PlateauNorthEdgeHistory.GapThreeCriterion

/-!
Orchestrator's own conformance examples (commission "Last visit to the top-right cell and exclusion of two support
arcs"), written independently of the subagent's. EXAMPLES ONLY: nothing here is a public declaration of the library,
nothing is defined and nothing is evaluated. Each example is closed by the four public theorems of the two new
modules, the accepted F1 and F2, `labelDifference_admissible`, finite tables over parities and sides, and index
arithmetic at the variable indices.
-/

namespace OrchestratorConformLvs
open TurmiteLean TurmiteLean.Parity TurmiteLean.Highways TurmiteLean.Highways.PlateauSeparation
  TurmiteLean.Highways.PlateauFirstContact TurmiteLean.Highways.PlateauNorthEdgeHistory
  TurmiteLean.Highways.PlateauLastVisitSupportArcs
''')
L.append('-- ===== 1. The four exact types: each fixed proposition, cut from the targets file by script =====')
for nm, p in zip(NAMES, (A, B, C, D)):
    L.append(f'example : {p} := @{nm}\n')
L.append('-- ===== 2. B and C with the three clauses of the last-visit condition as separate hypotheses =====')
L.append(f'''example {F1H}
    (k : Nat) (h1 : k < u) (h2 : 0 < visitCount (lapIter k Parity.blank) c)
    (h3 : ∀ m, k < m → m < u → visitCount (lapIter m Parity.blank) c = 0) :
    Exchanged (lapIter k Parity.blank) c ∧
      (∀ s : Side, historyParity Parity.blank blank_blockAligned u ⟨c, s⟩ = natParity (k + 1)) :=
  ⟨topRight_cell_last_pass_exchanged u v hu hv huv h c hc k ⟨h1, h2, h3⟩,
   topRight_cell_side_history_eq_natParity_last_pass u v hu hv huv h c hc k ⟨h1, h2, h3⟩⟩
''')
L.append('-- ===== 3. The four sides of c agree with one another at the return u (from C twice; k arbitrary) =====')
L.append(f'''example {F1H}
    (k : Nat) (hk : k < u ∧ 0 < visitCount (lapIter k Parity.blank) c ∧
      (∀ m, k < m → m < u → visitCount (lapIter m Parity.blank) c = 0)) (s s' : Side) :
    historyParity Parity.blank blank_blockAligned u ⟨c, s⟩ = historyParity Parity.blank blank_blockAligned u ⟨c, s'⟩ :=
  (topRight_cell_side_history_eq_natParity_last_pass u v hu hv huv h c hc k hk s).trans
    (topRight_cell_side_history_eq_natParity_last_pass u v hu hv huv h c hc k hk s').symm
''')
L.append('-- ===== 4. Two last-visit indices carry the same parity (from C at one side; no uniqueness lemma used) =====')
L.append(f'''example {F1H}
    (k k' : Nat) (hk : k < u ∧ 0 < visitCount (lapIter k Parity.blank) c ∧
      (∀ m, k < m → m < u → visitCount (lapIter m Parity.blank) c = 0))
    (hk' : k' < u ∧ 0 < visitCount (lapIter k' Parity.blank) c ∧
      (∀ m, k' < m → m < u → visitCount (lapIter m Parity.blank) c = 0)) :
    natParity (k + 1) = natParity (k' + 1) :=
  (topRight_cell_side_history_eq_natParity_last_pass u v hu hv huv h c hc k hk Side.south).symm.trans
    (topRight_cell_side_history_eq_natParity_last_pass u v hu hv huv h c hc k' hk' Side.south)
''')
L.append('-- ===== 5. E1 of the targets file: one witness k from A, then B, C, A\'s value and the visit criterion =====')
L.append(f'''example : {E1} := by
  intro u v ρ hu hv huv h hρ hgap c hc
  obtain ⟨k, hk1, hk2, hk3, hk4⟩ := topRight_cell_north_history_eq_natParity_last_pass u v hu hv huv h c hc
  have hL : k < u ∧ 0 < visitCount (lapIter k Parity.blank) c ∧
      (∀ m, k < m → m < u → visitCount (lapIter m Parity.blank) c = 0) := ⟨hk1, hk2, hk3⟩
  refine ⟨k, hL, topRight_cell_last_pass_exchanged u v hu hv huv h c hc k hL,
    topRight_cell_side_history_eq_natParity_last_pass u v hu hv huv h c hc k hL, hk4, ?_⟩
  rw [topRight_cell_visit_iff_north_history_odd_of_gap_three u v ρ hu hv huv h hρ hgap c hc, hk4]
  constructor
  · intro e
    have e' : (natParity (k + 1)).val = (1 : Parity).val := congrArg Fin.val e
    have e'' : (k + 1) % 2 = 1 := e'
    omega
  · intro e
    apply Fin.ext
    show (k + 1) % 2 = 1
    omega
''')
L.append('-- ===== 6. The same criterion for EVERY last-visit index k (C at the south side, F1, F2) =====')
L.append(f'''example {GAPH} (c : Cell)
    {HC}
    (k : Nat) (hk : k < u ∧ 0 < visitCount (lapIter k Parity.blank) c ∧
      (∀ m, k < m → m < u → visitCount (lapIter m Parity.blank) c = 0)) :
    {VISIT} ↔ k % 2 = 0 := by
  have hS := topRight_cell_side_history_eq_natParity_last_pass u v hu hv huv h c hc k hk Side.south
  have hF1 := (topRight_cell_even_and_south_history_eq_north_history u v hu hv huv h c hc).2
  rw [topRight_cell_visit_iff_north_history_odd_of_gap_three u v ρ hu hv huv h hρ hgap c hc, ← hF1, hS]
  constructor
  · intro e
    have e' : (natParity (k + 1)).val = (1 : Parity).val := congrArg Fin.val e
    have e'' : (k + 1) % 2 = 1 := e'
    omega
  · intro e
    apply Fin.ext
    show (k + 1) % 2 = 1
    omega
''')
L.append('-- ===== 7. E2 of the targets file: the mask is exactly "some side has label difference 1" =====')
L.append(f'''example : {E2} := by
  intro u v ρ hu hv huv h hρ hgap x
  have hD := not_both_entry_sides_support_of_gap_three u v ρ hu hv huv h hρ hgap x
  have hadm := labelDifference_admissible u v hu hv h
  constructor
  · intro hm
    have hm' : labelDifference u v ⟨x, (entryPair (oddColour x)).1⟩ ≠
        labelDifference u v ⟨x, (entryPair (oddColour x)).2⟩ := hm
    by_cases h1 : labelDifference u v ⟨x, (entryPair (oddColour x)).1⟩ = 1
    · exact ⟨_, h1⟩
    · refine ⟨(entryPair (oddColour x)).2, ?_⟩
      revert hm' h1
      generalize labelDifference u v ⟨x, (entryPair (oddColour x)).1⟩ = a
      generalize labelDifference u v ⟨x, (entryPair (oddColour x)).2⟩ = b
      revert a b
      decide
  · rintro ⟨s, hs⟩
    have he : labelDifference u v ⟨x, arcEntry (oddColour x) (tiling (lapIter u Parity.blank) x) s⟩ = 1 := by
      rcases arcEntry_mem (oddColour x) (tiling (lapIter u Parity.blank) x) s with e | e
      · rw [e]; exact hs
      · rw [e]
        exact (hadm.arc_constant ⟨x, s⟩).trans hs
    intro heq
    rcases (entry_iff_pair (oddColour x) _).mp
        (arcEntry_entry (oddColour x) (tiling (lapIter u Parity.blank) x) s) with e | e
    · rw [e] at he
      exact hD ⟨he, heq.symm.trans he⟩
    · rw [e] at he
      exact hD ⟨heq.trans he, he⟩
''')
L.append('-- ===== 8. D read as an implication between the two entry sides (a parity table; x arbitrary, no mask) =====')
L.append(f'''example {GAPH} (x : Cell)
    (h1 : labelDifference u v ⟨x, (entryPair (oddColour x)).1⟩ = 1) :
    labelDifference u v ⟨x, (entryPair (oddColour x)).2⟩ = 0 := by
  have hD := not_both_entry_sides_support_of_gap_three u v ρ hu hv huv h hρ hgap x
  have h2 : labelDifference u v ⟨x, (entryPair (oddColour x)).2⟩ ≠ 1 := fun e => hD ⟨h1, e⟩
  revert h2
  generalize labelDifference u v ⟨x, (entryPair (oddColour x)).2⟩ = b
  revert b
  decide
''')
L.append('-- ===== 9. Scope: D at ρ = 0, and D with a slide hypothesis or its negation present and unused =====')
L.append('''example (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1) (huv : u < v) (h : BlankReturnDataEq u v)
    (hρ : FirstSinglePass u v 0) (hgap : v = u + 0 + 3) (x : Cell) :
    ¬ (labelDifference u v ⟨x, (entryPair (oddColour x)).1⟩ = 1 ∧
       labelDifference u v ⟨x, (entryPair (oddColour x)).2⟩ = 1) :=
  not_both_entry_sides_support_of_gap_three u v 0 hu hv huv h hρ hgap x
''')
L.append(f'''example {GAPH} (x : Cell)
    (_slide : BlankReturnDataEq (u + 2) (v + 2) ∨ ¬ BlankReturnDataEq (u + 2) (v + 2)) :
    ¬ (labelDifference u v ⟨x, (entryPair (oddColour x)).1⟩ = 1 ∧
       labelDifference u v ⟨x, (entryPair (oddColour x)).2⟩ = 1) :=
  not_both_entry_sides_support_of_gap_three u v ρ hu hv huv h hρ hgap x
''')
L.append('-- ===== 10. Signatures and dependencies =====')
for nm in NAMES:
    L.append(f'#check @{nm}')
for nm in NAMES:
    L.append(f'#print axioms {nm}')
L.append('\nend OrchestratorConformLvs')
t = '\n'.join(L) + '\n'
open(out, 'w', encoding='utf-8').write(t)
print('written %s: %d lines, %d examples' % (os.path.basename(out), t.count('\n'), len(re.findall(r'^example', t, re.M))))
