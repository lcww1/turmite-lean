import TurmiteLean.Highways.PlateauTerminalSliding.ShiftedData

/-!
# The four guaranteed differences of the shifted data at the break (new module)

New in the M2 plateau terminal-sliding milestone of 2026-11-27; it changes no existing module, definition or theorem
statement. It imports `ShiftedData` (and through it the stopped shadow of the first-single-pass milestone); no plateau
geometry and no contact bound.

**Setting.** As in `ShiftedData`: σ_r = `lapIter r Parity.blank`, V_r = `visitedIter r Parity.blank emptyVisited`,
R_r = `stageRecord σ_r V_r`, M = `returnMask i j`, τ the least single-pass offset (`FirstSinglePass i j τ`, so
3 ≤ τ by `firstSinglePass_three_le`, which is used for every natural subtraction below), and x a contact cell,
`SinglePass i j τ x`: a mask cell passed exactly once by the lap at i + τ. Such a cell exists (the first clause of
`FirstSinglePass`).

**What is proved: a witness at each of the four offsets, each at its own timestamp.**
* Offset τ − 2, the stored π field. `contact_cell_on_companion`: x lies on a companion attached by the lap at
  i + (τ − 1), and off the origin curves of the laps at i + (τ − 2) and i + (τ − 1) — the one-lap confinement
  `gammaCell_lap_confined` applied to the lap at offset τ − 1, with the zero counts of the mask below τ
  (`zero_below`). `pi_witness`: x lies in the stored π domain of each of R_{i+(τ−2)} and R_{j+(τ−2)} (each
  membership taken in its own record), and the two stored parities at x differ. `avoidance_fails_at_tau_minus_two`:
  at k = τ − 2 the avoidance condition of the criterion of `ShiftedData` fails (earlier offsets can also fail it).
* Offset τ − 1, the stored F1 field. `exchange_decisions_opposite`: the laps at i + τ and j + τ take opposite exchange
  decisions at x (both pass x once, `exchanged_single_iff`, and the two symbols at x have opposite parities).
  `F1_witness`: the F1 decisions of R_{i+(τ−1)} and R_{j+(τ−1)} at x differ — they are the exchange decisions of
  those two laps.
* Offset τ, the stored F0 field. `F0_witness`: the F0 decisions of R_{i+τ} and R_{j+τ} at x differ — the same laps,
  now the current ones.
* Offset τ + 1, the rotor fields: they differ at x (`rotor_break`).

From the witnesses: `shifted_data_ne_at_tau_minus_two`, `shifted_data_ne_at_tau_minus_one`, `shifted_data_ne_at_tau`
and `shifted_data_ne_at_tau_plus_one` (the complete data differ at each offset), `four_differences` (for every k with
τ − 2 ≤ k ≤ τ + 1) and `three_record_differences` (the stored records differ for every k with τ − 2 ≤ k ≤ τ).

Helpers: `parity_eq_one_iff_add_one_ne_one` (a parity table), `exchanged_toggleOn_single_iff` (generic) and
`not_iff_of_iff_not_left` (propositional).

**Every theorem here is CONDITIONAL on a collision**: each one assumes `i % 2 = 1`, `j % 2 = 1`,
`BlankReturnDataEq i j` and `FirstSinglePass i j τ`. The three helpers assume no collision: the parity table and the
propositional helper concern no field, and `exchanged_toggleOn_single_iff` concerns an arbitrary symbol field and
cell predicate. No statement here uses an order between `i` and `j`. The differences concern the SHIFTED pairs; they
contradict nothing about the original pair, whose data are equal by hypothesis.

**Inherited, not reproved.** `firstSinglePass_three_le`, `zero_below`, `field_shadow_upto` and `rotor_break` (the
first-single-pass milestone); `gammaCell_lap_confined`, `gammaCell_iff`, `not_gammaCell_iff`, `exchanged_single_iff`,
`visitCount_toggleOn`, `parity_toggleOn`, `StoredArcState.π_congr`, `blankReturnDataEq_iff` and `lapIter_succ'`
(Parity modules); from `ShiftedData`, `shifted_pi_ne`.

**Still open, and outside this milestone.** Whether any collision exists, and determination on R, stay open;
nothing here says that a collision exists or that none exists. Not stated, not used and not claimed: persistence of
components at τ + 1, persistence of unrelated components, admissibility of the label difference at a shifted stage
from mask equality alone, reflection, a general component classification and a reachability proof. No proof here
uses component persistence (a comparison of the curve connectivity of the tilings at two different offsets); the
only inherited fact relating two consecutive offsets of one segment is the one-lap confinement
`gammaCell_lap_confined`, an inclusion of the cells of the next origin curve in the cells of the current origin curve
and of the attached companions. Offsets are added to the variable indices `i` and `j` only; no stage is evaluated at
a concrete index.
-/

namespace TurmiteLean.Highways.PlateauTerminalSliding
open TurmiteLean.Parity PlateauSeparation PlateauFirstContact

/-- Helper (a parity table): a parity is `1` exactly when one more than it is not `1`. -/
theorem parity_eq_one_iff_add_one_ne_one (a : Parity) : a = 1 ↔ ¬ a + 1 = 1 := by
  revert a; decide

/-- Helper (generic, no collision hypothesis): at a cell of T passed exactly once by the lap of σ, the lap of σ and
the lap of `toggleOn σ T` take opposite exchange decisions. Both fields pass the cell once (a toggle keeps every visit
count), a singly passed cell is exchanged exactly when its symbol is odd (`exchanged_single_iff`), and the toggle
reverses the parity of the symbol there (`parity_toggleOn`). -/
theorem exchanged_toggleOn_single_iff (σ : SymbolField) (T : Cell → Prop) (x : Cell) (hx : T x)
    (c : visitCount σ x = 1) : Exchanged σ x ↔ ¬ Exchanged (toggleOn σ T) x := by
  have c' : visitCount (toggleOn σ T) x = 1 := (congrFun (visitCount_toggleOn σ T) x).trans c
  rw [exchanged_single_iff σ x c, exchanged_single_iff (toggleOn σ T) x c', parity_toggleOn, ite_eq_left hx]
  exact parity_eq_one_iff_add_one_ne_one (parity (σ x))

/-- Helper (propositional): two decisions of which one holds exactly when the other fails are not equivalent. -/
theorem not_iff_of_iff_not_left {A B : Prop} (h : A ↔ ¬ B) : ¬ (A ↔ B) := by
  intro hab
  have nb : ¬ B := fun hb => h.mp (hab.mpr hb) hb
  exact nb (hab.mp (h.mpr nb))

/-- **The contact cell lies on a companion one lap earlier** (offset τ − 1), off both origin curves of the record at
offset τ − 2. For odd returns with equal data, the least single-pass offset τ and a contact cell x: x lies on a
companion attached by the lap at `i + (τ - 1)`, and on neither origin curve of the laps at `i + (τ - 2)` and
`i + (τ - 1)`. The lap at `i + τ` passes x, so the one-lap confinement puts x on the origin curve or on a companion of
the lap at `i + (τ - 1)`, and the mask has visit count zero below τ. -/
theorem contact_cell_on_companion (i j τ : Nat) (hi : i % 2 = 1) (hj : j % 2 = 1) (h : BlankReturnDataEq i j)
    (hτ : FirstSinglePass i j τ) :
    ∀ x, SinglePass i j τ x →
      CompanionCell (lapIter (i + (τ - 1)) Parity.blank) x ∧
      ¬ GammaCell (lapIter (i + (τ - 2)) Parity.blank) x ∧
      ¬ GammaCell (lapIter (i + (τ - 1)) Parity.blank) x := by
  intro x hs
  have t3 := firstSinglePass_three_le i j τ hi hj h hτ
  obtain ⟨hx, c⟩ := hs
  have ng1 : ¬ GammaCell (lapIter (i + (τ - 1)) Parity.blank) x :=
    (not_gammaCell_iff (lapIter (i + (τ - 1)) Parity.blank) x).mpr
      (zero_below i j τ hi hj h hτ (τ - 1) (by omega) x hx)
  have ng2 : ¬ GammaCell (lapIter (i + (τ - 2)) Parity.blank) x :=
    (not_gammaCell_iff (lapIter (i + (τ - 2)) Parity.blank) x).mpr
      (zero_below i j τ hi hj h hτ (τ - 2) (by omega) x hx)
  have g : GammaCell (lapIter (i + τ) Parity.blank) x :=
    (gammaCell_iff (lapIter (i + τ) Parity.blank) x).mpr (Nat.lt_of_lt_of_eq Nat.zero_lt_one c.symm)
  rw [show i + τ = i + (τ - 1) + 1 by omega, lapIter_succ'] at g
  rcases gammaCell_lap_confined (lapIter (i + (τ - 1)) Parity.blank) x g with hg | hcomp
  · exact absurd hg ng1
  · exact ⟨hcomp, ng2, ng1⟩

/-- **The π witness at offset τ − 2.** For odd returns with equal data, the least single-pass offset τ and a contact
cell x: x lies in the stored π domain of the record at `i + (τ - 2)` and in that of the record at `j + (τ - 2)`
(each membership taken in its own record), and the two stored parities at x differ. -/
theorem pi_witness (i j τ : Nat) (hi : i % 2 = 1) (hj : j % 2 = 1) (h : BlankReturnDataEq i j)
    (hτ : FirstSinglePass i j τ) :
    ∀ x, SinglePass i j τ x →
      ∃ (h₁ : (stageRecord (lapIter (i + (τ - 2)) Parity.blank)
            (visitedIter (i + (τ - 2)) Parity.blank emptyVisited)).erase.PiDom x)
        (h₂ : (stageRecord (lapIter (j + (τ - 2)) Parity.blank)
            (visitedIter (j + (τ - 2)) Parity.blank emptyVisited)).erase.PiDom x),
        (stageRecord (lapIter (i + (τ - 2)) Parity.blank)
            (visitedIter (i + (τ - 2)) Parity.blank emptyVisited)).π ⟨x, h₁⟩ ≠
          (stageRecord (lapIter (j + (τ - 2)) Parity.blank)
            (visitedIter (j + (τ - 2)) Parity.blank emptyVisited)).π ⟨x, h₂⟩ := by
  intro x hs
  have t3 := firstSinglePass_three_le i j τ hi hj h hτ
  have hc : CompanionCell (lapIter (i + (τ - 2) + 1) Parity.blank) x := by
    rw [show i + (τ - 2) + 1 = i + (τ - 1) by omega]
    exact (contact_cell_on_companion i j τ hi hj h hτ x hs).1
  exact shifted_pi_ne i j τ hi hj h hτ (τ - 2) (by omega) x hs.1 hc

/-- **At τ − 2 the avoidance condition fails.** For odd returns with equal data and the least single-pass offset τ,
some cell of the mask lies on a companion attached by the lap at `i + (τ - 2) + 1`: a contact cell does. -/
theorem avoidance_fails_at_tau_minus_two (i j τ : Nat) (hi : i % 2 = 1) (hj : j % 2 = 1) (h : BlankReturnDataEq i j)
    (hτ : FirstSinglePass i j τ) :
    ¬ ∀ x, returnMask i j x → ¬ CompanionCell (lapIter (i + (τ - 2) + 1) Parity.blank) x := by
  intro hav
  have t3 := firstSinglePass_three_le i j τ hi hj h hτ
  obtain ⟨x, hs⟩ := hτ.1
  apply hav x hs.1
  rw [show i + (τ - 2) + 1 = i + (τ - 1) by omega]
  exact (contact_cell_on_companion i j τ hi hj h hτ x hs).1

/-- **Opposite exchange decisions at τ.** For odd returns with equal data, the least single-pass offset τ and a contact
cell x, the lap at `i + τ` exchanges x exactly when the lap at `j + τ` does not: both pass x once, and the field at
`j + τ` is the field at `i + τ` toggled on the mask, with the opposite symbol parity at x. -/
theorem exchange_decisions_opposite (i j τ : Nat) (hi : i % 2 = 1) (hj : j % 2 = 1) (h : BlankReturnDataEq i j)
    (hτ : FirstSinglePass i j τ) :
    ∀ x, SinglePass i j τ x →
      (Exchanged (lapIter (i + τ) Parity.blank) x ↔ ¬ Exchanged (lapIter (j + τ) Parity.blank) x) := by
  intro x hs
  rw [field_shadow_upto i j τ hi hj h hτ τ (Nat.le_refl τ)]
  exact exchanged_toggleOn_single_iff (lapIter (i + τ) Parity.blank) (returnMask i j) x hs.1 hs.2

/-- **The F1 witness at offset τ − 1.** For odd returns with equal data, the least single-pass offset τ and a contact
cell x, the stored F1 decisions of the records at `i + (τ - 1)` and `j + (τ - 1)` at x differ: they are the exchange
decisions of the laps at `i + τ` and `j + τ`. -/
theorem F1_witness (i j τ : Nat) (hi : i % 2 = 1) (hj : j % 2 = 1) (h : BlankReturnDataEq i j)
    (hτ : FirstSinglePass i j τ) :
    ∀ x, SinglePass i j τ x →
      ¬ ((stageRecord (lapIter (i + (τ - 1)) Parity.blank)
            (visitedIter (i + (τ - 1)) Parity.blank emptyVisited)).F1 x ↔
          (stageRecord (lapIter (j + (τ - 1)) Parity.blank)
            (visitedIter (j + (τ - 1)) Parity.blank emptyVisited)).F1 x) := by
  intro x hs
  have t3 := firstSinglePass_three_le i j τ hi hj h hτ
  show ¬ (Exchanged (lapSymbols (lapIter (i + (τ - 1)) Parity.blank)) x ↔
    Exchanged (lapSymbols (lapIter (j + (τ - 1)) Parity.blank)) x)
  rw [← lapIter_succ', ← lapIter_succ', show i + (τ - 1) + 1 = i + τ by omega,
    show j + (τ - 1) + 1 = j + τ by omega]
  exact not_iff_of_iff_not_left (exchange_decisions_opposite i j τ hi hj h hτ x hs)

/-- **The F0 witness at offset τ.** For odd returns with equal data, the least single-pass offset τ and a contact cell
x, the stored F0 decisions of the records at `i + τ` and `j + τ` at x differ: they are the exchange decisions of the
same two laps, now the current laps. -/
theorem F0_witness (i j τ : Nat) (hi : i % 2 = 1) (hj : j % 2 = 1) (h : BlankReturnDataEq i j)
    (hτ : FirstSinglePass i j τ) :
    ∀ x, SinglePass i j τ x →
      ¬ ((stageRecord (lapIter (i + τ) Parity.blank) (visitedIter (i + τ) Parity.blank emptyVisited)).F0 x ↔
          (stageRecord (lapIter (j + τ) Parity.blank) (visitedIter (j + τ) Parity.blank emptyVisited)).F0 x) := by
  intro x hs
  show ¬ (Exchanged (lapIter (i + τ) Parity.blank) x ↔ Exchanged (lapIter (j + τ) Parity.blank) x)
  exact not_iff_of_iff_not_left (exchange_decisions_opposite i j τ hi hj h hτ x hs)

/-- **The shifted data differ at τ − 2.** For odd returns with equal data and the least single-pass offset τ, the
complete data of the shifted pair at offset `τ - 2` are not equal: equal data would give equal records, hence equal
stored parities at a contact cell, against the π witness. -/
theorem shifted_data_ne_at_tau_minus_two (i j τ : Nat) (hi : i % 2 = 1) (hj : j % 2 = 1) (h : BlankReturnDataEq i j)
    (hτ : FirstSinglePass i j τ) :
    ¬ BlankReturnDataEq (i + (τ - 2)) (j + (τ - 2)) := by
  intro hd
  obtain ⟨x, hs⟩ := hτ.1
  obtain ⟨h₁, h₂, hne⟩ := pi_witness i j τ hi hj h hτ x hs
  exact hne (StoredArcState.π_congr ((blankReturnDataEq_iff _ _).mp hd).2.2 x h₁ h₂)

/-- **The shifted data differ at τ − 1.** For odd returns with equal data and the least single-pass offset τ, the
complete data of the shifted pair at offset `τ - 1` are not equal: equal data would give equal records, hence equal
stored F1 decisions at a contact cell, against the F1 witness. -/
theorem shifted_data_ne_at_tau_minus_one (i j τ : Nat) (hi : i % 2 = 1) (hj : j % 2 = 1) (h : BlankReturnDataEq i j)
    (hτ : FirstSinglePass i j τ) :
    ¬ BlankReturnDataEq (i + (τ - 1)) (j + (τ - 1)) := by
  intro hd
  obtain ⟨x, hs⟩ := hτ.1
  exact F1_witness i j τ hi hj h hτ x hs
    (Iff.of_eq (congrFun (congrArg StoredArcState.F1 ((blankReturnDataEq_iff _ _).mp hd).2.2) x))

/-- **The shifted data differ at τ.** For odd returns with equal data and the least single-pass offset τ, the complete
data of the shifted pair at offset τ are not equal: equal data would give equal records, hence equal stored F0
decisions at a contact cell, against the F0 witness. -/
theorem shifted_data_ne_at_tau (i j τ : Nat) (hi : i % 2 = 1) (hj : j % 2 = 1) (h : BlankReturnDataEq i j)
    (hτ : FirstSinglePass i j τ) :
    ¬ BlankReturnDataEq (i + τ) (j + τ) := by
  intro hd
  obtain ⟨x, hs⟩ := hτ.1
  exact F0_witness i j τ hi hj h hτ x hs
    (Iff.of_eq (congrFun (congrArg StoredArcState.F0 ((blankReturnDataEq_iff _ _).mp hd).2.2) x))

/-- **The shifted data differ at τ + 1.** For odd returns with equal data and the least single-pass offset τ, the
complete data of the shifted pair at offset `τ + 1` are not equal: their rotor fields differ at a contact cell
(`rotor_break`). -/
theorem shifted_data_ne_at_tau_plus_one (i j τ : Nat) (hi : i % 2 = 1) (hj : j % 2 = 1) (h : BlankReturnDataEq i j)
    (hτ : FirstSinglePass i j τ) :
    ¬ BlankReturnDataEq (i + (τ + 1)) (j + (τ + 1)) := by
  intro hd
  obtain ⟨x, hs⟩ := hτ.1
  exact (rotor_break i j τ hi hj h hτ x).mpr hs (((blankReturnDataEq_iff _ _).mp hd).2.1 x)

/-- **The four guaranteed differences.** For odd returns with equal data and the least single-pass offset τ, the
complete data of the shifted pair (i + k, j + k) are not equal for every offset `k` with `τ - 2 ≤ k ≤ τ + 1`. -/
theorem four_differences (i j τ : Nat) (hi : i % 2 = 1) (hj : j % 2 = 1) (h : BlankReturnDataEq i j)
    (hτ : FirstSinglePass i j τ) :
    ∀ k, τ - 2 ≤ k → k ≤ τ + 1 → ¬ BlankReturnDataEq (i + k) (j + k) := by
  intro k hlo hhi
  have t3 := firstSinglePass_three_le i j τ hi hj h hτ
  rcases (show k = τ - 2 ∨ k = τ - 1 ∨ k = τ ∨ k = τ + 1 by omega) with e | e | e | e
  · rw [e]
    exact shifted_data_ne_at_tau_minus_two i j τ hi hj h hτ
  · rw [e]
    exact shifted_data_ne_at_tau_minus_one i j τ hi hj h hτ
  · rw [e]
    exact shifted_data_ne_at_tau i j τ hi hj h hτ
  · rw [e]
    exact shifted_data_ne_at_tau_plus_one i j τ hi hj h hτ

/-- **The three record differences.** For odd returns with equal data and the least single-pass offset τ, the stored
records at `i + k` and `j + k` are not equal for every offset `k` with `τ - 2 ≤ k ≤ τ`: at `τ - 2` the stored π
fields differ at a contact cell, at `τ - 1` the stored F1 fields, at τ the stored F0 fields. -/
theorem three_record_differences (i j τ : Nat) (hi : i % 2 = 1) (hj : j % 2 = 1) (h : BlankReturnDataEq i j)
    (hτ : FirstSinglePass i j τ) :
    ∀ k, τ - 2 ≤ k → k ≤ τ →
      stageRecord (lapIter (i + k) Parity.blank) (visitedIter (i + k) Parity.blank emptyVisited) ≠
        stageRecord (lapIter (j + k) Parity.blank) (visitedIter (j + k) Parity.blank emptyVisited) := by
  intro k hlo hhi hrec
  have t3 := firstSinglePass_three_le i j τ hi hj h hτ
  obtain ⟨x, hs⟩ := hτ.1
  rcases (show k = τ - 2 ∨ k = τ - 1 ∨ k = τ by omega) with e | e | e
  · rw [e] at hrec
    obtain ⟨h₁, h₂, hne⟩ := pi_witness i j τ hi hj h hτ x hs
    exact hne (StoredArcState.π_congr hrec x h₁ h₂)
  · rw [e] at hrec
    exact F1_witness i j τ hi hj h hτ x hs (Iff.of_eq (congrFun (congrArg StoredArcState.F1 hrec) x))
  · rw [e] at hrec
    exact F0_witness i j τ hi hj h hτ x hs (Iff.of_eq (congrFun (congrArg StoredArcState.F0 hrec) x))

#print axioms parity_eq_one_iff_add_one_ne_one
#print axioms exchanged_toggleOn_single_iff
#print axioms not_iff_of_iff_not_left
#print axioms contact_cell_on_companion
#print axioms pi_witness
#print axioms avoidance_fails_at_tau_minus_two
#print axioms exchange_decisions_opposite
#print axioms F1_witness
#print axioms F0_witness
#print axioms shifted_data_ne_at_tau_minus_two
#print axioms shifted_data_ne_at_tau_minus_one
#print axioms shifted_data_ne_at_tau
#print axioms shifted_data_ne_at_tau_plus_one
#print axioms four_differences
#print axioms three_record_differences

end TurmiteLean.Highways.PlateauTerminalSliding
