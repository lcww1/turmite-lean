import TurmiteLean.Parity.BlankEarlyStages
import TurmiteLean.Parity.Companions

/-!
# An odd cell off the origin curve at stage 3 of the blank history

The m6-stage3-oc-witness milestone (`docs/m6_stage3_oc_witness_instruction_verbatim.md`). With σ_k the field
`lapIter k blank`, the commission's target is a cell w with `parity (σ_3 w) = 1` and `¬ GammaCell σ_3 w`, where
`GammaCell σ w` says that SOME side of w lies on the origin component of the tiling of σ.

* The stage-3 origin curve: `gammaCell_stage3_iff` — its cells are exactly the four cells of `blankCore`
  (`lapIter_three_blank`, the reviewed `gammaCell_iff` and the visit counts of the complete stage-3 lap).
* The witness (−1, 1), the cell north of the north-west core cell (−1, 0): its stage-3 symbol is 1, so its parity
  is 1 (`stage3_witness_symbol`, `stage3_witness_parity`); its stage-3 visit count is 0, so by the reviewed
  `visitCount_zero_iff` no side of it lies on the origin component (`stage3_witness_sides_off`, every `Side`, both
  arcs), and by the reviewed `gammaCell_iff` it is not a cell of the origin curve
  (`stage3_witness_not_gammaCell`). The exclusion is from the ENTIRE origin component: the stage-3 lap is the
  complete first directed period, and the reviewed counting theorem `Lap.occurrences_eq_visitCount` covers every
  entry half-edge of the component.
* The target and its consequences: `stage3_odd_cell_off_origin_curve` (the two conjuncts at w = (−1, 1)),
  `exists_stage3_odd_cell_off_origin_curve` (the commission's existential) and `blank_odd_cell_off_origin_curve`
  (the existential (OC) statement for the blank history). Beyond the commission's list: `stage3_witness_iff` (the
  stage-3 witnesses are exactly the twelve cells of `blankRing`) and `no_odd_cell_off_origin_curve_before_stage3`
  (no witness at stages 0, 1, 2).
* The actual history: `returnTime_three_blank` (the third return time is 28, derived from the reviewed
  `returnTime_succ` and `Lap.length_unique` against the explicit laps, not computed);
  `return3_odd_cell_off_origin_curve` and `walker28_odd_cell_off_origin_curve` (the actual walker's symbols at that
  return, identified with `lapIter 3 blank` by the reviewed `W_returnTime_symbols`, carry the witness).
* The description quoted in the commission, clause by clause: `stage2_right_rotor_iff`,
  `stage2_northwest_double_pass`, `stage2_northwest_passes`, `stage2_between_cells_unvisited_grazed`,
  `stage2_detaching_graze`, and `stage3_northwest_core_not_witness` (the doubly passed cell is not a witness).

No paper deduction is assumed; no stage beyond 3 is constructed.
-/

namespace TurmiteLean.Parity
open Classical

/-- The cells of the stage-3 origin curve are exactly the four core cells. -/
theorem gammaCell_stage3_iff : ∀ x : Cell, GammaCell (lapIter 3 blank) x ↔ x ∈ blankCore := by
  intro x
  rw [lapIter_three_blank, gammaCell_iff, visitCount_blankStage3 x]
  by_cases hx : x ∈ blankCore
  · rw [ite_eq_left hx]
    exact ⟨fun _ => hx, fun _ => Nat.one_pos⟩
  · rw [ite_eq_right hx]
    exact ⟨fun h => absurd h (Nat.lt_irrefl 0), fun h => absurd h hx⟩

/-- The stage-3 symbol of the witness (−1, 1) is 1. -/
theorem stage3_witness_symbol : lapIter 3 blank (-1, 1) = 1 := by
  rw [lapIter_three_blank]
  decide

/-- The stage-3 symbol of the witness is odd. -/
theorem stage3_witness_parity : parity (lapIter 3 blank (-1, 1)) = 1 := by
  rw [stage3_witness_symbol]
  decide

/-- No side of the witness lies on the stage-3 origin component: its stage-3 visit count is 0. -/
theorem stage3_witness_sides_off : ∀ s : Side, ¬ OnGamma (lapIter 3 blank) ⟨(-1, 1), s⟩ := by
  have h0 : visitCount (lapIter 3 blank) (-1, 1) = 0 := by
    rw [lapIter_three_blank, visitCount_blankStage3]
    decide
  exact (visitCount_zero_iff (lapIter 3 blank) (-1, 1)).mp h0

/-- The witness is not a cell of the stage-3 origin curve. -/
theorem stage3_witness_not_gammaCell : ¬ GammaCell (lapIter 3 blank) (-1, 1) := by
  rw [gammaCell_iff, lapIter_three_blank, visitCount_blankStage3]
  decide

/-- **The target**: the cell (−1, 1) is odd at stage 3 and lies off the stage-3 origin curve. -/
theorem stage3_odd_cell_off_origin_curve : parity (lapIter 3 blank (-1, 1)) = 1 ∧ ¬ GammaCell (lapIter 3 blank) (-1, 1) :=
  ⟨stage3_witness_parity, stage3_witness_not_gammaCell⟩

/-- The commission's existential at stage 3. -/
theorem exists_stage3_odd_cell_off_origin_curve : ∃ w : Cell, parity ((lapIter 3 blank) w) = 1 ∧ ¬ GammaCell (lapIter 3 blank) w :=
  ⟨(-1, 1), stage3_odd_cell_off_origin_curve⟩

/-- **(OC) for the blank history**: some stage has an odd cell off its origin curve. -/
theorem blank_odd_cell_off_origin_curve : ∃ (k : Nat) (w : Cell), parity (lapIter k blank w) = 1 ∧ ¬ GammaCell (lapIter k blank) w :=
  ⟨3, (-1, 1), stage3_odd_cell_off_origin_curve⟩

/-- The stage-3 witnesses are exactly the twelve cells of `blankRing`. -/
theorem stage3_witness_iff : ∀ w : Cell, (parity (lapIter 3 blank w) = 1 ∧ ¬ GammaCell (lapIter 3 blank) w) ↔ w ∈ blankRing := by
  intro w
  rw [gammaCell_stage3_iff, lapIter_three_blank]
  show (parity (if w ∈ blankRing then 1 else 0) = 1 ∧ ¬ w ∈ blankCore) ↔ w ∈ blankRing
  by_cases hw : w ∈ blankRing
  · rw [ite_eq_left hw]
    exact ⟨fun _ => hw, fun _ => ⟨by decide, (by decide : ∀ y : Cell, y ∈ blankRing → ¬ y ∈ blankCore) w hw⟩⟩
  · rw [ite_eq_right hw]
    exact ⟨fun h => absurd h.1 (by decide), fun h => absurd h hw⟩

/-- No stage before 3 has an odd cell off its origin curve: stage 0 has no odd cell, the odd cells of stage 1
lie on its origin curve, and stage 2 has no odd cell. -/
theorem no_odd_cell_off_origin_curve_before_stage3 : ∀ k : Nat, k < 3 → ∀ w : Cell, parity (lapIter k blank w) = 1 → GammaCell (lapIter k blank) w := by
  intro k hk w hw
  have hk' : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases hk' with rfl | rfl | rfl
  · exact absurd hw (by decide : ¬ parity (0 : Symbol) = 1)
  · rw [lapIter_one_blank] at hw ⊢
    rw [gammaCell_iff, visitCount_blankStage1]
    by_cases hc : w ∈ blankCore
    · rw [ite_eq_left hc]
      exact Nat.one_pos
    · have h0 : blankStage1 w = 0 := ite_eq_right hc
      rw [h0] at hw
      exact absurd hw (by decide)
  · rw [lapIter_two_blank] at hw
    by_cases hc : w ∈ blankCore
    · have h2 : blankStage2 w = 2 := ite_eq_left hc
      rw [h2] at hw
      exact absurd hw (by decide)
    · have h0 : blankStage2 w = 0 := ite_eq_right hc
      rw [h0] at hw
      exact absurd hw (by decide)

/-- The third return time of the blank history is 28 = 4 + 4 + 20: the reviewed `returnTime_succ` and, for each
lap length, the reviewed `Lap.length_unique` against the explicit laps along the stage identities. -/
theorem returnTime_three_blank : returnTime blank blank_blockAligned.finiteRotorSupport 3 = 28 := by
  obtain ⟨l0, h0⟩ := exists_lap_blank
  have e0 : (stageLap blank blank_blockAligned.finiteRotorSupport 0).length = 4 :=
    (Lap.length_unique (stageLap blank blank_blockAligned.finiteRotorSupport 0) l0).trans h0
  have x1 : ∃ lap : Lap (lapIter 1 blank), lap.length = 4 := by
    rw [lapIter_one_blank]
    exact exists_lap_blankStage1
  obtain ⟨l1, h1⟩ := x1
  have e1 : (stageLap blank blank_blockAligned.finiteRotorSupport 1).length = 4 :=
    (Lap.length_unique (stageLap blank blank_blockAligned.finiteRotorSupport 1) l1).trans h1
  have x2 : ∃ lap : Lap (lapIter 2 blank), lap.length = 20 := by
    rw [lapIter_two_blank]
    exact exists_lap_blankStage2
  obtain ⟨l2, h2⟩ := x2
  have e2 : (stageLap blank blank_blockAligned.finiteRotorSupport 2).length = 20 :=
    (Lap.length_unique (stageLap blank blank_blockAligned.finiteRotorSupport 2) l2).trans h2
  rw [returnTime_succ, returnTime_succ, returnTime_succ, returnTime_zero]
  omega

/-- The actual walker's symbols at its third return carry the witness (the reviewed `W_returnTime_symbols`). -/
theorem return3_odd_cell_off_origin_curve : parity ((W blank (returnTime blank blank_blockAligned.finiteRotorSupport 3)).symbols (-1, 1)) = 1 ∧ ¬ GammaCell (W blank (returnTime blank blank_blockAligned.finiteRotorSupport 3)).symbols (-1, 1) := by
  rw [W_returnTime_symbols blank blank_blockAligned 3]
  exact stage3_odd_cell_off_origin_curve

/-- The actual walker's symbols at time 28, the third return, carry the witness. -/
theorem walker28_odd_cell_off_origin_curve : parity ((W blank 28).symbols (-1, 1)) = 1 ∧ ¬ GammaCell (W blank 28).symbols (-1, 1) := by
  rw [← returnTime_three_blank, W_returnTime_symbols blank blank_blockAligned 3]
  exact stage3_odd_cell_off_origin_curve

/-- Clause 1 of the description: at stage 2 the right-rotor cells are exactly the four core cells. -/
theorem stage2_right_rotor_iff : ∀ x : Cell, rotorOf (lapIter 2 blank x) = Rotor.right ↔ x ∈ blankCore := by
  intro x
  rw [lapIter_two_blank]
  show rotorOf (if x ∈ blankCore then 2 else 0) = Rotor.right ↔ x ∈ blankCore
  by_cases hx : x ∈ blankCore
  · rw [ite_eq_left hx]
    exact ⟨fun _ => hx, fun _ => by decide⟩
  · rw [ite_eq_right hx]
    exact ⟨fun h => absurd h (by decide), fun h => absurd h hx⟩

/-- Clause 2: lap 2 passes the north-west core cell (−1, 0) twice. -/
theorem stage2_northwest_double_pass : visitCount (lapIter 2 blank) (-1, 0) = 2 := by
  rw [lapIter_two_blank, visitCount_blankStage2]
  decide

/-- Clauses 2 and 3: the two passes of (−1, 0) at the itinerary indices 5 and 9 of lap 2, and the three cells
between them at the indices 6, 7, 8. -/
theorem stage2_northwest_passes : itinerary (lapIter 2 blank) 5 = ⟨(-1, 0), Side.east⟩ ∧ itinerary (lapIter 2 blank) 6 = ⟨(-1, 1), Side.south⟩ ∧ itinerary (lapIter 2 blank) 7 = ⟨(-2, 1), Side.east⟩ ∧ itinerary (lapIter 2 blank) 8 = ⟨(-2, 0), Side.north⟩ ∧ itinerary (lapIter 2 blank) 9 = ⟨(-1, 0), Side.west⟩ := by
  rw [lapIter_two_blank]
  decide

/-- Clause 3: the three cells between the two passes are unvisited at stage 2, passed once by lap 2 and even. -/
theorem stage2_between_cells_unvisited_grazed : ∀ x : Cell, x ∈ [((-1, 1) : Cell), (-2, 1), (-2, 0)] → visitedIter 2 blank emptyVisited x = false ∧ visitCount (lapIter 2 blank) x = 1 ∧ parity (lapIter 2 blank x) = 0 := by
  intro x hx
  have hnc : ¬ x ∈ blankCore :=
    (by decide : ∀ y : Cell, y ∈ [((-1, 1) : Cell), (-2, 1), (-2, 0)] → ¬ y ∈ blankCore) x hx
  have hr : x ∈ blankRing :=
    (by decide : ∀ y : Cell, y ∈ [((-1, 1) : Cell), (-2, 1), (-2, 0)] → y ∈ blankRing) x hx
  refine ⟨Bool.eq_false_iff.mpr (fun h => hnc ((visitedIter_two_blank x).mp h)), ?_, ?_⟩
  · rw [lapIter_two_blank, visitCount_blankStage2, ite_eq_right hnc, ite_eq_left hr]
  · rw [lapIter_two_blank]
    show parity (if x ∈ blankCore then 2 else 0) = 0
    rw [ite_eq_right hnc]
    decide

/-- Clause 4, a detaching graze at lap 2: the witness is passed once by lap 2 with an even symbol, its south side
lies on the stage-2 origin component (itinerary index 6), and that side is off the stage-3 origin component. -/
theorem stage2_detaching_graze : visitCount (lapIter 2 blank) (-1, 1) = 1 ∧ parity (lapIter 2 blank (-1, 1)) = 0 ∧ OnGamma (lapIter 2 blank) ⟨(-1, 1), Side.south⟩ ∧ ¬ OnGamma (lapIter 3 blank) ⟨(-1, 1), Side.south⟩ := by
  refine ⟨?_, ?_, ?_, stage3_witness_sides_off Side.south⟩
  · rw [lapIter_two_blank, visitCount_blankStage2]
    decide
  · rw [lapIter_two_blank]
    decide
  · rw [← stage2_northwest_passes.2.1]
    exact itinerary_onGamma (lapIter 2 blank) 6

/-- The doubly passed cell (−1, 0) is not a witness: at stage 3 it is even and lies on the origin curve. -/
theorem stage3_northwest_core_not_witness : parity (lapIter 3 blank (-1, 0)) = 0 ∧ GammaCell (lapIter 3 blank) (-1, 0) := by
  refine ⟨?_, (gammaCell_stage3_iff (-1, 0)).mpr (by decide)⟩
  rw [lapIter_three_blank]
  decide

end TurmiteLean.Parity
