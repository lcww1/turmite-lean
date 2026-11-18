import TurmiteLean.Parity.BlankStage45

/-!
# The blank history at stages 6 and 7 as explicit fields, the frozen stage-7 traversal and the visited sets V₆, V₇

The m6-stage7-residual-components milestone (`docs/m6_stage7_residual_components_instruction_verbatim.md`) authorises
laps 5 and 6 of the blank history, producing stages 6 and 7, and the FROZEN stage-7 geometry. This module gives the two
stages as explicit computable fields and proves that they ARE the repository's semantic stages `lapIter 6 blank` and
`lapIter 7 blank`. It forms no field beyond stage 7.

* Data: `blankStage6` (2 on `blankRing`, 0 at every other cell, the four cells of `blankCore` included) and
  `blankStage7` (1 on the core, 2 on the ring), each 0 at every cell outside the block [−2, 1] × [−2, 1].
* Lap 5 is the reviewed complete lap of `blankStage5` (`exists_lap_blankStage5`, length 20); its visit counts are the
  reviewed `visitCount_blankStage5` (2 on the core, 1 on the ring, 0 elsewhere).
* Traces, kernel-evaluated by `decide` on closed terms: the frozen itineraries of `blankStage6` and of `blankStage7` at
  the indices 0–4 are `blankCoreTrace` followed by the axis edge.
* Complete laps: for each of the two fields the closure, the first-return property (no return of the axis edge at any
  earlier positive index, kernel-evaluated over the whole bounded range) and the reviewed `exists_lap_of_first_return`
  give the complete first directed period: length 4 for lap 6 and for the frozen stage-7 traversal.
* Visit counts of EVERY cell, through the reviewed `visitCount_eq_count_of_first_return` and the cell list of one
  period: lap 6 and the frozen stage-7 traversal each pass each core cell once and no other cell.
* Transitions: `lapSymbols` takes `blankStage5` to `blankStage6` (lap 5: 2 + 2 = 0 on the core, 1 + 1 = 2 on the ring,
  0 + 0 elsewhere) and `blankStage6` to `blankStage7` (lap 6: 0 + 1 = 1 on the core, 2 + 0 = 2 on the ring, 0 + 0
  elsewhere); hence, by the reviewed `lapIter_succ'`, `lapIter 6 blank = blankStage6` and `lapIter 7 blank = blankStage7`.
* Visited sets, DERIVED from the reviewed update `visitedIter_succ'`, the reviewed `visitedIter_five_blank` and the
  visit counts of laps 5 and 6, not from the support of the symbols: V₆ and V₇ are both the core and the ring.

`lapSymbols` is applied to the fields of stages 5 and 6 only. The stage-7 traversal is frozen geometry: no symbol of the
stage-7 field is updated.
-/

namespace TurmiteLean.Parity
open Classical

/-- The explicit field of stage 6: 2 on `blankRing` (rotor `right`), 0 elsewhere, the core included (rotor `left`). -/
def blankStage6 : SymbolField := fun x => if x ∈ blankRing then 2 else 0

/-- The explicit field of stage 7: 1 on `blankCore` (rotor `left`), 2 on `blankRing` (rotor `right`), 0 elsewhere. -/
def blankStage7 : SymbolField := fun x => if x ∈ blankCore then 1 else if x ∈ blankRing then 2 else 0

/-- Lap 5: `blankStage5` becomes `blankStage6` (2 + 2 = 0 on the core, 1 + 1 = 2 on the ring, 0 + 0 elsewhere), by the
reviewed visit counts `visitCount_blankStage5` of the complete lap of `blankStage5`. -/
theorem lapSymbols_blankStage5 : lapSymbols blankStage5 = blankStage6 := by
  funext x
  show blankStage5 x + increment (visitCount blankStage5 x) = blankStage6 x
  rw [visitCount_blankStage5 x]
  show (if x ∈ blankCore then (2 : Symbol) else if x ∈ blankRing then 1 else 0) +
      increment (if x ∈ blankCore then 2 else if x ∈ blankRing then 1 else 0) =
    (if x ∈ blankRing then 2 else 0)
  by_cases hc : x ∈ blankCore
  · have hr : ¬ x ∈ blankRing := (by decide : ∀ y : Cell, y ∈ blankCore → ¬ y ∈ blankRing) x hc
    rw [ite_eq_left hc, ite_eq_left hc, ite_eq_right hr]
    decide
  · rw [ite_eq_right hc, ite_eq_right hc]
    by_cases hr : x ∈ blankRing
    · rw [ite_eq_left hr, ite_eq_left hr, ite_eq_left hr]
      decide
    · rw [ite_eq_right hr, ite_eq_right hr, ite_eq_right hr]
      decide

/-- Stage 6 of the blank history is `blankStage6`. -/
theorem lapIter_six_blank : lapIter 6 blank = blankStage6 :=
  (lapIter_succ' 5 blank).trans ((congrArg lapSymbols lapIter_five_blank).trans lapSymbols_blankStage5)

/-- The frozen itinerary of `blankStage6` at the indices 0–4: the core loop `blankCoreTrace`, closed at the axis edge. -/
theorem itinerary_blankStage6_trace : (List.range 5).map (itinerary blankStage6) = blankCoreTrace ++ [axisEdge] := by decide

/-- Lap 6, the lap of `blankStage6` (the complete first directed period), has length 4. -/
theorem exists_lap_blankStage6 : ∃ lap : Lap blankStage6, lap.length = 4 :=
  exists_lap_of_first_return _ _ (by decide) (by decide) (by decide)

/-- The visit count of every cell in lap 6: 1 on the core, 0 elsewhere (the ring is not passed). -/
theorem visitCount_blankStage6 : ∀ x : Cell, visitCount blankStage6 x = if x ∈ blankCore then 1 else 0 := by
  intro x
  rw [visitCount_eq_count_of_first_return blankStage6 4 (blankCoreTrace.map HalfEdge.cell)
    (by decide) (by decide) (by decide) (by decide) x]
  by_cases hx : x ∈ blankCore
  · rw [ite_eq_left hx]
    exact (by decide : ∀ y : Cell, y ∈ blankCore → (blankCoreTrace.map HalfEdge.cell).count y = 1) x hx
  · rw [ite_eq_right hx]
    exact List.count_eq_zero_of_not_mem (fun hm =>
      hx ((by decide : ∀ y : Cell, y ∈ blankCoreTrace.map HalfEdge.cell → y ∈ blankCore) x hm))

/-- Lap 6: `blankStage6` becomes `blankStage7` (0 + 1 = 1 on the core, 2 + 0 = 2 on the ring, 0 + 0 elsewhere). -/
theorem lapSymbols_blankStage6 : lapSymbols blankStage6 = blankStage7 := by
  funext x
  show blankStage6 x + increment (visitCount blankStage6 x) = blankStage7 x
  rw [visitCount_blankStage6 x]
  show (if x ∈ blankRing then (2 : Symbol) else 0) + increment (if x ∈ blankCore then 1 else 0) =
    (if x ∈ blankCore then 1 else if x ∈ blankRing then 2 else 0)
  by_cases hc : x ∈ blankCore
  · have hr : ¬ x ∈ blankRing := (by decide : ∀ y : Cell, y ∈ blankCore → ¬ y ∈ blankRing) x hc
    rw [ite_eq_right hr, ite_eq_left hc, ite_eq_left hc]
    decide
  · rw [ite_eq_right hc, ite_eq_right hc]
    by_cases hr : x ∈ blankRing
    · rw [ite_eq_left hr]
      decide
    · rw [ite_eq_right hr]
      decide

/-- Stage 7 of the blank history is `blankStage7`. -/
theorem lapIter_seven_blank : lapIter 7 blank = blankStage7 :=
  (lapIter_succ' 6 blank).trans ((congrArg lapSymbols lapIter_six_blank).trans lapSymbols_blankStage6)

/-- The frozen itinerary of `blankStage7` at the indices 0–4: every core rotor is `left`, as at stage 6, so it is the
core loop `blankCoreTrace`, closed at the axis edge. -/
theorem itinerary_blankStage7_trace : (List.range 5).map (itinerary blankStage7) = blankCoreTrace ++ [axisEdge] := by decide

/-- The frozen stage-7 traversal, the complete first directed period of the itinerary of `blankStage7`, has length 4. -/
theorem exists_lap_blankStage7 : ∃ lap : Lap blankStage7, lap.length = 4 :=
  exists_lap_of_first_return _ _ (by decide) (by decide) (by decide)

/-- The visit count of every cell in the frozen stage-7 traversal: 1 on the core, 0 elsewhere. -/
theorem visitCount_blankStage7 : ∀ x : Cell, visitCount blankStage7 x = if x ∈ blankCore then 1 else 0 := by
  intro x
  rw [visitCount_eq_count_of_first_return blankStage7 4 (blankCoreTrace.map HalfEdge.cell)
    (by decide) (by decide) (by decide) (by decide) x]
  by_cases hx : x ∈ blankCore
  · rw [ite_eq_left hx]
    exact (by decide : ∀ y : Cell, y ∈ blankCore → (blankCoreTrace.map HalfEdge.cell).count y = 1) x hx
  · rw [ite_eq_right hx]
    exact List.count_eq_zero_of_not_mem (fun hm =>
      hx ((by decide : ∀ y : Cell, y ∈ blankCoreTrace.map HalfEdge.cell → y ∈ blankCore) x hm))

/-- **The stage-6 visited set**, derived from the reviewed update `visitedIter_succ'` and the reviewed visit counts of
lap 5: the core and the ring (lap 5 passes only core and ring cells, which are visited already). -/
theorem visitedIter_six_blank : ∀ x : Cell, visitedIter 6 blank emptyVisited x = true ↔ x ∈ blankCore ∨ x ∈ blankRing := by
  intro x
  have h6 : visitedIter 6 blank emptyVisited = lapVisited (lapIter 5 blank) (visitedIter 5 blank emptyVisited) :=
    visitedIter_succ' 5 blank emptyVisited
  rw [h6]
  show (visitedIter 5 blank emptyVisited x || decide (0 < visitCount (lapIter 5 blank) x)) = true ↔
    x ∈ blankCore ∨ x ∈ blankRing
  rw [Bool.or_eq_true, decide_eq_true_iff, visitedIter_five_blank x, lapIter_five_blank, visitCount_blankStage5 x]
  by_cases hc : x ∈ blankCore
  · rw [ite_eq_left hc]
    exact ⟨fun _ => Or.inl hc, fun _ => Or.inl (Or.inl hc)⟩
  · rw [ite_eq_right hc]
    by_cases hr : x ∈ blankRing
    · rw [ite_eq_left hr]
      exact ⟨fun _ => Or.inr hr, fun _ => Or.inl (Or.inr hr)⟩
    · rw [ite_eq_right hr]
      exact ⟨fun h => h.elim id (fun h0 => absurd h0 (Nat.lt_irrefl 0)), fun h => Or.inl h⟩

/-- **The stage-7 visited set**, derived from the reviewed update `visitedIter_succ'` and the visit counts of lap 6: the
core and the ring (lap 6 passes only core cells, which are visited already). -/
theorem visitedIter_seven_blank : ∀ x : Cell, visitedIter 7 blank emptyVisited x = true ↔ x ∈ blankCore ∨ x ∈ blankRing := by
  intro x
  have h7 : visitedIter 7 blank emptyVisited = lapVisited (lapIter 6 blank) (visitedIter 6 blank emptyVisited) :=
    visitedIter_succ' 6 blank emptyVisited
  rw [h7]
  show (visitedIter 6 blank emptyVisited x || decide (0 < visitCount (lapIter 6 blank) x)) = true ↔
    x ∈ blankCore ∨ x ∈ blankRing
  rw [Bool.or_eq_true, decide_eq_true_iff, visitedIter_six_blank x, lapIter_six_blank, visitCount_blankStage6 x]
  by_cases hc : x ∈ blankCore
  · rw [ite_eq_left hc]
    exact ⟨fun _ => Or.inl hc, fun _ => Or.inl (Or.inl hc)⟩
  · rw [ite_eq_right hc]
    exact ⟨fun h => h.elim id (fun h0 => absurd h0 (Nat.lt_irrefl 0)), fun h => Or.inl h⟩

end TurmiteLean.Parity
