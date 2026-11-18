import TurmiteLean.Parity.Stage3Components

/-!
# The blank history at stages 4 and 5 as explicit fields, the frozen stage-5 traversal and the visited sets V₄, V₅

The m6-stage5-residual-components milestone (`docs/m6_stage5_residual_components_instruction_verbatim.md`) authorises
laps 3 and 4 of the blank history, producing stages 4 and 5, and the FROZEN stage-5 geometry. This module gives the two
stages as explicit computable fields and proves that they ARE the repository's semantic stages `lapIter 4 blank` and
`lapIter 5 blank`. It forms no field beyond stage 5.

* Data: `blankStage4` (1 on `blankCore` and on `blankRing`, the sixteen cells of the block [−2, 1] × [−2, 1]) and
  `blankStage5` (2 on the core, 1 on the ring), each 0 at every other cell.
* Traces, kernel-evaluated by `decide` on closed terms: the frozen itinerary of `blankStage4` at the indices 0–4 is
  `blankCoreTrace` followed by the axis edge (every stage-4 rotor is `left`); that of `blankStage5` at the indices
  0–20 is `blankStage2Trace` followed by the axis edge (the stage-5 rotors are the rotors of `blankStage2`).
* Complete laps: for each field the closure, the first-return property (no return of the axis edge at any earlier
  positive index, kernel-evaluated over the whole bounded range) and the reviewed `exists_lap_of_first_return` give the
  complete first directed period: length 4 for lap 4, length 20 for the frozen stage-5 traversal.
* Visit counts of EVERY cell, through the reviewed `visitCount_eq_count_of_first_return` and the cell list of one
  period: lap 4 passes each core cell once and no other cell; the frozen stage-5 traversal passes each core cell twice
  and each ring cell once.
* Transitions: `lapSymbols` takes `blankStage3` to `blankStage4` (lap 3, by the reviewed `visitCount_blankStage3`:
  0 + 1 on the core, 1 + 0 on the ring) and `blankStage4` to `blankStage5` (lap 4: 1 + 1 = 2 on the core); hence, by
  the reviewed `lapIter_succ'`, `lapIter 4 blank = blankStage4` and `lapIter 5 blank = blankStage5`.
* Visited sets, DERIVED from the reviewed update `visitedIter_succ'`, `visitedIter_three_blank` and the visit counts of
  laps 3 and 4, not from the support of the symbols: V₄ and V₅ are both the core and the ring.

`lapSymbols` is applied to the fields of stages 3 and 4 only. The stage-5 traversal is frozen geometry: no symbol of the
stage-5 field is updated.
-/

namespace TurmiteLean.Parity
open Classical

/-- The explicit field of stage 4: 1 on `blankCore` and on `blankRing`, 0 elsewhere (every rotor `left`). -/
def blankStage4 : SymbolField := fun x => if x ∈ blankCore ∨ x ∈ blankRing then 1 else 0

/-- The explicit field of stage 5: 2 on `blankCore` (rotor `right`), 1 on `blankRing`, 0 elsewhere. -/
def blankStage5 : SymbolField := fun x => if x ∈ blankCore then 2 else if x ∈ blankRing then 1 else 0

/-- The frozen itinerary of `blankStage4` at the indices 0–4: every rotor is `left`, so it is the loop of stage 0. -/
theorem itinerary_blankStage4_trace : (List.range 5).map (itinerary blankStage4) = blankCoreTrace ++ [axisEdge] := by decide

/-- The frozen itinerary of `blankStage5` at the indices 0–20: its rotors are those of `blankStage2`, so it is
`blankStage2Trace`, closed at the axis edge. -/
theorem itinerary_blankStage5_trace : (List.range 21).map (itinerary blankStage5) = blankStage2Trace ++ [axisEdge] := by decide

/-- Lap 4, the lap of `blankStage4` (the complete first directed period), has length 4. -/
theorem exists_lap_blankStage4 : ∃ lap : Lap blankStage4, lap.length = 4 :=
  exists_lap_of_first_return _ _ (by decide) (by decide) (by decide)

set_option maxRecDepth 4096 in
/-- The frozen stage-5 traversal, the complete first directed period of the itinerary of `blankStage5`, has length 20.
(The elaborator's evaluation of the closure at index 20 needs a recursion depth above the default, as for
`exists_lap_blankStage2`; the kernel check is unchanged.) -/
theorem exists_lap_blankStage5 : ∃ lap : Lap blankStage5, lap.length = 20 :=
  exists_lap_of_first_return _ _ (by decide) (by decide) (by decide)

/-- The visit count of every cell in lap 4: 1 on the core, 0 elsewhere. -/
theorem visitCount_blankStage4 : ∀ x : Cell, visitCount blankStage4 x = if x ∈ blankCore then 1 else 0 := by
  intro x
  rw [visitCount_eq_count_of_first_return blankStage4 4 (blankCoreTrace.map HalfEdge.cell)
    (by decide) (by decide) (by decide) (by decide) x]
  by_cases hx : x ∈ blankCore
  · rw [ite_eq_left hx]
    exact (by decide : ∀ y : Cell, y ∈ blankCore → (blankCoreTrace.map HalfEdge.cell).count y = 1) x hx
  · rw [ite_eq_right hx]
    exact List.count_eq_zero_of_not_mem (fun hm =>
      hx ((by decide : ∀ y : Cell, y ∈ blankCoreTrace.map HalfEdge.cell → y ∈ blankCore) x hm))

set_option maxRecDepth 4096 in
/-- The visit count of every cell in the frozen stage-5 traversal: 2 on the core (each core cell is passed twice), 1 on
the ring, 0 elsewhere. (The same recursion depth as for `exists_lap_blankStage5`.) -/
theorem visitCount_blankStage5 : ∀ x : Cell, visitCount blankStage5 x = if x ∈ blankCore then 2 else if x ∈ blankRing then 1 else 0 := by
  intro x
  rw [visitCount_eq_count_of_first_return blankStage5 20 (blankStage2Trace.map HalfEdge.cell)
    (by decide) (by decide) (by decide) (by decide) x]
  by_cases hc : x ∈ blankCore
  · rw [ite_eq_left hc]
    exact (by decide : ∀ y : Cell, y ∈ blankCore → (blankStage2Trace.map HalfEdge.cell).count y = 2) x hc
  · rw [ite_eq_right hc]
    by_cases hr : x ∈ blankRing
    · rw [ite_eq_left hr]
      exact (by decide : ∀ y : Cell, y ∈ blankRing → (blankStage2Trace.map HalfEdge.cell).count y = 1) x hr
    · rw [ite_eq_right hr]
      exact List.count_eq_zero_of_not_mem (fun hm =>
        (((by decide : ∀ y : Cell, y ∈ blankStage2Trace.map HalfEdge.cell → y ∈ blankCore ∨ y ∈ blankRing) x hm).elim
          hc hr))

/-- Lap 3: `blankStage3` becomes `blankStage4` (0 + 1 on the core, 1 + 0 on the ring, 0 + 0 elsewhere). -/
theorem lapSymbols_blankStage3 : lapSymbols blankStage3 = blankStage4 := by
  funext x
  show blankStage3 x + increment (visitCount blankStage3 x) = blankStage4 x
  rw [visitCount_blankStage3 x]
  show (if x ∈ blankRing then (1 : Symbol) else 0) + increment (if x ∈ blankCore then 1 else 0) =
    (if x ∈ blankCore ∨ x ∈ blankRing then 1 else 0)
  by_cases hc : x ∈ blankCore
  · have hr : ¬ x ∈ blankRing := (by decide : ∀ y : Cell, y ∈ blankCore → ¬ y ∈ blankRing) x hc
    rw [ite_eq_right hr, ite_eq_left hc, ite_eq_left (Or.inl hc : x ∈ blankCore ∨ x ∈ blankRing)]
    decide
  · rw [ite_eq_right hc]
    by_cases hr : x ∈ blankRing
    · rw [ite_eq_left hr, ite_eq_left (Or.inr hr : x ∈ blankCore ∨ x ∈ blankRing)]
      decide
    · rw [ite_eq_right hr, ite_eq_right (fun h => h.elim hc hr : ¬ (x ∈ blankCore ∨ x ∈ blankRing))]
      decide

/-- Lap 4: `blankStage4` becomes `blankStage5` (1 + 1 on the core, 1 + 0 on the ring, 0 + 0 elsewhere). -/
theorem lapSymbols_blankStage4 : lapSymbols blankStage4 = blankStage5 := by
  funext x
  show blankStage4 x + increment (visitCount blankStage4 x) = blankStage5 x
  rw [visitCount_blankStage4 x]
  show (if x ∈ blankCore ∨ x ∈ blankRing then (1 : Symbol) else 0) + increment (if x ∈ blankCore then 1 else 0) =
    (if x ∈ blankCore then 2 else if x ∈ blankRing then 1 else 0)
  by_cases hc : x ∈ blankCore
  · rw [ite_eq_left (Or.inl hc : x ∈ blankCore ∨ x ∈ blankRing), ite_eq_left hc, ite_eq_left hc]
    decide
  · rw [ite_eq_right hc, ite_eq_right hc]
    by_cases hr : x ∈ blankRing
    · rw [ite_eq_left (Or.inr hr : x ∈ blankCore ∨ x ∈ blankRing), ite_eq_left hr]
      decide
    · rw [ite_eq_right (fun h => h.elim hc hr : ¬ (x ∈ blankCore ∨ x ∈ blankRing)), ite_eq_right hr]
      decide

/-- Stage 4 of the blank history is `blankStage4`. -/
theorem lapIter_four_blank : lapIter 4 blank = blankStage4 :=
  (lapIter_succ' 3 blank).trans ((congrArg lapSymbols lapIter_three_blank).trans lapSymbols_blankStage3)

/-- Stage 5 of the blank history is `blankStage5`. -/
theorem lapIter_five_blank : lapIter 5 blank = blankStage5 :=
  (lapIter_succ' 4 blank).trans ((congrArg lapSymbols lapIter_four_blank).trans lapSymbols_blankStage4)

/-- **The stage-4 visited set**, derived from the reviewed update `visitedIter_succ'` and the visit counts of lap 3: the
core and the ring (lap 3 passes only core cells, which are visited already). -/
theorem visitedIter_four_blank : ∀ x : Cell, visitedIter 4 blank emptyVisited x = true ↔ x ∈ blankCore ∨ x ∈ blankRing := by
  intro x
  have h4 : visitedIter 4 blank emptyVisited = lapVisited (lapIter 3 blank) (visitedIter 3 blank emptyVisited) :=
    visitedIter_succ' 3 blank emptyVisited
  rw [h4]
  show (visitedIter 3 blank emptyVisited x || decide (0 < visitCount (lapIter 3 blank) x)) = true ↔
    x ∈ blankCore ∨ x ∈ blankRing
  rw [Bool.or_eq_true, decide_eq_true_iff, visitedIter_three_blank x, lapIter_three_blank, visitCount_blankStage3 x]
  by_cases hc : x ∈ blankCore
  · rw [ite_eq_left hc]
    exact ⟨fun _ => Or.inl hc, fun _ => Or.inl (Or.inl hc)⟩
  · rw [ite_eq_right hc]
    exact ⟨fun h => h.elim id (fun h0 => absurd h0 (Nat.lt_irrefl 0)), fun h => Or.inl h⟩

/-- **The stage-5 visited set**, derived from the reviewed update `visitedIter_succ'` and the visit counts of lap 4: the
core and the ring (lap 4 passes only core cells, which are visited already). -/
theorem visitedIter_five_blank : ∀ x : Cell, visitedIter 5 blank emptyVisited x = true ↔ x ∈ blankCore ∨ x ∈ blankRing := by
  intro x
  have h5 : visitedIter 5 blank emptyVisited = lapVisited (lapIter 4 blank) (visitedIter 4 blank emptyVisited) :=
    visitedIter_succ' 4 blank emptyVisited
  rw [h5]
  show (visitedIter 4 blank emptyVisited x || decide (0 < visitCount (lapIter 4 blank) x)) = true ↔
    x ∈ blankCore ∨ x ∈ blankRing
  rw [Bool.or_eq_true, decide_eq_true_iff, visitedIter_four_blank x, lapIter_four_blank, visitCount_blankStage4 x]
  by_cases hc : x ∈ blankCore
  · rw [ite_eq_left hc]
    exact ⟨fun _ => Or.inl hc, fun _ => Or.inl (Or.inl hc)⟩
  · rw [ite_eq_right hc]
    exact ⟨fun h => h.elim id (fun h0 => absurd h0 (Nat.lt_irrefl 0)), fun h => Or.inl h⟩

end TurmiteLean.Parity
