import TurmiteLean.Parity.BlankStage1011

/-!
# The blank history at stages 12 and 13 as explicit fields, laps 11 and 12, the frozen stage-12 and stage-13 traversals and the visited sets V₁₂, V₁₃

The m6-stage13-residual-components milestone (`docs/m6_stage13_residual_components_instruction_verbatim.md`) authorises
laps 11 and 12 of the blank history, producing stages 12 and 13, and the FROZEN stage-13 geometry. This module gives the
two stages as explicit computable fields and proves that they ARE the repository's semantic stages `lapIter 12 blank` and
`lapIter 13 blank`. It forms no field beyond stage 13.

* Data: `blankTwo12`, the four cells of stage-12 symbol 2, and `blankOne12`, the 24 cells of stage-12 symbol 1; the fields
  `blankStage12` (2 on `blankTwo12`, 1 on `blankOne12`, 0 at every other cell) and `blankStage13` (1 on the reviewed
  `blankCore` and otherwise as `blankStage12`).
* Lap 11 is the reviewed complete frozen traversal of `blankStage11` (`exists_lap_blankStage11`, length 20); its visit
  counts are the reviewed `visitCount_blankStage11`.
* Traces, kernel-evaluated by `decide` on closed terms: the frozen itineraries of `blankStage12` and of `blankStage13` at
  the indices 0–4 are the reviewed `blankCoreTrace` followed by the axis edge.
* Complete laps: for each of the two fields the closure, the first-return property (no return of the axis edge at any
  earlier positive index, kernel-evaluated over the whole bounded range) and the reviewed `exists_lap_of_first_return`
  give the complete first directed period: length 4 for lap 12 and for the frozen stage-13 traversal.
* Visit counts of EVERY cell, through the reviewed `visitCount_eq_count_of_first_return` and the cell list of one
  period: 1 on `blankCore` and 0 at every other cell, for lap 12 and for the frozen stage-13 traversal.
* Transitions: `lapSymbols` takes `blankStage11` to `blankStage12` (lap 11: on the cell list of its period the symbol
  plus its count, a closed fact over that list; off it the symbol is kept) and `blankStage12` to `blankStage13` (lap 12:
  0 + 1 = 1 on the core, + 0 elsewhere); hence, by the reviewed `lapIter_succ'`, `lapIter 12 blank = blankStage12` and
  `lapIter 13 blank = blankStage13`.
* Visited sets, DERIVED from the reviewed update `visitedIter_succ'`, the reviewed `visitedIter_eleven_blank` and the
  visit counts of laps 11 and 12, not from the support of the symbols: V₁₂ and V₁₃ are both the core, the ring and the
  cells of lap 10 (laps 11 and 12 pass only cells that are visited already).

`lapSymbols` is applied to the fields of stages 11 and 12 only. The stage-13 traversal is frozen geometry: no symbol of
the stage-13 field is updated.
-/

namespace TurmiteLean.Parity
open Classical

/-- The cells of stage-12 symbol 2: the four cells of stage-11 symbol 1 passed once by lap 11. -/
def blankTwo12 : List Cell := [(-3, -1), (-3, 0), (1, -1), (1, 0)]

/-- The cells of stage-12 symbol 1: the eight cells of stage-11 symbol 0 passed once by lap 11 and the sixteen cells of
`blankOne11` that lap 11 does not pass. -/
def blankOne12 : List Cell := [(-3, -3), (-3, -2), (-3, 1), (-3, 2), (-2, -3), (-2, -2), (-2, 1), (-2, 2), (-1, -3), (-1, -2), (-1, 1), (-1, 2), (0, -3), (0, -2), (0, 1), (0, 2), (1, -3), (1, -2), (1, 1), (1, 2), (2, -3), (2, -2), (2, 1), (2, 2)]

/-- The explicit field of stage 12: 2 on `blankTwo12` (rotor `right`), 1 on `blankOne12` and 0 at every other cell
(rotor `left`). -/
def blankStage12 : SymbolField := fun x => if x ∈ blankTwo12 then 2 else if x ∈ blankOne12 then 1 else 0

/-- The explicit field of stage 13: 1 on `blankCore`, 2 on `blankTwo12` (rotor `right`), 1 on `blankOne12` and 0 at
every other cell (rotor `left`). -/
def blankStage13 : SymbolField := fun x => if x ∈ blankCore then 1 else if x ∈ blankTwo12 then 2 else if x ∈ blankOne12 then 1 else 0

/-- Lap 11: `blankStage11` becomes `blankStage12`. On the cell list of the reviewed stage-11 period: the symbol plus its
count, a closed fact over that list. Off it: the count is 0, the symbol is kept, and the two fields agree there. -/
theorem lapSymbols_blankStage11 : lapSymbols blankStage11 = blankStage12 := by
  funext x
  show blankStage11 x + increment (visitCount blankStage11 x) = blankStage12 x
  rw [visitCount_blankStage11 x]
  by_cases hx : x ∈ blankStage11Trace.map HalfEdge.cell
  · exact (by decide : ∀ y : Cell, y ∈ blankStage11Trace.map HalfEdge.cell →
      blankStage11 y + increment ((blankStage11Trace.map HalfEdge.cell).count y) = blankStage12 y) x hx
  · have h3 : x ∉ blankThree11 := fun h =>
      hx ((by decide : ∀ y : Cell, y ∈ blankThree11 → y ∈ blankStage11Trace.map HalfEdge.cell) x h)
    have h2 : x ∉ blankTwo11 := fun h =>
      hx ((by decide : ∀ y : Cell, y ∈ blankTwo11 → y ∈ blankStage11Trace.map HalfEdge.cell) x h)
    have hT : x ∉ blankTwo12 := fun h =>
      hx ((by decide : ∀ y : Cell, y ∈ blankTwo12 → y ∈ blankStage11Trace.map HalfEdge.cell) x h)
    rw [List.count_eq_zero_of_not_mem hx]
    show (if x ∈ blankThree11 then (3 : Symbol) else if x ∈ blankTwo11 then 2 else if x ∈ blankOne11 then 1 else 0) +
        increment 0 = (if x ∈ blankTwo12 then 2 else if x ∈ blankOne12 then 1 else 0)
    rw [ite_eq_right h3, ite_eq_right h2, ite_eq_right hT]
    by_cases h1 : x ∈ blankOne11
    · have hO : x ∈ blankOne12 :=
        ((by decide : ∀ y : Cell, y ∈ blankOne11 →
          y ∈ blankStage11Trace.map HalfEdge.cell ∨ y ∈ blankOne12) x h1).resolve_left hx
      rw [ite_eq_left h1, ite_eq_left hO]
      decide
    · have hO : x ∉ blankOne12 := fun h =>
        ((by decide : ∀ y : Cell, y ∈ blankOne12 →
          y ∈ blankStage11Trace.map HalfEdge.cell ∨ y ∈ blankOne11) x h).elim hx h1
      rw [ite_eq_right h1, ite_eq_right hO]
      decide

/-- Stage 12 of the blank history is `blankStage12`. -/
theorem lapIter_twelve_blank : lapIter 12 blank = blankStage12 :=
  (lapIter_succ' 11 blank).trans ((congrArg lapSymbols lapIter_eleven_blank).trans lapSymbols_blankStage11)

/-- The frozen itinerary of `blankStage12` at the indices 0–4: the reviewed `blankCoreTrace`, closed at the axis edge. -/
theorem itinerary_blankStage12_trace : (List.range 5).map (itinerary blankStage12) = blankCoreTrace ++ [axisEdge] := by decide

/-- Lap 12, the lap of `blankStage12` (the complete first directed period), has length 4. -/
theorem exists_lap_blankStage12 : ∃ lap : Lap blankStage12, lap.length = 4 :=
  exists_lap_of_first_return _ _ (by decide) (by decide) (by decide)

/-- The visit count of every cell in lap 12: 1 on `blankCore`, 0 at every other cell (its number of occurrences in the
cell list of the period). -/
theorem visitCount_blankStage12 : ∀ x : Cell, visitCount blankStage12 x = if x ∈ blankCore then 1 else 0 := by
  intro x
  rw [visitCount_eq_count_of_first_return blankStage12 4 (blankCoreTrace.map HalfEdge.cell)
    (by decide) (by decide) (by decide) (by decide) x]
  by_cases hc : x ∈ blankCore
  · rw [ite_eq_left hc]
    exact (by decide : ∀ y : Cell, y ∈ blankCore → (blankCoreTrace.map HalfEdge.cell).count y = 1) x hc
  · rw [ite_eq_right hc]
    exact List.count_eq_zero_of_not_mem (fun h =>
      hc ((by decide : ∀ y : Cell, y ∈ blankCoreTrace.map HalfEdge.cell → y ∈ blankCore) x h))

/-- Lap 12: `blankStage12` becomes `blankStage13` (0 + 1 = 1 on the core, the symbol kept elsewhere). -/
theorem lapSymbols_blankStage12 : lapSymbols blankStage12 = blankStage13 := by
  funext x
  show blankStage12 x + increment (visitCount blankStage12 x) = blankStage13 x
  rw [visitCount_blankStage12 x]
  show (if x ∈ blankTwo12 then (2 : Symbol) else if x ∈ blankOne12 then 1 else 0) +
      increment (if x ∈ blankCore then 1 else 0) =
    (if x ∈ blankCore then 1 else if x ∈ blankTwo12 then 2 else if x ∈ blankOne12 then 1 else 0)
  by_cases hc : x ∈ blankCore
  · have hT : x ∉ blankTwo12 := fun h => (by decide : ∀ y : Cell, y ∈ blankTwo12 → y ∉ blankCore) x h hc
    have hO : x ∉ blankOne12 := fun h => (by decide : ∀ y : Cell, y ∈ blankOne12 → y ∉ blankCore) x h hc
    rw [ite_eq_left hc, ite_eq_left hc, ite_eq_right hT, ite_eq_right hO]
    decide
  · rw [ite_eq_right hc, ite_eq_right hc]
    exact add_increment_zero _

/-- Stage 13 of the blank history is `blankStage13`. -/
theorem lapIter_thirteen_blank : lapIter 13 blank = blankStage13 :=
  (lapIter_succ' 12 blank).trans ((congrArg lapSymbols lapIter_twelve_blank).trans lapSymbols_blankStage12)

/-- The FROZEN itinerary of `blankStage13` at the indices 0–4: the reviewed `blankCoreTrace`, closed at the axis edge. -/
theorem itinerary_blankStage13_trace : (List.range 5).map (itinerary blankStage13) = blankCoreTrace ++ [axisEdge] := by decide

/-- The frozen stage-13 traversal, the complete first directed period of the itinerary of `blankStage13`, has length
4. -/
theorem exists_lap_blankStage13 : ∃ lap : Lap blankStage13, lap.length = 4 :=
  exists_lap_of_first_return _ _ (by decide) (by decide) (by decide)

/-- The visit count of every cell in the frozen stage-13 traversal: 1 on `blankCore`, 0 at every other cell. -/
theorem visitCount_blankStage13 : ∀ x : Cell, visitCount blankStage13 x = if x ∈ blankCore then 1 else 0 := by
  intro x
  rw [visitCount_eq_count_of_first_return blankStage13 4 (blankCoreTrace.map HalfEdge.cell)
    (by decide) (by decide) (by decide) (by decide) x]
  by_cases hc : x ∈ blankCore
  · rw [ite_eq_left hc]
    exact (by decide : ∀ y : Cell, y ∈ blankCore → (blankCoreTrace.map HalfEdge.cell).count y = 1) x hc
  · rw [ite_eq_right hc]
    exact List.count_eq_zero_of_not_mem (fun h =>
      hc ((by decide : ∀ y : Cell, y ∈ blankCoreTrace.map HalfEdge.cell → y ∈ blankCore) x h))

/-- **The stage-12 visited set**, derived from the reviewed update `visitedIter_succ'` and the reviewed visit counts of
lap 11: the core, the ring and the cells of lap 10 (every cell of the stage-11 period is visited already). -/
theorem visitedIter_twelve_blank : ∀ x : Cell, visitedIter 12 blank emptyVisited x = true ↔ x ∈ blankCore ∨ x ∈ blankRing ∨ x ∈ blankLap10Trace.map HalfEdge.cell := by
  intro x
  have h12 : visitedIter 12 blank emptyVisited = lapVisited (lapIter 11 blank) (visitedIter 11 blank emptyVisited) :=
    visitedIter_succ' 11 blank emptyVisited
  rw [h12]
  show (visitedIter 11 blank emptyVisited x || decide (0 < visitCount (lapIter 11 blank) x)) = true ↔
    x ∈ blankCore ∨ x ∈ blankRing ∨ x ∈ blankLap10Trace.map HalfEdge.cell
  rw [Bool.or_eq_true, decide_eq_true_iff, visitedIter_eleven_blank x, lapIter_eleven_blank, visitCount_blankStage11 x,
    List.count_pos_iff]
  constructor
  · intro h
    rcases h with h | h
    · exact h
    · exact (by decide : ∀ y : Cell, y ∈ blankStage11Trace.map HalfEdge.cell →
        y ∈ blankCore ∨ y ∈ blankRing ∨ y ∈ blankLap10Trace.map HalfEdge.cell) x h
  · intro h
    exact Or.inl h

/-- **The stage-13 visited set**, derived from the reviewed update `visitedIter_succ'` and the visit counts of lap 12:
the same cells (lap 12 passes only the core). -/
theorem visitedIter_thirteen_blank : ∀ x : Cell, visitedIter 13 blank emptyVisited x = true ↔ x ∈ blankCore ∨ x ∈ blankRing ∨ x ∈ blankLap10Trace.map HalfEdge.cell := by
  intro x
  have h13 : visitedIter 13 blank emptyVisited = lapVisited (lapIter 12 blank) (visitedIter 12 blank emptyVisited) :=
    visitedIter_succ' 12 blank emptyVisited
  rw [h13]
  show (visitedIter 12 blank emptyVisited x || decide (0 < visitCount (lapIter 12 blank) x)) = true ↔
    x ∈ blankCore ∨ x ∈ blankRing ∨ x ∈ blankLap10Trace.map HalfEdge.cell
  rw [Bool.or_eq_true, decide_eq_true_iff, visitedIter_twelve_blank x, lapIter_twelve_blank, visitCount_blankStage12 x]
  constructor
  · intro h
    rcases h with h | h
    · exact h
    · by_cases hc : x ∈ blankCore
      · exact Or.inl hc
      · rw [ite_eq_right hc] at h
        exact absurd h (Nat.lt_irrefl 0)
  · intro h
    exact Or.inl h

end TurmiteLean.Parity
