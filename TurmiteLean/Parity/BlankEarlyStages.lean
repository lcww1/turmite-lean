import TurmiteLean.Parity.LapTrace
import TurmiteLean.Parity.Returns

/-!
# The blank history at stages 0–3 as explicit fields

The m6-stage3-oc-witness milestone (`docs/m6_stage3_oc_witness_instruction_verbatim.md`) authorises the evaluation
of stages 0–3 of the blank history and nothing beyond. This module gives these stages as explicit computable data
and proves that they ARE the repository's semantic stages `lapIter k blank` for k = 1, 2, 3.

* Data: `blankCore`, the cells (0, 0), (−1, 0), (−1, −1), (0, −1) around the lattice vertex (−1/2, −1/2), the
  south-west corner of the origin cell; `blankRing`, the twelve cells of the block [−2, 1] × [−2, 1] outside it, in
  the order in which lap 2 meets them; the fields `blankStage1` (1 on the core), `blankStage2` (2 on the core) and
  `blankStage3` (1 on the ring), each 0 elsewhere; the traces `blankCoreTrace` (the four entry half-edges of the
  loop of the all-left tiling around (−1/2, −1/2)) and `blankStage2Trace` (twenty entry half-edges).
* Traces, kernel-evaluated by `decide` on closed terms: the frozen itinerary of `blank`, of `blankStage1` and of
  `blankStage3` at the indices 0–4 is `blankCoreTrace` followed by the axis edge, and that of `blankStage2` at the
  indices 0–20 is `blankStage2Trace` followed by the axis edge.
* Complete laps: for each of the four fields the closure, the first-return property (no return of the axis edge at
  any earlier positive index, kernel-evaluated over the whole bounded range) and `exists_lap_of_first_return` give
  a lap, the complete first directed period, of length 4, 4, 20 and 4.
* Visit counts of EVERY cell, through `visitCount_eq_count_of_first_return` and the cell list of one period: 1 on
  the core at stages 0, 1 and 3; at stage 2, 2 on the core and 1 on the ring; 0 at every other cell.
* Transitions: `lapSymbols` takes `blank` to `blankStage1`, `blankStage1` to `blankStage2` and `blankStage2` to
  `blankStage3` (closed `Fin 4` arithmetic: 2 + 2 = 0 on the core, 0 + 1 = 1 on the ring); hence, through the
  reviewed `lapIter_succ'`, `lapIter k blank` is `blankStage1`, `blankStage2`, `blankStage3` for k = 1, 2, 3. The
  visited set after two laps is the core.

The lap of `blankStage3` is used only as a frozen traversal of the stage-3 tiling: `lapSymbols` is applied to the
fields of stages 0, 1 and 2 only.
-/

namespace TurmiteLean.Parity
open Classical

/-- The four cells around the lattice vertex (−1/2, −1/2), the south-west corner of the origin cell. -/
def blankCore : List Cell := [(0, 0), (-1, 0), (-1, -1), (0, -1)]

/-- The twelve cells of the block [−2, 1] × [−2, 1] outside `blankCore`, in the order in which lap 2 meets them. -/
def blankRing : List Cell :=
  [(1, 0), (1, 1), (0, 1), (-1, 1), (-2, 1), (-2, 0), (-2, -1), (-2, -2), (-1, -2), (0, -2), (1, -2), (1, -1)]

/-- The explicit field of stage 1: 1 on `blankCore`, 0 elsewhere. -/
def blankStage1 : SymbolField := fun x => if x ∈ blankCore then 1 else 0

/-- The explicit field of stage 2: 2 on `blankCore` (rotor `right`), 0 elsewhere. -/
def blankStage2 : SymbolField := fun x => if x ∈ blankCore then 2 else 0

/-- The explicit field of stage 3: 1 on `blankRing`, 0 elsewhere (every rotor `left`). -/
def blankStage3 : SymbolField := fun x => if x ∈ blankRing then 1 else 0

/-- One period of the frozen itinerary of the all-left tiling from the axis edge: the four-arc loop around the
vertex (−1/2, −1/2), one entry half-edge in each core cell. -/
def blankCoreTrace : List LatticeHalfEdge :=
  [⟨(0, 0), Side.south⟩, ⟨(-1, 0), Side.east⟩, ⟨(-1, -1), Side.north⟩, ⟨(0, -1), Side.west⟩]

/-- One period of the frozen itinerary of `blankStage2`: twenty entry half-edges, each core cell twice and each ring
cell once. -/
def blankStage2Trace : List LatticeHalfEdge :=
  [⟨(0, 0), Side.south⟩, ⟨(1, 0), Side.west⟩, ⟨(1, 1), Side.south⟩, ⟨(0, 1), Side.east⟩,
   ⟨(0, 0), Side.north⟩, ⟨(-1, 0), Side.east⟩, ⟨(-1, 1), Side.south⟩, ⟨(-2, 1), Side.east⟩,
   ⟨(-2, 0), Side.north⟩, ⟨(-1, 0), Side.west⟩, ⟨(-1, -1), Side.north⟩, ⟨(-2, -1), Side.east⟩,
   ⟨(-2, -2), Side.north⟩, ⟨(-1, -2), Side.west⟩, ⟨(-1, -1), Side.south⟩, ⟨(0, -1), Side.west⟩,
   ⟨(0, -2), Side.north⟩, ⟨(1, -2), Side.west⟩, ⟨(1, -1), Side.south⟩, ⟨(0, -1), Side.east⟩]

/-- The frozen itinerary of `blank` at the indices 0–4: the loop `blankCoreTrace`, closed at the axis edge. -/
theorem itinerary_blank_trace : (List.range 5).map (itinerary blank) = blankCoreTrace ++ [axisEdge] := by decide

/-- The frozen itinerary of `blankStage1` at the indices 0–4; its tiling is the all-left tiling, as for `blank`. -/
theorem itinerary_blankStage1_trace : (List.range 5).map (itinerary blankStage1) = blankCoreTrace ++ [axisEdge] := by decide

/-- The frozen itinerary of `blankStage2` at the indices 0–20: `blankStage2Trace`, closed at the axis edge. -/
theorem itinerary_blankStage2_trace : (List.range 21).map (itinerary blankStage2) = blankStage2Trace ++ [axisEdge] := by decide

/-- The frozen itinerary of `blankStage3` at the indices 0–4: every rotor is `left` again, so it is the loop of
stage 0. -/
theorem itinerary_blankStage3_trace : (List.range 5).map (itinerary blankStage3) = blankCoreTrace ++ [axisEdge] := by decide

/-- The lap of `blank`, the complete first directed period, has length 4. -/
theorem exists_lap_blank : ∃ lap : Lap blank, lap.length = 4 :=
  exists_lap_of_first_return _ _ (by decide) (by decide) (by decide)

/-- The lap of `blankStage1` has length 4. -/
theorem exists_lap_blankStage1 : ∃ lap : Lap blankStage1, lap.length = 4 :=
  exists_lap_of_first_return _ _ (by decide) (by decide) (by decide)

set_option maxRecDepth 4096 in
/-- The lap of `blankStage2` has length 20. (The elaborator's evaluation of the closure at index 20 needs a recursion
depth above the default; the kernel check is unchanged.) -/
theorem exists_lap_blankStage2 : ∃ lap : Lap blankStage2, lap.length = 20 :=
  exists_lap_of_first_return _ _ (by decide) (by decide) (by decide)

/-- The lap of `blankStage3` — the frozen traversal of the stage-3 tiling — has length 4. -/
theorem exists_lap_blankStage3 : ∃ lap : Lap blankStage3, lap.length = 4 :=
  exists_lap_of_first_return _ _ (by decide) (by decide) (by decide)

/-- The visit count of every cell at stage 0: 1 on the core, 0 elsewhere. -/
theorem visitCount_blank : ∀ x : Cell, visitCount blank x = if x ∈ blankCore then 1 else 0 := by
  intro x
  rw [visitCount_eq_count_of_first_return blank 4 (blankCoreTrace.map HalfEdge.cell)
    (by decide) (by decide) (by decide) (by decide) x]
  by_cases hx : x ∈ blankCore
  · rw [ite_eq_left hx]
    exact (by decide : ∀ y : Cell, y ∈ blankCore → (blankCoreTrace.map HalfEdge.cell).count y = 1) x hx
  · rw [ite_eq_right hx]
    exact List.count_eq_zero_of_not_mem (fun hm =>
      hx ((by decide : ∀ y : Cell, y ∈ blankCoreTrace.map HalfEdge.cell → y ∈ blankCore) x hm))

/-- The visit count of every cell at stage 1: 1 on the core, 0 elsewhere. -/
theorem visitCount_blankStage1 : ∀ x : Cell, visitCount blankStage1 x = if x ∈ blankCore then 1 else 0 := by
  intro x
  rw [visitCount_eq_count_of_first_return blankStage1 4 (blankCoreTrace.map HalfEdge.cell)
    (by decide) (by decide) (by decide) (by decide) x]
  by_cases hx : x ∈ blankCore
  · rw [ite_eq_left hx]
    exact (by decide : ∀ y : Cell, y ∈ blankCore → (blankCoreTrace.map HalfEdge.cell).count y = 1) x hx
  · rw [ite_eq_right hx]
    exact List.count_eq_zero_of_not_mem (fun hm =>
      hx ((by decide : ∀ y : Cell, y ∈ blankCoreTrace.map HalfEdge.cell → y ∈ blankCore) x hm))

set_option maxRecDepth 4096 in
/-- The visit count of every cell at stage 2: 2 on the core (each core cell is passed twice), 1 on the ring, 0
elsewhere. (The same recursion depth as for `exists_lap_blankStage2`.) -/
theorem visitCount_blankStage2 : ∀ x : Cell, visitCount blankStage2 x = if x ∈ blankCore then 2 else if x ∈ blankRing then 1 else 0 := by
  intro x
  rw [visitCount_eq_count_of_first_return blankStage2 20 (blankStage2Trace.map HalfEdge.cell)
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

/-- The visit count of every cell at stage 3 (the frozen stage-3 traversal): 1 on the core, 0 elsewhere. -/
theorem visitCount_blankStage3 : ∀ x : Cell, visitCount blankStage3 x = if x ∈ blankCore then 1 else 0 := by
  intro x
  rw [visitCount_eq_count_of_first_return blankStage3 4 (blankCoreTrace.map HalfEdge.cell)
    (by decide) (by decide) (by decide) (by decide) x]
  by_cases hx : x ∈ blankCore
  · rw [ite_eq_left hx]
    exact (by decide : ∀ y : Cell, y ∈ blankCore → (blankCoreTrace.map HalfEdge.cell).count y = 1) x hx
  · rw [ite_eq_right hx]
    exact List.count_eq_zero_of_not_mem (fun hm =>
      hx ((by decide : ∀ y : Cell, y ∈ blankCoreTrace.map HalfEdge.cell → y ∈ blankCore) x hm))

/-- Lap 0: the blank field becomes `blankStage1` (0 + 1 on the core). -/
theorem lapSymbols_blank : lapSymbols blank = blankStage1 := by
  funext x
  show blank x + increment (visitCount blank x) = blankStage1 x
  rw [visitCount_blank x]
  show (0 : Symbol) + increment (if x ∈ blankCore then 1 else 0) = (if x ∈ blankCore then 1 else 0)
  by_cases hx : x ∈ blankCore
  · rw [ite_eq_left hx, ite_eq_left hx]
    decide
  · rw [ite_eq_right hx, ite_eq_right hx]
    decide

/-- Lap 1: `blankStage1` becomes `blankStage2` (1 + 1 on the core). -/
theorem lapSymbols_blankStage1 : lapSymbols blankStage1 = blankStage2 := by
  funext x
  show blankStage1 x + increment (visitCount blankStage1 x) = blankStage2 x
  rw [visitCount_blankStage1 x]
  show (if x ∈ blankCore then (1 : Symbol) else 0) + increment (if x ∈ blankCore then 1 else 0) =
    (if x ∈ blankCore then 2 else 0)
  by_cases hx : x ∈ blankCore
  · rw [ite_eq_left hx, ite_eq_left hx, ite_eq_left hx]
    decide
  · rw [ite_eq_right hx, ite_eq_right hx, ite_eq_right hx]
    decide

/-- Lap 2: `blankStage2` becomes `blankStage3` (2 + 2 = 0 on the core, 0 + 1 on the ring). -/
theorem lapSymbols_blankStage2 : lapSymbols blankStage2 = blankStage3 := by
  funext x
  show blankStage2 x + increment (visitCount blankStage2 x) = blankStage3 x
  rw [visitCount_blankStage2 x]
  show (if x ∈ blankCore then (2 : Symbol) else 0) +
      increment (if x ∈ blankCore then 2 else if x ∈ blankRing then 1 else 0) = (if x ∈ blankRing then 1 else 0)
  by_cases hc : x ∈ blankCore
  · have hr : ¬ x ∈ blankRing := (by decide : ∀ y : Cell, y ∈ blankCore → ¬ y ∈ blankRing) x hc
    rw [ite_eq_left hc, ite_eq_left hc, ite_eq_right hr]
    decide
  · rw [ite_eq_right hc, ite_eq_right hc]
    by_cases hr : x ∈ blankRing
    · rw [ite_eq_left hr, ite_eq_left hr]
      decide
    · rw [ite_eq_right hr, ite_eq_right hr]
      decide

/-- Stage 1 of the blank history is `blankStage1`. -/
theorem lapIter_one_blank : lapIter 1 blank = blankStage1 :=
  (lapIter_succ' 0 blank).trans lapSymbols_blank

/-- Stage 2 of the blank history is `blankStage2`. -/
theorem lapIter_two_blank : lapIter 2 blank = blankStage2 :=
  (lapIter_succ' 1 blank).trans ((congrArg lapSymbols lapIter_one_blank).trans lapSymbols_blankStage1)

/-- Stage 3 of the blank history is `blankStage3`. -/
theorem lapIter_three_blank : lapIter 3 blank = blankStage3 :=
  (lapIter_succ' 2 blank).trans ((congrArg lapSymbols lapIter_two_blank).trans lapSymbols_blankStage2)

/-- The visited set after two laps is the core. -/
theorem visitedIter_two_blank : ∀ x : Cell, visitedIter 2 blank emptyVisited x = true ↔ x ∈ blankCore := by
  intro x
  show ((emptyVisited x || decide (0 < visitCount blank x)) || decide (0 < visitCount (lapSymbols blank) x)) = true ↔
    x ∈ blankCore
  rw [Bool.or_eq_true, Bool.or_eq_true, decide_eq_true_iff, decide_eq_true_iff, lapSymbols_blank, visitCount_blank,
    visitCount_blankStage1]
  by_cases hx : x ∈ blankCore
  · rw [ite_eq_left hx]
    exact ⟨fun _ => hx, fun _ => Or.inr Nat.one_pos⟩
  · rw [ite_eq_right hx]
    refine ⟨fun h => ?_, fun h => absurd h hx⟩
    rcases h with (h | h) | h
    · exact absurd h Bool.false_ne_true
    · exact absurd h (Nat.lt_irrefl 0)
    · exact absurd h (Nat.lt_irrefl 0)

end TurmiteLean.Parity
