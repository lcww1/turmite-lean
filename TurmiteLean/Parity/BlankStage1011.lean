import TurmiteLean.Parity.BlankStage89

/-!
# The blank history at stages 10 and 11 as explicit fields, lap 10, the frozen stage-11 traversal and the visited sets V₁₀, V₁₁

The m6-stage11-residual-components milestone (`docs/m6_stage11_residual_components_instruction_verbatim.md`) authorises
laps 9 and 10 of the blank history, producing stages 10 and 11, and the FROZEN stage-11 geometry. This module gives the
two stages as explicit computable fields and proves that they ARE the repository's semantic stages `lapIter 10 blank` and
`lapIter 11 blank`. It forms no field beyond stage 11.

* Data: `blankStage10` (0 on `blankEast`, 2 on the other twelve cells of the core and the ring, 0 at every other cell);
  `blankLap10Trace`, the 44 entry half-edges of one period of the frozen stage-10 itinerary, in the order of the
  traversal; the lists `blankThree11`, `blankTwo11`, `blankOne11` and the field `blankStage11` (3, 2 and 1 on them, 0 at
  every other cell); `blankStage11Trace`, the 20 entry half-edges of one period of the frozen stage-11 itinerary.
* Lap 9 is the reviewed complete frozen traversal of `blankStage9` (`exists_lap_blankStage9`, length 4); its visit counts
  are the reviewed `visitCount_blankStage9` (1 on `blankEast`, 0 elsewhere).
* Traces, kernel-evaluated by `decide` on closed terms: the frozen itinerary of `blankStage10` at the indices 0–44 is
  `blankLap10Trace` followed by the axis edge; that of `blankStage11` at the indices 0–20 is `blankStage11Trace` followed
  by the axis edge.
* Complete laps: for each of the two fields the closure, the first-return property (no return of the axis edge at any
  earlier positive index, kernel-evaluated over the whole bounded range) and the reviewed `exists_lap_of_first_return`
  give the complete first directed period: length 44 for lap 10, length 20 for the frozen stage-11 traversal.
* Visit counts of EVERY cell, through the reviewed `visitCount_eq_count_of_first_return`: the number of occurrences of
  the cell in the cell list of one period (`visitCount_blankStage10`, `visitCount_blankStage11`).
* Transitions: `lapSymbols` takes `blankStage9` to `blankStage10` (lap 9: 3 + 1 = 0 on `blankEast`, 2 + 0 = 2 on the
  other twelve cells of the core and the ring, 0 + 0 elsewhere) and `blankStage10` to `blankStage11` (lap 10: on the cell
  list of its period the symbol plus the count, a closed fact over that list; 0 + 0 off it); hence, by the reviewed
  `lapIter_succ'`, `lapIter 10 blank = blankStage10` and `lapIter 11 blank = blankStage11`.
* Visited sets, DERIVED from the reviewed update `visitedIter_succ'`, the reviewed `visitedIter_nine_blank` and the visit
  counts of laps 9 and 10, not from the support of the symbols: V₁₀ is the core and the ring; V₁₁ is the core, the ring
  and the cells of lap 10.

`lapSymbols` is applied to the fields of stages 9 and 10 only. The stage-11 traversal is frozen geometry: no symbol of the
stage-11 field is updated.
-/

namespace TurmiteLean.Parity
open Classical

/-- The explicit field of stage 10: 0 on `blankEast` (rotor `left`), 2 on the other twelve cells of the core and the ring
(rotor `right`), 0 at every other cell (rotor `left`). -/
def blankStage10 : SymbolField := fun x => if x ∈ blankEast then 0 else if x ∈ blankCore then 2 else if x ∈ blankRing then 2 else 0

/-- One period of the frozen itinerary of `blankStage10` from the axis edge: forty-four entry half-edges, in the order of
the traversal. -/
def blankLap10Trace : List LatticeHalfEdge := [⟨(0, 0), Side.south⟩, ⟨(-1, 0), Side.east⟩, ⟨(-1, 1), Side.south⟩, ⟨(0, 1), Side.west⟩, ⟨(0, 0), Side.north⟩, ⟨(1, 0), Side.west⟩, ⟨(1, 1), Side.south⟩, ⟨(2, 1), Side.west⟩, ⟨(2, 2), Side.south⟩, ⟨(1, 2), Side.east⟩, ⟨(1, 1), Side.north⟩, ⟨(0, 1), Side.east⟩, ⟨(0, 2), Side.south⟩, ⟨(-1, 2), Side.east⟩, ⟨(-1, 1), Side.north⟩, ⟨(-2, 1), Side.east⟩, ⟨(-2, 2), Side.south⟩, ⟨(-3, 2), Side.east⟩, ⟨(-3, 1), Side.north⟩, ⟨(-2, 1), Side.west⟩, ⟨(-2, 0), Side.north⟩, ⟨(-3, 0), Side.east⟩, ⟨(-3, -1), Side.north⟩, ⟨(-2, -1), Side.west⟩, ⟨(-2, -2), Side.north⟩, ⟨(-3, -2), Side.east⟩, ⟨(-3, -3), Side.north⟩, ⟨(-2, -3), Side.west⟩, ⟨(-2, -2), Side.south⟩, ⟨(-1, -2), Side.west⟩, ⟨(-1, -3), Side.north⟩, ⟨(0, -3), Side.west⟩, ⟨(0, -2), Side.south⟩, ⟨(1, -2), Side.west⟩, ⟨(1, -3), Side.north⟩, ⟨(2, -3), Side.west⟩, ⟨(2, -2), Side.south⟩, ⟨(1, -2), Side.east⟩, ⟨(1, -1), Side.south⟩, ⟨(0, -1), Side.east⟩, ⟨(0, -2), Side.north⟩, ⟨(-1, -2), Side.east⟩, ⟨(-1, -1), Side.south⟩, ⟨(0, -1), Side.west⟩]

/-- The cells of stage-11 symbol 3. -/
def blankThree11 : List Cell := [(-2, -1), (-2, 0), (-1, -1), (-1, 0)]

/-- The cells of stage-11 symbol 2. -/
def blankTwo11 : List Cell := [(0, -1), (0, 0)]

/-- The cells of stage-11 symbol 1. -/
def blankOne11 : List Cell := [(-3, -3), (-3, -2), (-3, -1), (-3, 0), (-3, 1), (-3, 2), (-2, -3), (-2, 2), (-1, -3), (-1, 2), (0, -3), (0, 2), (1, -3), (1, -1), (1, 0), (1, 2), (2, -3), (2, -2), (2, 1), (2, 2)]

/-- The explicit field of stage 11: 3 on `blankThree11` and 2 on `blankTwo11` (rotor `right`), 1 on `blankOne11` and 0 at
every other cell (rotor `left`). -/
def blankStage11 : SymbolField := fun x => if x ∈ blankThree11 then 3 else if x ∈ blankTwo11 then 2 else if x ∈ blankOne11 then 1 else 0

/-- One period of the frozen itinerary of `blankStage11` from the axis edge: twenty entry half-edges, in the order of the
traversal. -/
def blankStage11Trace : List LatticeHalfEdge := [⟨(0, 0), Side.south⟩, ⟨(1, 0), Side.west⟩, ⟨(1, 1), Side.south⟩, ⟨(0, 1), Side.east⟩, ⟨(0, 0), Side.north⟩, ⟨(-1, 0), Side.east⟩, ⟨(-1, 1), Side.south⟩, ⟨(-2, 1), Side.east⟩, ⟨(-2, 0), Side.north⟩, ⟨(-3, 0), Side.east⟩, ⟨(-3, -1), Side.north⟩, ⟨(-2, -1), Side.west⟩, ⟨(-2, -2), Side.north⟩, ⟨(-1, -2), Side.west⟩, ⟨(-1, -1), Side.south⟩, ⟨(0, -1), Side.west⟩, ⟨(0, -2), Side.north⟩, ⟨(1, -2), Side.west⟩, ⟨(1, -1), Side.south⟩, ⟨(0, -1), Side.east⟩]

/-- Lap 9: `blankStage9` becomes `blankStage10` (3 + 1 = 0 on `blankEast`, 2 + 0 = 2 on the other cells of the core and
the ring, 0 + 0 elsewhere), by the reviewed visit counts `visitCount_blankStage9` of the complete frozen traversal of
`blankStage9`. -/
theorem lapSymbols_blankStage9 : lapSymbols blankStage9 = blankStage10 := by
  funext x
  show blankStage9 x + increment (visitCount blankStage9 x) = blankStage10 x
  rw [visitCount_blankStage9 x]
  show (if x ∈ blankEast then (3 : Symbol) else if x ∈ blankCore then 2 else if x ∈ blankRing then 2 else 0) +
      increment (if x ∈ blankEast then 1 else 0) =
    (if x ∈ blankEast then 0 else if x ∈ blankCore then 2 else if x ∈ blankRing then 2 else 0)
  by_cases he : x ∈ blankEast
  · rw [ite_eq_left he, ite_eq_left he, ite_eq_left he]
    decide
  · rw [ite_eq_right he, ite_eq_right he, ite_eq_right he]
    by_cases hc : x ∈ blankCore
    · rw [ite_eq_left hc]
      decide
    · rw [ite_eq_right hc]
      by_cases hr : x ∈ blankRing
      · rw [ite_eq_left hr]
        decide
      · rw [ite_eq_right hr]
        decide

/-- Stage 10 of the blank history is `blankStage10`. -/
theorem lapIter_ten_blank : lapIter 10 blank = blankStage10 :=
  (lapIter_succ' 9 blank).trans ((congrArg lapSymbols lapIter_nine_blank).trans lapSymbols_blankStage9)

/-- The frozen itinerary of `blankStage10` at the indices 0–44: the period `blankLap10Trace`, closed at the axis edge. -/
theorem itinerary_blankStage10_trace : (List.range 45).map (itinerary blankStage10) = blankLap10Trace ++ [axisEdge] := by decide

set_option maxRecDepth 4096 in
/-- Lap 10, the lap of `blankStage10` (the complete first directed period), has length 44. -/
theorem exists_lap_blankStage10 : ∃ lap : Lap blankStage10, lap.length = 44 :=
  exists_lap_of_first_return _ _ (by decide) (by decide) (by decide)

set_option maxRecDepth 4096 in
/-- The visit count of every cell in lap 10: its number of occurrences in the cell list of the period. -/
theorem visitCount_blankStage10 : ∀ x : Cell, visitCount blankStage10 x = (blankLap10Trace.map HalfEdge.cell).count x := by
  intro x
  exact visitCount_eq_count_of_first_return blankStage10 44 (blankLap10Trace.map HalfEdge.cell)
    (by decide) (by decide) (by decide) (by decide) x

/-- Lap 10: `blankStage10` becomes `blankStage11`. On the cell list of the period: the symbol plus its count, a closed
fact over that list. Off it: the count is 0, and every list that the two fields test is contained in that cell list, so
both fields are 0 there. -/
theorem lapSymbols_blankStage10 : lapSymbols blankStage10 = blankStage11 := by
  funext x
  show blankStage10 x + increment (visitCount blankStage10 x) = blankStage11 x
  rw [visitCount_blankStage10 x]
  by_cases hx : x ∈ blankLap10Trace.map HalfEdge.cell
  · exact (by decide : ∀ y : Cell, y ∈ blankLap10Trace.map HalfEdge.cell →
      blankStage10 y + increment ((blankLap10Trace.map HalfEdge.cell).count y) = blankStage11 y) x hx
  · have he : x ∉ blankEast := fun h =>
      hx ((by decide : ∀ y : Cell, y ∈ blankEast → y ∈ blankLap10Trace.map HalfEdge.cell) x h)
    have hc : x ∉ blankCore := fun h =>
      hx ((by decide : ∀ y : Cell, y ∈ blankCore → y ∈ blankLap10Trace.map HalfEdge.cell) x h)
    have hr : x ∉ blankRing := fun h =>
      hx ((by decide : ∀ y : Cell, y ∈ blankRing → y ∈ blankLap10Trace.map HalfEdge.cell) x h)
    have h3 : x ∉ blankThree11 := fun h =>
      hx ((by decide : ∀ y : Cell, y ∈ blankThree11 → y ∈ blankLap10Trace.map HalfEdge.cell) x h)
    have h2 : x ∉ blankTwo11 := fun h =>
      hx ((by decide : ∀ y : Cell, y ∈ blankTwo11 → y ∈ blankLap10Trace.map HalfEdge.cell) x h)
    have h1 : x ∉ blankOne11 := fun h =>
      hx ((by decide : ∀ y : Cell, y ∈ blankOne11 → y ∈ blankLap10Trace.map HalfEdge.cell) x h)
    rw [List.count_eq_zero_of_not_mem hx]
    show (if x ∈ blankEast then (0 : Symbol) else if x ∈ blankCore then 2 else if x ∈ blankRing then 2 else 0) +
        increment 0 =
      (if x ∈ blankThree11 then 3 else if x ∈ blankTwo11 then 2 else if x ∈ blankOne11 then 1 else 0)
    rw [ite_eq_right he, ite_eq_right hc, ite_eq_right hr, ite_eq_right h3, ite_eq_right h2, ite_eq_right h1]
    decide

/-- Stage 11 of the blank history is `blankStage11`. -/
theorem lapIter_eleven_blank : lapIter 11 blank = blankStage11 :=
  (lapIter_succ' 10 blank).trans ((congrArg lapSymbols lapIter_ten_blank).trans lapSymbols_blankStage10)

/-- The frozen itinerary of `blankStage11` at the indices 0–20: the period `blankStage11Trace`, closed at the axis edge. -/
theorem itinerary_blankStage11_trace : (List.range 21).map (itinerary blankStage11) = blankStage11Trace ++ [axisEdge] := by decide

set_option maxRecDepth 4096 in
/-- The frozen stage-11 traversal, the complete first directed period of the itinerary of `blankStage11`, has length
20. -/
theorem exists_lap_blankStage11 : ∃ lap : Lap blankStage11, lap.length = 20 :=
  exists_lap_of_first_return _ _ (by decide) (by decide) (by decide)

set_option maxRecDepth 4096 in
/-- The visit count of every cell in the frozen stage-11 traversal: its number of occurrences in the cell list of the
period. -/
theorem visitCount_blankStage11 : ∀ x : Cell, visitCount blankStage11 x = (blankStage11Trace.map HalfEdge.cell).count x := by
  intro x
  exact visitCount_eq_count_of_first_return blankStage11 20 (blankStage11Trace.map HalfEdge.cell)
    (by decide) (by decide) (by decide) (by decide) x

/-- **The stage-10 visited set**, derived from the reviewed update `visitedIter_succ'` and the reviewed visit counts of
lap 9: the core and the ring (lap 9 passes only the cells of `blankEast`, which are visited already). -/
theorem visitedIter_ten_blank : ∀ x : Cell, visitedIter 10 blank emptyVisited x = true ↔ x ∈ blankCore ∨ x ∈ blankRing := by
  intro x
  have h10 : visitedIter 10 blank emptyVisited = lapVisited (lapIter 9 blank) (visitedIter 9 blank emptyVisited) :=
    visitedIter_succ' 9 blank emptyVisited
  rw [h10]
  show (visitedIter 9 blank emptyVisited x || decide (0 < visitCount (lapIter 9 blank) x)) = true ↔
    x ∈ blankCore ∨ x ∈ blankRing
  rw [Bool.or_eq_true, decide_eq_true_iff, visitedIter_nine_blank x, lapIter_nine_blank, visitCount_blankStage9 x]
  by_cases he : x ∈ blankEast
  · rw [ite_eq_left he]
    have hb : x ∈ blankCore ∨ x ∈ blankRing :=
      (by decide : ∀ y : Cell, y ∈ blankEast → y ∈ blankCore ∨ y ∈ blankRing) x he
    exact ⟨fun _ => hb, fun _ => Or.inl hb⟩
  · rw [ite_eq_right he]
    exact ⟨fun h => h.elim id (fun h0 => absurd h0 (Nat.lt_irrefl 0)), fun h => Or.inl h⟩

/-- **The stage-11 visited set**, derived from the reviewed update `visitedIter_succ'` and the visit counts of lap 10:
the core, the ring and the cells of lap 10. -/
theorem visitedIter_eleven_blank : ∀ x : Cell, visitedIter 11 blank emptyVisited x = true ↔ x ∈ blankCore ∨ x ∈ blankRing ∨ x ∈ blankLap10Trace.map HalfEdge.cell := by
  intro x
  have h11 : visitedIter 11 blank emptyVisited = lapVisited (lapIter 10 blank) (visitedIter 10 blank emptyVisited) :=
    visitedIter_succ' 10 blank emptyVisited
  rw [h11]
  show (visitedIter 10 blank emptyVisited x || decide (0 < visitCount (lapIter 10 blank) x)) = true ↔
    x ∈ blankCore ∨ x ∈ blankRing ∨ x ∈ blankLap10Trace.map HalfEdge.cell
  rw [Bool.or_eq_true, decide_eq_true_iff, visitedIter_ten_blank x, lapIter_ten_blank, visitCount_blankStage10 x,
    List.count_pos_iff]
  exact or_assoc

end TurmiteLean.Parity
