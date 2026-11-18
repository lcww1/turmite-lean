import TurmiteLean.Parity.BlankStage67

/-!
# The blank history at stages 8 and 9 as explicit fields, the frozen stage-9 traversal and the visited sets V₈, V₉

The m6-stage9-residual-components milestone (`docs/m6_stage9_residual_components_instruction_verbatim.md`) authorises
laps 7 and 8 of the blank history, producing stages 8 and 9, and the FROZEN stage-9 geometry. This module gives the two
stages as explicit computable fields and proves that they ARE the repository's semantic stages `lapIter 8 blank` and
`lapIter 9 blank`. It forms no field beyond stage 9.

* Data: `blankEast`, the cells (0, 0), (1, 0), (1, −1), (0, −1) around the lattice vertex (1/2, −1/2), the south-east
  corner of the origin cell (two cells of `blankCore` and two of `blankRing`); `blankEastTrace`, the four entry
  half-edges of the loop around that vertex, one in each cell of `blankEast`; the fields `blankStage8` (2 on the core
  and on the ring) and `blankStage9` (3 on `blankEast`, 2 on the other twelve cells of the core and the ring), each 0 at
  every cell outside the block [−2, 1] × [−2, 1].
* Lap 7 is the reviewed complete frozen traversal of `blankStage7` (`exists_lap_blankStage7`, length 4); its visit
  counts are the reviewed `visitCount_blankStage7` (1 on the core, 0 elsewhere).
* Traces, kernel-evaluated by `decide` on closed terms: the frozen itineraries of `blankStage8` and of `blankStage9` at
  the indices 0–4 are `blankEastTrace` followed by the axis edge.
* Complete laps: for each of the two fields the closure, the first-return property (no return of the axis edge at any
  earlier positive index, kernel-evaluated over the whole bounded range) and the reviewed `exists_lap_of_first_return`
  give the complete first directed period: length 4 for lap 8 and for the frozen stage-9 traversal.
* Visit counts of EVERY cell, through the reviewed `visitCount_eq_count_of_first_return` and the cell list of one
  period: lap 8 and the frozen stage-9 traversal each pass each cell of `blankEast` once and no other cell.
* Transitions: `lapSymbols` takes `blankStage7` to `blankStage8` (lap 7: 1 + 1 = 2 on the core, 2 + 0 = 2 on the ring,
  0 + 0 elsewhere) and `blankStage8` to `blankStage9` (lap 8: 2 + 1 = 3 on `blankEast`, 2 + 0 = 2 on the other cells of
  the core and the ring, 0 + 0 elsewhere); hence, by the reviewed `lapIter_succ'`, `lapIter 8 blank = blankStage8` and
  `lapIter 9 blank = blankStage9`.
* Visited sets, DERIVED from the reviewed update `visitedIter_succ'`, the reviewed `visitedIter_seven_blank` and the
  visit counts of laps 7 and 8, not from the support of the symbols: V₈ and V₉ are both the core and the ring.

`lapSymbols` is applied to the fields of stages 7 and 8 only. The stage-9 traversal is frozen geometry: no symbol of the
stage-9 field is updated.
-/

namespace TurmiteLean.Parity
open Classical

/-- The four cells around the lattice vertex (1/2, −1/2), the south-east corner of the origin cell, in the order in
which the frozen stage-8 itinerary meets them: the core cells (0, 0) and (0, −1) and the ring cells (1, 0) and
(1, −1). -/
def blankEast : List Cell := [(0, 0), (1, 0), (1, -1), (0, -1)]

/-- One period of the frozen itinerary of `blankStage8` from the axis edge: the loop of four arcs around the vertex
(1/2, −1/2), one entry half-edge in each cell of `blankEast`. -/
def blankEastTrace : List LatticeHalfEdge := [⟨(0, 0), Side.south⟩, ⟨(1, 0), Side.west⟩, ⟨(1, -1), Side.north⟩, ⟨(0, -1), Side.east⟩]

/-- The explicit field of stage 8: 2 on `blankCore` and on `blankRing` (rotor `right`), 0 elsewhere (rotor `left`). -/
def blankStage8 : SymbolField := fun x => if x ∈ blankCore then 2 else if x ∈ blankRing then 2 else 0

/-- The explicit field of stage 9: 3 on `blankEast`, 2 on the other cells of `blankCore` and `blankRing` (rotor `right`
on all sixteen), 0 elsewhere (rotor `left`). -/
def blankStage9 : SymbolField := fun x => if x ∈ blankEast then 3 else if x ∈ blankCore then 2 else if x ∈ blankRing then 2 else 0

/-- Lap 7: `blankStage7` becomes `blankStage8` (1 + 1 = 2 on the core, 2 + 0 = 2 on the ring, 0 + 0 elsewhere), by the
reviewed visit counts `visitCount_blankStage7` of the complete frozen traversal of `blankStage7`. -/
theorem lapSymbols_blankStage7 : lapSymbols blankStage7 = blankStage8 := by
  funext x
  show blankStage7 x + increment (visitCount blankStage7 x) = blankStage8 x
  rw [visitCount_blankStage7 x]
  show (if x ∈ blankCore then (1 : Symbol) else if x ∈ blankRing then 2 else 0) +
      increment (if x ∈ blankCore then 1 else 0) =
    (if x ∈ blankCore then 2 else if x ∈ blankRing then 2 else 0)
  by_cases hc : x ∈ blankCore
  · rw [ite_eq_left hc, ite_eq_left hc, ite_eq_left hc]
    decide
  · rw [ite_eq_right hc, ite_eq_right hc, ite_eq_right hc]
    by_cases hr : x ∈ blankRing
    · rw [ite_eq_left hr]
      decide
    · rw [ite_eq_right hr]
      decide

/-- Stage 8 of the blank history is `blankStage8`. -/
theorem lapIter_eight_blank : lapIter 8 blank = blankStage8 :=
  (lapIter_succ' 7 blank).trans ((congrArg lapSymbols lapIter_seven_blank).trans lapSymbols_blankStage7)

/-- The frozen itinerary of `blankStage8` at the indices 0–4: the loop `blankEastTrace` around the vertex
(1/2, −1/2), closed at the axis edge. -/
theorem itinerary_blankStage8_trace : (List.range 5).map (itinerary blankStage8) = blankEastTrace ++ [axisEdge] := by decide

/-- Lap 8, the lap of `blankStage8` (the complete first directed period), has length 4. -/
theorem exists_lap_blankStage8 : ∃ lap : Lap blankStage8, lap.length = 4 :=
  exists_lap_of_first_return _ _ (by decide) (by decide) (by decide)

/-- The visit count of every cell in lap 8: 1 on `blankEast`, 0 elsewhere. -/
theorem visitCount_blankStage8 : ∀ x : Cell, visitCount blankStage8 x = if x ∈ blankEast then 1 else 0 := by
  intro x
  rw [visitCount_eq_count_of_first_return blankStage8 4 (blankEastTrace.map HalfEdge.cell)
    (by decide) (by decide) (by decide) (by decide) x]
  by_cases hx : x ∈ blankEast
  · rw [ite_eq_left hx]
    exact (by decide : ∀ y : Cell, y ∈ blankEast → (blankEastTrace.map HalfEdge.cell).count y = 1) x hx
  · rw [ite_eq_right hx]
    exact List.count_eq_zero_of_not_mem (fun hm =>
      hx ((by decide : ∀ y : Cell, y ∈ blankEastTrace.map HalfEdge.cell → y ∈ blankEast) x hm))

/-- Lap 8: `blankStage8` becomes `blankStage9` (2 + 1 = 3 on `blankEast`, 2 + 0 = 2 on the other cells of the core and
the ring, 0 + 0 elsewhere). -/
theorem lapSymbols_blankStage8 : lapSymbols blankStage8 = blankStage9 := by
  funext x
  show blankStage8 x + increment (visitCount blankStage8 x) = blankStage9 x
  rw [visitCount_blankStage8 x]
  show (if x ∈ blankCore then (2 : Symbol) else if x ∈ blankRing then 2 else 0) +
      increment (if x ∈ blankEast then 1 else 0) =
    (if x ∈ blankEast then 3 else if x ∈ blankCore then 2 else if x ∈ blankRing then 2 else 0)
  by_cases he : x ∈ blankEast
  · rw [ite_eq_left he, ite_eq_left he]
    exact (by decide : ∀ y : Cell, y ∈ blankEast →
      (if y ∈ blankCore then (2 : Symbol) else if y ∈ blankRing then 2 else 0) + increment 1 = 3) x he
  · rw [ite_eq_right he, ite_eq_right he]
    by_cases hc : x ∈ blankCore
    · rw [ite_eq_left hc]
      decide
    · rw [ite_eq_right hc]
      by_cases hr : x ∈ blankRing
      · rw [ite_eq_left hr]
        decide
      · rw [ite_eq_right hr]
        decide

/-- Stage 9 of the blank history is `blankStage9`. -/
theorem lapIter_nine_blank : lapIter 9 blank = blankStage9 :=
  (lapIter_succ' 8 blank).trans ((congrArg lapSymbols lapIter_eight_blank).trans lapSymbols_blankStage8)

/-- The frozen itinerary of `blankStage9` at the indices 0–4: its rotors are those of `blankStage8` (the symbols 2 and 3
both carry the rotor `right`), so it is the loop `blankEastTrace`, closed at the axis edge. -/
theorem itinerary_blankStage9_trace : (List.range 5).map (itinerary blankStage9) = blankEastTrace ++ [axisEdge] := by decide

/-- The frozen stage-9 traversal, the complete first directed period of the itinerary of `blankStage9`, has length 4. -/
theorem exists_lap_blankStage9 : ∃ lap : Lap blankStage9, lap.length = 4 :=
  exists_lap_of_first_return _ _ (by decide) (by decide) (by decide)

/-- The visit count of every cell in the frozen stage-9 traversal: 1 on `blankEast`, 0 elsewhere. -/
theorem visitCount_blankStage9 : ∀ x : Cell, visitCount blankStage9 x = if x ∈ blankEast then 1 else 0 := by
  intro x
  rw [visitCount_eq_count_of_first_return blankStage9 4 (blankEastTrace.map HalfEdge.cell)
    (by decide) (by decide) (by decide) (by decide) x]
  by_cases hx : x ∈ blankEast
  · rw [ite_eq_left hx]
    exact (by decide : ∀ y : Cell, y ∈ blankEast → (blankEastTrace.map HalfEdge.cell).count y = 1) x hx
  · rw [ite_eq_right hx]
    exact List.count_eq_zero_of_not_mem (fun hm =>
      hx ((by decide : ∀ y : Cell, y ∈ blankEastTrace.map HalfEdge.cell → y ∈ blankEast) x hm))

/-- **The stage-8 visited set**, derived from the reviewed update `visitedIter_succ'` and the reviewed visit counts of
lap 7: the core and the ring (lap 7 passes only core cells, which are visited already). -/
theorem visitedIter_eight_blank : ∀ x : Cell, visitedIter 8 blank emptyVisited x = true ↔ x ∈ blankCore ∨ x ∈ blankRing := by
  intro x
  have h8 : visitedIter 8 blank emptyVisited = lapVisited (lapIter 7 blank) (visitedIter 7 blank emptyVisited) :=
    visitedIter_succ' 7 blank emptyVisited
  rw [h8]
  show (visitedIter 7 blank emptyVisited x || decide (0 < visitCount (lapIter 7 blank) x)) = true ↔
    x ∈ blankCore ∨ x ∈ blankRing
  rw [Bool.or_eq_true, decide_eq_true_iff, visitedIter_seven_blank x, lapIter_seven_blank, visitCount_blankStage7 x]
  by_cases hc : x ∈ blankCore
  · rw [ite_eq_left hc]
    exact ⟨fun _ => Or.inl hc, fun _ => Or.inl (Or.inl hc)⟩
  · rw [ite_eq_right hc]
    exact ⟨fun h => h.elim id (fun h0 => absurd h0 (Nat.lt_irrefl 0)), fun h => Or.inl h⟩

/-- **The stage-9 visited set**, derived from the reviewed update `visitedIter_succ'` and the visit counts of lap 8: the
core and the ring (lap 8 passes only the cells of `blankEast`, core and ring cells, which are visited already). -/
theorem visitedIter_nine_blank : ∀ x : Cell, visitedIter 9 blank emptyVisited x = true ↔ x ∈ blankCore ∨ x ∈ blankRing := by
  intro x
  have h9 : visitedIter 9 blank emptyVisited = lapVisited (lapIter 8 blank) (visitedIter 8 blank emptyVisited) :=
    visitedIter_succ' 8 blank emptyVisited
  rw [h9]
  show (visitedIter 8 blank emptyVisited x || decide (0 < visitCount (lapIter 8 blank) x)) = true ↔
    x ∈ blankCore ∨ x ∈ blankRing
  rw [Bool.or_eq_true, decide_eq_true_iff, visitedIter_eight_blank x, lapIter_eight_blank, visitCount_blankStage8 x]
  by_cases he : x ∈ blankEast
  · rw [ite_eq_left he]
    have hb : x ∈ blankCore ∨ x ∈ blankRing :=
      (by decide : ∀ y : Cell, y ∈ blankEast → y ∈ blankCore ∨ y ∈ blankRing) x he
    exact ⟨fun _ => hb, fun _ => Or.inl hb⟩
  · rw [ite_eq_right he]
    exact ⟨fun h => h.elim id (fun h0 => absurd h0 (Nat.lt_irrefl 0)), fun h => Or.inl h⟩

end TurmiteLean.Parity
