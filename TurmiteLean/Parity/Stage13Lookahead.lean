import TurmiteLean.Parity.Stage13ResidualTarget

/-!
# After the gate: lap 13, the frozen stage-14 traversal, the two lookahead conjuncts and the occurrence at stage 13

The m6-stage13-residual-components milestone (`docs/m6_stage13_residual_components_instruction_verbatim.md`). The
commission permits lap 13 and the FROZEN stage-14 geometry only once an explicit candidate is proved to satisfy every
current-stage condition; that proof is `stage13_candidate_current_stage_conditions` (`Stage13ResidualTarget.lean`), and
this module is the commission's separate lookahead module. Stage 14 is used solely to decide the two lookahead conjuncts
of `StageAnchorFree` on the cells of the ORIGINAL stage-13 component of the candidate.

* Data: the field `blankStage14` (2 on `blankCore` and on `blankTwo12`, 1 on `blankOne12`, 0 at every other cell).
* Lap 13: `lapSymbols` takes `blankStage13` to `blankStage14` (1 + 1 = 2 on the core, the symbol kept elsewhere), by the
  visit counts of the complete frozen stage-13 traversal; hence `lapIter 14 blank = blankStage14`.
* The FROZEN stage-14 traversal: its itinerary at the indices 0–4 is the reviewed `blankEastTrace` followed by the axis
  edge; the closure, the first-return property and the reviewed `exists_lap_of_first_return` give the complete first
  directed period, of length 4; the visit count of EVERY cell is 1 on the reviewed `blankEast` and 0 elsewhere; so the
  cells of Γ₁₄ are the cells of `blankEast`.
* No attachment site at stage 14: a site needs visit count 1 and the exchange-site predicate; by the reviewed criterion
  `exchanged_iff` a singly passed exchanged cell carries an odd symbol, while the four cells of `blankEast` carry the even
  symbol 2. Hence no companion is attached by lap 14 and no cell is a stage-14 companion cell.
* The two lookahead conjuncts on the cells of the candidate's stage-13 component, `StageAnchorFree`, the target, the
  occurrence `BlankResidualOccurrence 13 stage13Candidate`, its existence, the complete answer at stage 13 (an occurrence
  exactly on the eight half-edges of `loopHalfEdges (0, 2)`) and, with the reviewed
  `blankResidualOccurrence_lower_bound_thirteen`, the first occurrence at the return 13.

`lapSymbols` is applied to the stage-13 field only. The stage-14 traversal is frozen geometry: no symbol of the stage-14
field is updated, and the exchange-site predicate is decided through the reviewed criterion, from the stage-14 visit
counts and parities, without forming any symbol after lap 14.
-/

namespace TurmiteLean.Parity
open Classical

/-- The explicit field of stage 14: 2 on `blankCore` and on `blankTwo12` (rotor `right`), 1 on `blankOne12` and 0 at
every other cell (rotor `left`). -/
def blankStage14 : SymbolField := fun x => if x ∈ blankCore then 2 else if x ∈ blankTwo12 then 2 else if x ∈ blankOne12 then 1 else 0

/-- Lap 13: `blankStage13` becomes `blankStage14` (1 + 1 = 2 on the core, the symbol kept elsewhere), by the visit
counts of the complete frozen stage-13 traversal. -/
theorem lapSymbols_blankStage13 : lapSymbols blankStage13 = blankStage14 := by
  funext x
  show blankStage13 x + increment (visitCount blankStage13 x) = blankStage14 x
  rw [visitCount_blankStage13 x]
  show (if x ∈ blankCore then (1 : Symbol) else if x ∈ blankTwo12 then 2 else if x ∈ blankOne12 then 1 else 0) +
      increment (if x ∈ blankCore then 1 else 0) =
    (if x ∈ blankCore then 2 else if x ∈ blankTwo12 then 2 else if x ∈ blankOne12 then 1 else 0)
  by_cases hc : x ∈ blankCore
  · rw [ite_eq_left hc, ite_eq_left hc, ite_eq_left hc]
    decide
  · rw [ite_eq_right hc, ite_eq_right hc, ite_eq_right hc]
    exact add_increment_zero _

/-- Stage 14 of the blank history is `blankStage14`. -/
theorem lapIter_fourteen_blank : lapIter 14 blank = blankStage14 :=
  (lapIter_succ' 13 blank).trans ((congrArg lapSymbols lapIter_thirteen_blank).trans lapSymbols_blankStage13)

/-- The FROZEN itinerary of `blankStage14` at the indices 0–4: the reviewed `blankEastTrace`, closed at the axis edge. -/
theorem itinerary_blankStage14_trace : (List.range 5).map (itinerary blankStage14) = blankEastTrace ++ [axisEdge] := by decide

/-- The frozen stage-14 traversal, the complete first directed period of the itinerary of `blankStage14`, has length
4. -/
theorem exists_lap_blankStage14 : ∃ lap : Lap blankStage14, lap.length = 4 :=
  exists_lap_of_first_return _ _ (by decide) (by decide) (by decide)

/-- The visit count of every cell in the frozen stage-14 traversal: 1 on `blankEast`, 0 at every other cell. -/
theorem visitCount_blankStage14 : ∀ x : Cell, visitCount blankStage14 x = if x ∈ blankEast then 1 else 0 := by
  intro x
  rw [visitCount_eq_count_of_first_return blankStage14 4 (blankEastTrace.map HalfEdge.cell)
    (by decide) (by decide) (by decide) (by decide) x]
  by_cases he : x ∈ blankEast
  · rw [ite_eq_left he]
    exact (by decide : ∀ y : Cell, y ∈ blankEast → (blankEastTrace.map HalfEdge.cell).count y = 1) x he
  · rw [ite_eq_right he]
    exact List.count_eq_zero_of_not_mem (fun h =>
      he ((by decide : ∀ y : Cell, y ∈ blankEastTrace.map HalfEdge.cell → y ∈ blankEast) x h))

/-- The cells of the stage-14 origin curve Γ₁₄, through either arc, are exactly the cells of `blankEast`. -/
theorem gammaCell_stage14_iff : ∀ x : Cell, GammaCell (lapIter 14 blank) x ↔ x ∈ blankEast := by
  intro x
  rw [lapIter_fourteen_blank, gammaCell_iff, visitCount_blankStage14 x]
  by_cases he : x ∈ blankEast
  · rw [ite_eq_left he]
    exact ⟨fun _ => he, fun _ => Nat.one_pos⟩
  · rw [ite_eq_right he]
    exact ⟨fun h => absurd h (Nat.lt_irrefl 0), fun h => absurd h he⟩

/-- **No attachment site at stage 14.** An attachment site has visit count 1, so it is a cell of `blankEast`, and it is
exchanged; by the reviewed criterion `exchanged_iff` a cell of count 1 is exchanged only if its stage-14 symbol is odd
(and a cell of count 2 does not occur), while every cell of `blankEast` carries the even symbol 2. -/
theorem stage14_no_attachment : ∀ (x : Cell) (u : Side), ¬ AttachedAt (lapIter 14 blank) x u := by
  intro x u h
  rw [lapIter_fourteen_blank] at h
  obtain ⟨hv, hex, _⟩ := h
  have he : x ∈ blankEast := by
    rw [visitCount_blankStage14 x] at hv
    by_cases he : x ∈ blankEast
    · exact he
    · rw [ite_eq_right he] at hv
      exact absurd hv (by decide)
  rcases (exchanged_iff blankStage14 x).mp hex with ⟨_, hp⟩ | h2
  · exact absurd hp ((by decide : ∀ y : Cell, y ∈ blankEast → parity (blankStage14 y) ≠ 1) x he)
  · rw [hv] at h2
    exact absurd h2 (by decide)

/-- **No stage-14 companion cell**: no half-edge lies on a companion attached by lap 14, since there is no attachment
site. -/
theorem stage14_no_companionCell : ∀ w : Cell, ¬ CompanionCell (lapIter 14 blank) w := by
  intro w h
  obtain ⟨_, x, u, ha, _⟩ := h
  exact stage14_no_attachment x u ha

/-- **The first lookahead conjunct** on the cells of the candidate's stage-13 component: none is a cell of the origin
curve of the field after lap 13 (Γ₁₄ passes the cells of `blankEast` only). -/
theorem stage13_candidate_off_next_gamma : ∀ (w : Cell) (s : Side), (tiling (lapIter 13 blank)).CurveConnected stage13Candidate ⟨w, s⟩ → ¬ GammaCell (lapSymbols (lapIter 13 blank)) w := by
  intro w s h
  have h14 : lapSymbols (lapIter 13 blank) = lapIter 14 blank := (lapIter_succ' 13 blank).symm
  rw [h14, gammaCell_stage14_iff w]
  exact (by decide : ∀ r : LatticeHalfEdge, r ∈ loopHalfEdges (0, 2) → r.cell ∉ blankEast) ⟨w, s⟩
    ((stage13_candidate_component ⟨w, s⟩).mp h)

/-- **The second lookahead conjunct** on the cells of the candidate's stage-13 component: none is a cell of a companion
attached by the lap of the field after lap 13 (there is none). -/
theorem stage13_candidate_no_next_companion : ∀ (w : Cell) (s : Side), (tiling (lapIter 13 blank)).CurveConnected stage13Candidate ⟨w, s⟩ → ¬ CompanionCell (lapSymbols (lapIter 13 blank)) w := by
  intro w _ _
  have h14 : lapSymbols (lapIter 13 blank) = lapIter 14 blank := (lapIter_succ' 13 blank).symm
  rw [h14]
  exact stage14_no_companionCell w

/-- **`StageAnchorFree` for the candidate at stage 13**: its four conjuncts on every cell of the component. -/
theorem stage13_candidate_stageAnchorFree : StageAnchorFree (lapIter 13 blank) (visitedIter 13 blank emptyVisited) stage13Candidate := by
  intro w s h
  exact ⟨stage13_candidate_visited w s h, stage13_candidate_off_gamma w s h, stage13_candidate_off_next_gamma w s h,
    stage13_candidate_no_next_companion w s h⟩

/-- **The all-odd, corner-free residual target holds for the candidate at stage 13.** -/
theorem stage13_candidate_residual : AllOddCornerFreeResidual (lapIter 13 blank) (visitedIter 13 blank emptyVisited) stage13Candidate :=
  ⟨stage13_candidate_stageAnchorFree, stage13_candidate_not_meetsLine, stage13_candidate_above, stage13_candidate_odd,
    stage13_candidate_no_corner⟩

/-- **A residual occurrence at the thirteenth return of the blank history**, at the explicit witness. -/
theorem blankResidualOccurrence_thirteen : BlankResidualOccurrence 13 stage13Candidate :=
  ⟨by decide, stage13_candidate_residual⟩

/-- **Verdict A**: a residual occurrence at the return 13 exists. -/
theorem exists_blankResidualOccurrence_thirteen : ∃ p : LatticeHalfEdge, BlankResidualOccurrence 13 p :=
  ⟨stage13Candidate, blankResidualOccurrence_thirteen⟩

/-- **The complete answer at stage 13**: the occurrences at the return 13 are exactly the eight half-edges of the
candidate loop -- forward by `stage13_residual_only_on_candidate_loop`, backward by transport along the component. -/
theorem blankResidualOccurrence_thirteen_iff : ∀ p : LatticeHalfEdge, BlankResidualOccurrence 13 p ↔ p ∈ loopHalfEdges (0, 2) := by
  intro p
  constructor
  · intro h
    exact stage13_residual_only_on_candidate_loop p h.2
  · intro hp
    exact ⟨by decide, allOddCornerFreeResidual_of_connected _ _ stage13Candidate p
      ((stage13_candidate_component p).mpr hp) stage13_candidate_residual⟩

/-- **The first occurrence is at the return 13**: an occurrence there, and none earlier by the reviewed
`blankResidualOccurrence_lower_bound_thirteen`. -/
theorem blankResidualOccurrence_first_at_thirteen : (∃ p : LatticeHalfEdge, BlankResidualOccurrence 13 p) ∧ ∀ (r : Nat) (p : LatticeHalfEdge), BlankResidualOccurrence r p → 13 ≤ r :=
  ⟨exists_blankResidualOccurrence_thirteen, blankResidualOccurrence_lower_bound_thirteen⟩

end TurmiteLean.Parity
