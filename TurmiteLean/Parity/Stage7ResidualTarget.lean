import TurmiteLean.Parity.BlankStage67
import TurmiteLean.Parity.Stage5ResidualTarget

/-!
# The all-odd, corner-free residual target at stage 7 of the blank history

The m6-stage7-residual-components milestone (`docs/m6_stage7_residual_components_instruction_verbatim.md`). With
σ₇ = `lapIter 7 blank` and V₇ = `visitedIter 7 blank emptyVisited` (both made explicit in `BlankStage67.lean`), the
commission's simple complete exclusion at stage 7:

* `stage7_odd_iff`: the odd cells of σ₇ are exactly the four cells of `blankCore`;
* `gammaCell_stage7_iff`: the cells of Γ₇ (the cells with SOME side on the origin component of the frozen stage-7
  tiling, through either arc) are exactly the core cells, by the reviewed `gammaCell_iff` and the visit counts of the
  complete frozen stage-7 traversal;
* `no_odd_cell_off_origin_curve_stage7`: hence every stage-7 odd cell is a cell of Γ₇;
* the verdict, through the reviewed `allOddCornerFreeResidual_own_cell` (for ANY field and visited set, the target at
  p makes p's OWN cell odd and not a cell of the current origin curve): `stage7_no_allOddCornerFreeResidual` and
  `no_blankResidualOccurrence_seven`, no half-edge satisfies the target at stage 7;
* `blankResidualOccurrence_lower_bound_nine` combines it with the reviewed `blankResidualOccurrence_lower_bound`
  (7 ≤ r): an occurrence at any return r has 9 ≤ r (r is odd).

The exclusion is cellwise and needs no population of components: every half-edge is a half-edge of its own component,
and a cell with one arc off Γ₇ is still a cell of Γ₇. Only clause (d) and the second conjunct of `StageAnchorFree` are
used, through the reviewed `allOddCornerFreeResidual_own_cell`. The other conjuncts and clauses, among them the two
lookahead conjuncts about the field after lap 7, are neither evaluated nor used.
-/

namespace TurmiteLean.Parity
open Classical

/-- The odd cells of the stage-7 field are exactly the core cells. -/
theorem stage7_odd_iff : ∀ x : Cell, parity (lapIter 7 blank x) = 1 ↔ x ∈ blankCore := by
  intro x
  rw [lapIter_seven_blank]
  show parity (if x ∈ blankCore then 1 else if x ∈ blankRing then 2 else 0) = 1 ↔ x ∈ blankCore
  by_cases hc : x ∈ blankCore
  · rw [ite_eq_left hc]
    exact ⟨fun _ => hc, fun _ => by decide⟩
  · rw [ite_eq_right hc]
    by_cases hr : x ∈ blankRing
    · rw [ite_eq_left hr]
      exact ⟨fun h => absurd h (by decide), fun h => absurd h hc⟩
    · rw [ite_eq_right hr]
      exact ⟨fun h => absurd h (by decide), fun h => absurd h hc⟩

/-- The cells of the stage-7 origin curve Γ₇, through either arc, are exactly the core cells. -/
theorem gammaCell_stage7_iff : ∀ x : Cell, GammaCell (lapIter 7 blank) x ↔ x ∈ blankCore := by
  intro x
  rw [lapIter_seven_blank, gammaCell_iff, visitCount_blankStage7 x]
  by_cases hc : x ∈ blankCore
  · rw [ite_eq_left hc]
    exact ⟨fun _ => hc, fun _ => Nat.one_pos⟩
  · rw [ite_eq_right hc]
    exact ⟨fun h => absurd h (Nat.lt_irrefl 0), fun h => absurd h hc⟩

/-- **The simple complete exclusion's geometric fact**: every odd cell of stage 7 is a cell of Γ₇. -/
theorem no_odd_cell_off_origin_curve_stage7 : ∀ w : Cell, parity (lapIter 7 blank w) = 1 → GammaCell (lapIter 7 blank) w := by
  intro w hw
  exact (gammaCell_stage7_iff w).mpr ((stage7_odd_iff w).mp hw)

/-- **Verdict B at stage 7**: no half-edge satisfies the all-odd, corner-free residual target. By the reviewed
`allOddCornerFreeResidual_own_cell` the target would make p's own cell odd and off Γ₇. -/
theorem stage7_no_allOddCornerFreeResidual : ∀ p : LatticeHalfEdge, ¬ AllOddCornerFreeResidual (lapIter 7 blank) (visitedIter 7 blank emptyVisited) p := by
  intro p h
  obtain ⟨hodd, hoff⟩ := allOddCornerFreeResidual_own_cell _ _ p h
  exact hoff (no_odd_cell_off_origin_curve_stage7 p.cell hodd)

/-- **No residual occurrence at the seventh return of the blank history.** -/
theorem no_blankResidualOccurrence_seven : ∀ p : LatticeHalfEdge, ¬ BlankResidualOccurrence 7 p := by
  intro p h
  obtain ⟨_, hres⟩ := h
  exact stage7_no_allOddCornerFreeResidual p hres

/-- **A symbolic lower bound**: the reviewed lower bound 7 ≤ r and the exclusion at the return 7 give 9 ≤ r for an
occurrence at the return r (r is odd). Nothing beyond stage 7 is evaluated for it. -/
theorem blankResidualOccurrence_lower_bound_nine : ∀ (r : Nat) (p : LatticeHalfEdge), BlankResidualOccurrence r p → 9 ≤ r := by
  intro r p h
  have h7 : 7 ≤ r := blankResidualOccurrence_lower_bound r p h
  rcases Nat.lt_or_ge r 9 with hlt | hge
  · have hodd : r % 2 = 1 := by
      obtain ⟨h1, _⟩ := h
      exact h1
    have hr : r = 7 := (by decide : ∀ m : Nat, m < 9 → 7 ≤ m → m % 2 = 1 → m = 7) r hlt h7 hodd
    subst hr
    exact absurd h (no_blankResidualOccurrence_seven p)
  · exact hge

end TurmiteLean.Parity
