import TurmiteLean.Parity.BlankStage89
import TurmiteLean.Parity.Stage7ResidualTarget

/-!
# The all-odd, corner-free residual target at stage 9 of the blank history

The m6-stage9-residual-components milestone (`docs/m6_stage9_residual_components_instruction_verbatim.md`). With
σ₉ = `lapIter 9 blank` and V₉ = `visitedIter 9 blank emptyVisited` (both made explicit in `BlankStage89.lean`), the
commission's simple complete exclusion at stage 9:

* `stage9_odd_iff`: the odd cells of σ₉ are exactly the four cells of `blankEast`;
* `gammaCell_stage9_iff`: the cells of Γ₉ (the cells with SOME side on the origin component of the frozen stage-9
  tiling, through either arc) are exactly the cells of `blankEast`, by the reviewed `gammaCell_iff` and the visit counts
  of the complete frozen stage-9 traversal;
* `no_odd_cell_off_origin_curve_stage9`: hence every stage-9 odd cell is a cell of Γ₉;
* the verdict, through the reviewed `allOddCornerFreeResidual_own_cell` (for ANY field and visited set, the target at
  p makes p's OWN cell odd and not a cell of the current origin curve): `stage9_no_allOddCornerFreeResidual` and
  `no_blankResidualOccurrence_nine`, no half-edge satisfies the target at stage 9;
* `blankResidualOccurrence_lower_bound_eleven` combines it with the reviewed `blankResidualOccurrence_lower_bound_nine`
  (9 ≤ r): an occurrence at any return r has 11 ≤ r (r is odd).

The exclusion is cellwise and needs no population of components: every half-edge is a half-edge of its own component,
and a cell with one arc off Γ₉ is still a cell of Γ₉. Only clause (d) and the second conjunct of `StageAnchorFree` are
used, through the reviewed `allOddCornerFreeResidual_own_cell`. The other conjuncts and clauses, among them the two
lookahead conjuncts about the field after lap 9, are neither evaluated nor used.
-/

namespace TurmiteLean.Parity
open Classical

/-- The odd cells of the stage-9 field are exactly the cells of `blankEast`. -/
theorem stage9_odd_iff : ∀ x : Cell, parity (lapIter 9 blank x) = 1 ↔ x ∈ blankEast := by
  intro x
  rw [lapIter_nine_blank]
  show parity (if x ∈ blankEast then 3 else if x ∈ blankCore then 2 else if x ∈ blankRing then 2 else 0) = 1 ↔
    x ∈ blankEast
  by_cases he : x ∈ blankEast
  · rw [ite_eq_left he]
    exact ⟨fun _ => he, fun _ => by decide⟩
  · rw [ite_eq_right he]
    by_cases hc : x ∈ blankCore
    · rw [ite_eq_left hc]
      exact ⟨fun h => absurd h (by decide), fun h => absurd h he⟩
    · rw [ite_eq_right hc]
      by_cases hr : x ∈ blankRing
      · rw [ite_eq_left hr]
        exact ⟨fun h => absurd h (by decide), fun h => absurd h he⟩
      · rw [ite_eq_right hr]
        exact ⟨fun h => absurd h (by decide), fun h => absurd h he⟩

/-- The cells of the stage-9 origin curve Γ₉, through either arc, are exactly the cells of `blankEast`. -/
theorem gammaCell_stage9_iff : ∀ x : Cell, GammaCell (lapIter 9 blank) x ↔ x ∈ blankEast := by
  intro x
  rw [lapIter_nine_blank, gammaCell_iff, visitCount_blankStage9 x]
  by_cases he : x ∈ blankEast
  · rw [ite_eq_left he]
    exact ⟨fun _ => he, fun _ => Nat.one_pos⟩
  · rw [ite_eq_right he]
    exact ⟨fun h => absurd h (Nat.lt_irrefl 0), fun h => absurd h he⟩

/-- **The simple complete exclusion's geometric fact**: every odd cell of stage 9 is a cell of Γ₉. -/
theorem no_odd_cell_off_origin_curve_stage9 : ∀ w : Cell, parity (lapIter 9 blank w) = 1 → GammaCell (lapIter 9 blank) w := by
  intro w hw
  exact (gammaCell_stage9_iff w).mpr ((stage9_odd_iff w).mp hw)

/-- **Verdict B at stage 9**: no half-edge satisfies the all-odd, corner-free residual target. By the reviewed
`allOddCornerFreeResidual_own_cell` the target would make p's own cell odd and off Γ₉. -/
theorem stage9_no_allOddCornerFreeResidual : ∀ p : LatticeHalfEdge, ¬ AllOddCornerFreeResidual (lapIter 9 blank) (visitedIter 9 blank emptyVisited) p := by
  intro p h
  obtain ⟨hodd, hoff⟩ := allOddCornerFreeResidual_own_cell _ _ p h
  exact hoff (no_odd_cell_off_origin_curve_stage9 p.cell hodd)

/-- **No residual occurrence at the ninth return of the blank history.** -/
theorem no_blankResidualOccurrence_nine : ∀ p : LatticeHalfEdge, ¬ BlankResidualOccurrence 9 p := by
  intro p h
  obtain ⟨_, hres⟩ := h
  exact stage9_no_allOddCornerFreeResidual p hres

/-- **A symbolic lower bound**: the reviewed lower bound 9 ≤ r and the exclusion at the return 9 give 11 ≤ r for an
occurrence at the return r (r is odd). Nothing beyond stage 9 is evaluated for it. -/
theorem blankResidualOccurrence_lower_bound_eleven : ∀ (r : Nat) (p : LatticeHalfEdge), BlankResidualOccurrence r p → 11 ≤ r := by
  intro r p h
  have h9 : 9 ≤ r := blankResidualOccurrence_lower_bound_nine r p h
  rcases Nat.lt_or_ge r 11 with hlt | hge
  · have hodd : r % 2 = 1 := by
      obtain ⟨h1, _⟩ := h
      exact h1
    have hr : r = 9 := (by decide : ∀ m : Nat, m < 11 → 9 ≤ m → m % 2 = 1 → m = 9) r hlt h9 hodd
    subst hr
    exact absurd h (no_blankResidualOccurrence_nine p)
  · exact hge

end TurmiteLean.Parity
