import TurmiteLean.Parity.BlankStage45
import TurmiteLean.Parity.Stage3ResidualTarget

/-!
# The all-odd, corner-free residual target at stage 5 of the blank history

The m6-stage5-residual-components milestone (`docs/m6_stage5_residual_components_instruction_verbatim.md`). With
σ₅ = `lapIter 5 blank` and V₅ = `visitedIter 5 blank emptyVisited` (both made explicit in `BlankStage45.lean`), the
commission's simple complete exclusion at stage 5:

* `stage5_odd_iff`: the odd cells of σ₅ are exactly the twelve cells of `blankRing`;
* `gammaCell_stage5_iff`: the cells of Γ₅ (the cells with SOME side on the origin component of the frozen stage-5
  tiling, through either arc) are exactly the core and the ring, by the reviewed `gammaCell_iff` and the visit counts
  of the complete frozen stage-5 traversal;
* `no_odd_cell_off_origin_curve_stage5`: hence every stage-5 odd cell is a cell of Γ₅;
* `allOddCornerFreeResidual_own_cell`, for ANY field and visited set: the target at p makes p's OWN cell odd (clause
  (d) at p itself) and not a cell of the current origin curve (the second conjunct of `StageAnchorFree` at p itself);
* the verdict: `stage5_no_allOddCornerFreeResidual` and `no_blankResidualOccurrence_five`, no half-edge satisfies the
  target at stage 5; `blankResidualOccurrence_lower_bound` combines it with the reviewed exclusions at the returns 1
  and 3: an occurrence at any return r has 7 ≤ r.

The exclusion is cellwise and needs no population of components: every half-edge is a half-edge of its own component,
and a cell with one arc off Γ₅ is still a cell of Γ₅. Only clause (d) and the second conjunct of `StageAnchorFree` are
used. The other conjuncts and clauses, among them the two lookahead conjuncts about the field after lap 5, are neither
evaluated nor used.
-/

namespace TurmiteLean.Parity
open Classical

/-- The odd cells of the stage-5 field are exactly the ring cells. -/
theorem stage5_odd_iff : ∀ x : Cell, parity (lapIter 5 blank x) = 1 ↔ x ∈ blankRing := by
  intro x
  rw [lapIter_five_blank]
  show parity (if x ∈ blankCore then 2 else if x ∈ blankRing then 1 else 0) = 1 ↔ x ∈ blankRing
  by_cases hc : x ∈ blankCore
  · have hr : ¬ x ∈ blankRing := (by decide : ∀ y : Cell, y ∈ blankCore → ¬ y ∈ blankRing) x hc
    rw [ite_eq_left hc]
    exact ⟨fun h => absurd h (by decide), fun h => absurd h hr⟩
  · rw [ite_eq_right hc]
    by_cases hr : x ∈ blankRing
    · rw [ite_eq_left hr]
      exact ⟨fun _ => hr, fun _ => by decide⟩
    · rw [ite_eq_right hr]
      exact ⟨fun h => absurd h (by decide), fun h => absurd h hr⟩

/-- The cells of the stage-5 origin curve Γ₅, through either arc, are exactly the core and the ring. -/
theorem gammaCell_stage5_iff : ∀ x : Cell, GammaCell (lapIter 5 blank) x ↔ x ∈ blankCore ∨ x ∈ blankRing := by
  intro x
  rw [lapIter_five_blank, gammaCell_iff, visitCount_blankStage5 x]
  by_cases hc : x ∈ blankCore
  · rw [ite_eq_left hc]
    exact ⟨fun _ => Or.inl hc, fun _ => by decide⟩
  · rw [ite_eq_right hc]
    by_cases hr : x ∈ blankRing
    · rw [ite_eq_left hr]
      exact ⟨fun _ => Or.inr hr, fun _ => Nat.one_pos⟩
    · rw [ite_eq_right hr]
      exact ⟨fun h => absurd h (Nat.lt_irrefl 0), fun h => h.elim (fun h' => absurd h' hc) (fun h' => absurd h' hr)⟩

/-- **The simple complete exclusion's geometric fact**: every odd cell of stage 5 is a cell of Γ₅. -/
theorem no_odd_cell_off_origin_curve_stage5 : ∀ w : Cell, parity (lapIter 5 blank w) = 1 → GammaCell (lapIter 5 blank) w := by
  intro w hw
  exact (gammaCell_stage5_iff w).mpr (Or.inr ((stage5_odd_iff w).mp hw))

/-- **The target at p constrains p's own cell**, for any field and visited set: clause (d) at p itself makes it odd,
and the second conjunct of `StageAnchorFree` at p itself puts it off the current origin curve. -/
theorem allOddCornerFreeResidual_own_cell : ∀ (σ : SymbolField) (V : Cell → Bool) (p : LatticeHalfEdge), AllOddCornerFreeResidual σ V p → parity (σ p.cell) = 1 ∧ ¬ GammaCell σ p.cell := by
  intro σ _ p h
  obtain ⟨hK, _, _, hodd, _⟩ := h
  exact ⟨hodd p.cell p.side (.refl _), (hK p.cell p.side (.refl _)).2.1⟩

/-- **Verdict B at stage 5**: no half-edge satisfies the all-odd, corner-free residual target. -/
theorem stage5_no_allOddCornerFreeResidual : ∀ p : LatticeHalfEdge, ¬ AllOddCornerFreeResidual (lapIter 5 blank) (visitedIter 5 blank emptyVisited) p := by
  intro p h
  obtain ⟨hodd, hoff⟩ := allOddCornerFreeResidual_own_cell _ _ p h
  exact hoff (no_odd_cell_off_origin_curve_stage5 p.cell hodd)

/-- **No residual occurrence at the fifth return of the blank history.** -/
theorem no_blankResidualOccurrence_five : ∀ p : LatticeHalfEdge, ¬ BlankResidualOccurrence 5 p := by
  intro p h
  obtain ⟨_, hres⟩ := h
  exact stage5_no_allOddCornerFreeResidual p hres

/-- **A symbolic lower bound**: with the reviewed exclusions at the returns 1 and 3 and the exclusion at the return 5,
an occurrence at the return r has 7 ≤ r (r is odd). Nothing beyond stage 5 is evaluated for it. -/
theorem blankResidualOccurrence_lower_bound : ∀ (r : Nat) (p : LatticeHalfEdge), BlankResidualOccurrence r p → 7 ≤ r := by
  intro r p h
  rcases Nat.lt_or_ge r 7 with hlt | hge
  · have hodd : r % 2 = 1 := by
      obtain ⟨h1, _⟩ := h
      exact h1
    have hr : r = 1 ∨ r = 3 ∨ r = 5 :=
      (by decide : ∀ m : Nat, m < 7 → m % 2 = 1 → m = 1 ∨ m = 3 ∨ m = 5) r hlt hodd
    rcases hr with rfl | rfl | rfl
    · exact absurd h (no_blankResidualOccurrence_one p)
    · exact absurd h (no_blankResidualOccurrence_three p)
    · exact absurd h (no_blankResidualOccurrence_five p)
  · exact hge

end TurmiteLean.Parity
