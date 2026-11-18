import TurmiteLean.Parity.Stage3Components
import TurmiteLean.Parity.ComponentToggle

/-!
# The all-odd, corner-free residual target at stage 3 of the blank history

The m6-stage3-residual-components milestone (`docs/m6_stage3_residual_components_instruction_verbatim.md`).

* The target, with the repository's predicates: `AllOddCornerFreeResidual σ V p` is the conjunction of the
  commission's clauses (a)–(e) — `StageAnchorFree σ V p`; `¬ MeetsLine (tiling σ) p`; every half-edge of the component
  `AboveLine`; every cell carrying a half-edge of the component of parity 1; no such cell an `IsCornerCell` of V.
  `BlankResidualOccurrence r p` adds that r is odd and takes σ, V at stage r of the blank history.
* Completeness of the candidate population: `stage3_candidate_population` — every half-edge whose own cell is odd and
  off Γ₃ lies on one of the twelve candidate components (the reviewed `stage3_witness_iff` puts the cell in the ring,
  `stage3_ring_sides_covered` covers its side); `stage3_target_population` — so does every half-edge satisfying the
  target, through clause (d) and the SECOND conjunct of `StageAnchorFree` at p's own cell.
* The verdict at stage 3, by all-oddness: `stage3_every_component_has_even_cell` and `stage3_not_allOdd` — for EVERY
  half-edge p the stage-3 component of p has a cell whose symbol is even; hence `stage3_no_allOddCornerFreeResidual`,
  `stage3_no_occurrence_clauses` (the five clauses written out) and `no_blankResidualOccurrence_three`.
  Independently, `stage3_candidates_not_stageAnchorFree`: every candidate fails a STAGE-3 conjunct of
  `StageAnchorFree` (the inner loops through Γ₃, the outer loops through an unvisited cell).
* Beyond the commission's list: `no_blankResidualOccurrence_one` (no occurrence at the odd return 1 either).

Only the first two conjuncts of `StageAnchorFree` (visited; off the current origin curve) are used anywhere; its two
lookahead conjuncts, about the field after the next lap, are neither evaluated nor used.
-/

namespace TurmiteLean.Parity
open Classical

/-- **The all-odd, corner-free residual target** for a field `σ`, a visited set `V` and a half-edge `p`: the
commission's clauses (a)–(e) with the repository's predicates. -/
def AllOddCornerFreeResidual (σ : SymbolField) (V : Cell → Bool) (p : LatticeHalfEdge) : Prop :=
  StageAnchorFree σ V p ∧
  ¬ MeetsLine (tiling σ) p ∧
  (∀ q : LatticeHalfEdge, (tiling σ).CurveConnected p q → AboveLine q) ∧
  (∀ (w : Cell) (s : Side), (tiling σ).CurveConnected p ⟨w, s⟩ → parity (σ w) = 1) ∧
  (∀ (w : Cell) (s : Side), (tiling σ).CurveConnected p ⟨w, s⟩ → ¬ IsCornerCell V w)

/-- **The residual occurrence at the return r of the blank history**: r is odd and the target holds at stage r. -/
def BlankResidualOccurrence (r : Nat) (p : LatticeHalfEdge) : Prop :=
  r % 2 = 1 ∧ AllOddCornerFreeResidual (lapIter r blank) (visitedIter r blank emptyVisited) p

/-- **The candidate population**: a half-edge whose own cell is odd and off Γ₃ lies on a candidate component. -/
theorem stage3_candidate_population : ∀ p : LatticeHalfEdge, parity (lapIter 3 blank p.cell) = 1 → ¬ GammaCell (lapIter 3 blank) p.cell → ∃ c : Cell, c ∈ stage3Anchors ∧ (tiling (lapIter 3 blank)).CurveConnected ⟨c, Side.south⟩ p := by
  intro p hodd hoff
  have hr : p.cell ∈ blankRing := (stage3_witness_iff p.cell).mp ⟨hodd, hoff⟩
  obtain ⟨c, hc, hconn⟩ := stage3_ring_sides_covered p.cell hr p.side
  exact ⟨c, hc, hconn⟩

/-- **Every half-edge satisfying the stage-3 target lies on a candidate component** (clause (d) and the second
conjunct of `StageAnchorFree`, both at p's own cell). -/
theorem stage3_target_population : ∀ p : LatticeHalfEdge, AllOddCornerFreeResidual (lapIter 3 blank) (visitedIter 3 blank emptyVisited) p → ∃ c : Cell, c ∈ stage3Anchors ∧ (tiling (lapIter 3 blank)).CurveConnected ⟨c, Side.south⟩ p := by
  intro p h
  obtain ⟨hK, _, _, hodd, _⟩ := h
  exact stage3_candidate_population p (hodd p.cell p.side (.refl _)) (hK p.cell p.side (.refl _)).2.1

/-- **Every stage-3 component has an even cell**: p's own cell if it is not a ring cell, otherwise the listed even
cell of the candidate component through p. -/
theorem stage3_every_component_has_even_cell : ∀ p : LatticeHalfEdge, ∃ (w : Cell) (s : Side), (tiling (lapIter 3 blank)).CurveConnected p ⟨w, s⟩ ∧ parity (lapIter 3 blank w) = 0 := by
  intro p
  by_cases hr : p.cell ∈ blankRing
  · obtain ⟨c, hc, hconn⟩ := stage3_ring_sides_covered p.cell hr p.side
    have hc' : c ∈ stage3EvenCells.map Prod.fst := by
      rw [stage3_evenCells_anchors]
      exact hc
    obtain ⟨pr, hpr, hfst⟩ := List.mem_map.mp hc'
    subst hfst
    obtain ⟨hcell, hpar⟩ := stage3_component_even_cell pr hpr
    obtain ⟨s, hs⟩ := (stage3_component_cells pr.1 hc pr.2).mpr hcell
    exact ⟨pr.2, s, (tiling (lapIter 3 blank)).curveGraph.connected_trans
      ((tiling (lapIter 3 blank)).curveGraph.connected_symm hconn) hs, hpar⟩
  · refine ⟨p.cell, p.side, .refl _, ?_⟩
    rcases parity_cases (parity (lapIter 3 blank p.cell)) with h | h
    · exact h
    · exact absurd ((stage3_odd_iff p.cell).mp h) hr

/-- **No stage-3 component is all-odd.** -/
theorem stage3_not_allOdd : ∀ p : LatticeHalfEdge, ¬ (∀ (w : Cell) (s : Side), (tiling (lapIter 3 blank)).CurveConnected p ⟨w, s⟩ → parity (lapIter 3 blank w) = 1) := by
  intro p h
  obtain ⟨w, s, hc, h0⟩ := stage3_every_component_has_even_cell p
  exact absurd (h0.symm.trans (h w s hc)) (by decide)

/-- **Every candidate fails a stage-3 conjunct of `StageAnchorFree`**: an inner loop through its cell of Γ₃ (second
conjunct), an outer loop through its unvisited cell (first conjunct). -/
theorem stage3_candidates_not_stageAnchorFree : ∀ c : Cell, c ∈ stage3Anchors → ¬ StageAnchorFree (lapIter 3 blank) (visitedIter 3 blank emptyVisited) ⟨c, Side.south⟩ := by
  intro c hc hK
  have hc' : c ∈ stage3EvenCells.map Prod.fst := by
    rw [stage3_evenCells_anchors]
    exact hc
  obtain ⟨pr, hpr, hfst⟩ := List.mem_map.mp hc'
  subst hfst
  obtain ⟨hcell, _⟩ := stage3_component_even_cell pr hpr
  obtain ⟨s, hs⟩ := (stage3_component_cells pr.1 hc pr.2).mpr hcell
  have hio : pr.1 ∈ stage3InnerAnchors ++ stage3OuterAnchors := hc
  rcases List.mem_append.mp hio with hin | hout
  · exact (hK pr.2 s hs).2.1 (stage3_inner_gamma_cell pr hpr hin)
  · exact Bool.false_ne_true ((stage3_outer_unvisited_cell pr hpr hout).symm.trans (hK pr.2 s hs).1)

/-- **Verdict B at stage 3**: no half-edge satisfies the all-odd, corner-free residual target. -/
theorem stage3_no_allOddCornerFreeResidual : ∀ p : LatticeHalfEdge, ¬ AllOddCornerFreeResidual (lapIter 3 blank) (visitedIter 3 blank emptyVisited) p := by
  intro p h
  obtain ⟨_, _, _, hodd, _⟩ := h
  exact stage3_not_allOdd p hodd

/-- The same, with the five clauses written out. -/
theorem stage3_no_occurrence_clauses : ∀ p : LatticeHalfEdge, ¬ (StageAnchorFree (lapIter 3 blank) (visitedIter 3 blank emptyVisited) p ∧ ¬ MeetsLine (tiling (lapIter 3 blank)) p ∧ (∀ q : LatticeHalfEdge, (tiling (lapIter 3 blank)).CurveConnected p q → AboveLine q) ∧ (∀ (w : Cell) (s : Side), (tiling (lapIter 3 blank)).CurveConnected p ⟨w, s⟩ → parity (lapIter 3 blank w) = 1) ∧ (∀ (w : Cell) (s : Side), (tiling (lapIter 3 blank)).CurveConnected p ⟨w, s⟩ → ¬ IsCornerCell (visitedIter 3 blank emptyVisited) w)) := by
  intro p h
  exact stage3_no_allOddCornerFreeResidual p h

/-- **No residual occurrence at the third return of the blank history.** -/
theorem no_blankResidualOccurrence_three : ∀ p : LatticeHalfEdge, ¬ BlankResidualOccurrence 3 p := by
  intro p h
  obtain ⟨_, hres⟩ := h
  exact stage3_no_allOddCornerFreeResidual p hres

/-- No residual occurrence at the first return either: an odd stage-1 cell is a core cell, on the stage-1 origin
curve, so clause (d) and the second conjunct of `StageAnchorFree` at p's own cell are incompatible. -/
theorem no_blankResidualOccurrence_one : ∀ p : LatticeHalfEdge, ¬ BlankResidualOccurrence 1 p := by
  intro p h
  obtain ⟨_, hK, _, _, hodd, _⟩ := h
  have h1 : parity (lapIter 1 blank p.cell) = 1 := hodd p.cell p.side (.refl _)
  have hoff : ¬ GammaCell (lapIter 1 blank) p.cell := (hK p.cell p.side (.refl _)).2.1
  rw [lapIter_one_blank] at h1 hoff
  have hcore : p.cell ∈ blankCore := by
    by_cases hc : p.cell ∈ blankCore
    · exact hc
    · have h0 : blankStage1 p.cell = 0 := ite_eq_right hc
      rw [h0] at h1
      exact absurd h1 (by decide)
  apply hoff
  rw [gammaCell_iff, visitCount_blankStage1, ite_eq_left hcore]
  exact Nat.one_pos

end TurmiteLean.Parity
