import TurmiteLean.Parity.BlankStage1011
import TurmiteLean.Parity.Stage9ResidualTarget

/-!
# The all-odd, corner-free residual target at stage 11 of the blank history

The m6-stage11-residual-components milestone (`docs/m6_stage11_residual_components_instruction_verbatim.md`). With
σ₁₁ = `lapIter 11 blank` and V₁₁ = `visitedIter 11 blank emptyVisited` (both made explicit in `BlankStage1011.lean`):

* `stage11_odd_iff`: the odd cells of σ₁₁ are the cells of `blankThree11` and of `blankOne11`;
* `gammaCell_stage11_iff`: the cells of Γ₁₁ (the cells with SOME side on the origin component of the frozen stage-11
  tiling, through either arc) are the cells of the stage-11 period, by the reviewed `gammaCell_iff` and the visit counts
  of the complete frozen stage-11 traversal;
* `stage11_odd_off_iff`: the odd cells off Γ₁₁ are exactly the sixteen cells of `blankOff11`; so the commission's
  shortcut (every odd cell a cell of the current origin curve) does not hold at stage 11, and the reviewed own-cell lemma
  alone does not decide the stage;
* the candidate presentation: by the reviewed `allOddCornerFreeResidual_own_cell` a half-edge satisfying the target has
  its OWN cell odd and off Γ₁₁, hence one of the sixteen cells; every side of each of them gives a candidate (64
  half-edges), each treated by itself;
* the obstruction: `stage11Nearby p` lists three half-edges of the frozen stage-11 tiling at one to three steps of its
  curve graph from p, and `stage11Nearby_connected` puts each of them on the component of p, for EVERY p; for each
  candidate one of them lies at a cell of even stage-11 symbol (`stage11Nearby_even`, a closed fact per side); so the
  component of every candidate has an even cell (`stage11_component_has_even_cell`), against clause (d) of the target;
* the verdict: `stage11_no_allOddCornerFreeResidual` and `no_blankResidualOccurrence_eleven`;
* `blankResidualOccurrence_lower_bound_thirteen` combines it with the reviewed
  `blankResidualOccurrence_lower_bound_eleven` (11 ≤ r): an occurrence at any return r has 13 ≤ r (r is odd).

Of a hypothesis of the target's type only clause (d) is taken here, at an even cell of the component; the reviewed
own-cell lemma takes clause (d) and the second conjunct of `StageAnchorFree` at p's own cell. The other conjuncts and
clauses, among them the two lookahead conjuncts about the field after lap 11, are not used.
-/

namespace TurmiteLean.Parity
open Classical

/-- The sixteen odd cells of the stage-11 field that are not cells of Γ₁₁ (`stage11_odd_off_iff`). -/
def blankOff11 : List Cell := [(-3, -3), (-3, -2), (-3, 1), (-3, 2), (-2, -3), (-2, 2), (-1, -3), (-1, 2), (0, -3), (0, 2), (1, -3), (1, 2), (2, -3), (2, -2), (2, 1), (2, 2)]

/-- Three half-edges near p in the frozen stage-11 tiling: the half-edge across p's own side; the half-edge across the
side that the tile of p's cell pairs with p's side; and, from the half-edge across p's side, the half-edge across the
side that the tile of its cell pairs with its side. Each is curve-connected to p (`stage11Nearby_connected`). -/
def stage11Nearby : LatticeHalfEdge → List LatticeHalfEdge := fun p => [cross p, cross ((tiling blankStage11).internal p), cross ((tiling blankStage11).internal (cross p))]

/-- The odd cells of the stage-11 field are exactly the cells of `blankThree11` and of `blankOne11`. -/
theorem stage11_odd_iff : ∀ x : Cell, parity (lapIter 11 blank x) = 1 ↔ x ∈ blankThree11 ∨ x ∈ blankOne11 := by
  intro x
  rw [lapIter_eleven_blank]
  show parity (if x ∈ blankThree11 then 3 else if x ∈ blankTwo11 then 2 else if x ∈ blankOne11 then 1 else 0) = 1 ↔
    x ∈ blankThree11 ∨ x ∈ blankOne11
  by_cases h3 : x ∈ blankThree11
  · rw [ite_eq_left h3]
    exact ⟨fun _ => Or.inl h3, fun _ => by decide⟩
  · rw [ite_eq_right h3]
    by_cases h2 : x ∈ blankTwo11
    · rw [ite_eq_left h2]
      have h1 : x ∉ blankOne11 := (by decide : ∀ y : Cell, y ∈ blankTwo11 → y ∉ blankOne11) x h2
      exact ⟨fun h => absurd h (by decide), fun h => h.elim (fun h' => absurd h' h3) (fun h' => absurd h' h1)⟩
    · rw [ite_eq_right h2]
      by_cases h1 : x ∈ blankOne11
      · rw [ite_eq_left h1]
        exact ⟨fun _ => Or.inr h1, fun _ => by decide⟩
      · rw [ite_eq_right h1]
        exact ⟨fun h => absurd h (by decide), fun h => h.elim (fun h' => absurd h' h3) (fun h' => absurd h' h1)⟩

/-- The cells of the stage-11 origin curve Γ₁₁, through either arc, are exactly the cells of the stage-11 period. -/
theorem gammaCell_stage11_iff : ∀ x : Cell, GammaCell (lapIter 11 blank) x ↔ x ∈ blankStage11Trace.map HalfEdge.cell := by
  intro x
  rw [lapIter_eleven_blank, gammaCell_iff, visitCount_blankStage11 x]
  exact List.count_pos_iff

/-- **The odd cells off the origin curve at stage 11**: the odd cells of the stage-11 field that are not cells of Γ₁₁
are exactly the sixteen cells of `blankOff11`. -/
theorem stage11_odd_off_iff : ∀ x : Cell, (parity (lapIter 11 blank x) = 1 ∧ ¬ GammaCell (lapIter 11 blank) x) ↔ x ∈ blankOff11 := by
  intro x
  rw [stage11_odd_iff x, gammaCell_stage11_iff x]
  constructor
  · intro h
    obtain ⟨hodd, hoff⟩ := h
    rcases hodd with h3 | h1
    · rcases (by decide : ∀ y : Cell, y ∈ blankThree11 →
          y ∈ blankStage11Trace.map HalfEdge.cell ∨ y ∈ blankOff11) x h3 with hg | ho
      · exact absurd hg hoff
      · exact ho
    · rcases (by decide : ∀ y : Cell, y ∈ blankOne11 →
          y ∈ blankStage11Trace.map HalfEdge.cell ∨ y ∈ blankOff11) x h1 with hg | ho
      · exact absurd hg hoff
      · exact ho
  · intro ho
    exact (by decide : ∀ y : Cell, y ∈ blankOff11 →
      (y ∈ blankThree11 ∨ y ∈ blankOne11) ∧ ¬ y ∈ blankStage11Trace.map HalfEdge.cell) x ho

/-- **The nearby half-edges lie on p's component**, for EVERY half-edge p: one external step; one internal and one
external step; one external, one internal and one external step of the curve graph of the frozen stage-11 tiling. -/
theorem stage11Nearby_connected : ∀ (p q : LatticeHalfEdge), q ∈ stage11Nearby p → (tiling (lapIter 11 blank)).CurveConnected p q := by
  intro p q hq
  rw [lapIter_eleven_blank]
  have h0 : (tiling blankStage11).CurveConnected p (cross p) :=
    (AlternatingGraph.Connected.refl (G := (tiling blankStage11).curveGraph) p).segment
  have h1 : (tiling blankStage11).CurveConnected p (cross ((tiling blankStage11).internal p)) :=
    ((AlternatingGraph.Connected.refl (G := (tiling blankStage11).curveGraph) p).repairing).segment
  have h2 : (tiling blankStage11).CurveConnected p (cross ((tiling blankStage11).internal (cross p))) :=
    (((AlternatingGraph.Connected.refl (G := (tiling blankStage11).curveGraph) p).segment).repairing).segment
  have hq' : q ∈ [cross p, cross ((tiling blankStage11).internal p),
      cross ((tiling blankStage11).internal (cross p))] := hq
  rcases List.mem_cons.mp hq' with hq0 | hq0
  · rw [hq0]
    exact h0
  · rcases List.mem_cons.mp hq0 with hq1 | hq1
    · rw [hq1]
      exact h1
    · rw [List.mem_singleton.mp hq1]
      exact h2

/-- **An even cell next to every candidate**: for each of the sixteen cells of `blankOff11` and each side, one of the
three nearby half-edges lies at a cell of even stage-11 symbol (a closed fact over the list, per side). -/
theorem stage11Nearby_even : ∀ (w : Cell) (s : Side), w ∈ blankOff11 → ∃ q : LatticeHalfEdge, q ∈ stage11Nearby ⟨w, s⟩ ∧ parity (lapIter 11 blank q.cell) = 0 := by
  intro w s hw
  rw [lapIter_eleven_blank]
  cases s
  · exact (by decide : ∀ y : Cell, y ∈ blankOff11 → ∃ q : LatticeHalfEdge, q ∈ stage11Nearby ⟨y, Side.north⟩ ∧
      parity (blankStage11 q.cell) = 0) w hw
  · exact (by decide : ∀ y : Cell, y ∈ blankOff11 → ∃ q : LatticeHalfEdge, q ∈ stage11Nearby ⟨y, Side.east⟩ ∧
      parity (blankStage11 q.cell) = 0) w hw
  · exact (by decide : ∀ y : Cell, y ∈ blankOff11 → ∃ q : LatticeHalfEdge, q ∈ stage11Nearby ⟨y, Side.south⟩ ∧
      parity (blankStage11 q.cell) = 0) w hw
  · exact (by decide : ∀ y : Cell, y ∈ blankOff11 → ∃ q : LatticeHalfEdge, q ∈ stage11Nearby ⟨y, Side.west⟩ ∧
      parity (blankStage11 q.cell) = 0) w hw

/-- **Every candidate component has an even cell**: a half-edge whose own cell is odd and off Γ₁₁ is curve-connected, in
the frozen stage-11 tiling, to a half-edge at a cell of even stage-11 symbol. -/
theorem stage11_component_has_even_cell : ∀ p : LatticeHalfEdge, parity (lapIter 11 blank p.cell) = 1 → ¬ GammaCell (lapIter 11 blank) p.cell → ∃ (w : Cell) (s : Side), (tiling (lapIter 11 blank)).CurveConnected p ⟨w, s⟩ ∧ parity (lapIter 11 blank w) = 0 := by
  intro p hodd hoff
  have hp : p.cell ∈ blankOff11 := (stage11_odd_off_iff p.cell).mp ⟨hodd, hoff⟩
  obtain ⟨q, hq, heven⟩ := stage11Nearby_even p.cell p.side hp
  exact ⟨q.cell, q.side, stage11Nearby_connected p q hq, heven⟩

/-- **Verdict B at stage 11**: no half-edge satisfies the all-odd, corner-free residual target. By the reviewed
`allOddCornerFreeResidual_own_cell` the target would make p's own cell odd and off Γ₁₁; then the component of p has a
cell of even symbol, against clause (d). -/
theorem stage11_no_allOddCornerFreeResidual : ∀ p : LatticeHalfEdge, ¬ AllOddCornerFreeResidual (lapIter 11 blank) (visitedIter 11 blank emptyVisited) p := by
  intro p h
  obtain ⟨hodd, hoff⟩ := allOddCornerFreeResidual_own_cell _ _ p h
  obtain ⟨w, s, hconn, heven⟩ := stage11_component_has_even_cell p hodd hoff
  obtain ⟨_, _, _, hall, _⟩ := h
  exact absurd (heven.symm.trans (hall w s hconn)) (by decide)

/-- **No residual occurrence at the eleventh return of the blank history.** -/
theorem no_blankResidualOccurrence_eleven : ∀ p : LatticeHalfEdge, ¬ BlankResidualOccurrence 11 p := by
  intro p h
  obtain ⟨_, hres⟩ := h
  exact stage11_no_allOddCornerFreeResidual p hres

/-- **A symbolic lower bound**: the reviewed lower bound 11 ≤ r and the exclusion at the return 11 give 13 ≤ r for an
occurrence at the return r (r is odd). The proof is arithmetic on r with `no_blankResidualOccurrence_eleven` and the
reviewed bound: it bounds where an occurrence could be and says nothing about whether one exists. -/
theorem blankResidualOccurrence_lower_bound_thirteen : ∀ (r : Nat) (p : LatticeHalfEdge), BlankResidualOccurrence r p → 13 ≤ r := by
  intro r p h
  have h11 : 11 ≤ r := blankResidualOccurrence_lower_bound_eleven r p h
  rcases Nat.lt_or_ge r 13 with hlt | hge
  · have hr : r = 11 := (by decide : ∀ m : Nat, m < 13 → 11 ≤ m → m % 2 = 1 → m = 11) r hlt h11 h.1
    subst hr
    exact absurd h (no_blankResidualOccurrence_eleven p)
  · exact hge

end TurmiteLean.Parity
