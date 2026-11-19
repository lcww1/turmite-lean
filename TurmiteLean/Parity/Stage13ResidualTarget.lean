import TurmiteLean.Parity.BlankStage1213
import TurmiteLean.Parity.Stage11ResidualTarget

/-!
# The all-odd, corner-free residual target at stage 13 of the blank history: the current-stage conditions

The m6-stage13-residual-components milestone (`docs/m6_stage13_residual_components_instruction_verbatim.md`). With
σ₁₃ = `lapIter 13 blank` and V₁₃ = `visitedIter 13 blank emptyVisited` (both made explicit in `BlankStage1213.lean`),
this module concerns STAGE 13 ONLY: it applies no lap to the stage-13 field, updates no visited set, and states nothing
about any later stage; of a hypothesis of the target's type it uses the current-stage clauses only.

* `stage13_odd_iff`, `gammaCell_stage13_iff`, `stage13_odd_off_iff`: the odd cells of σ₁₃ are the cells of `blankCore`
  and of `blankOne12`; the cells of Γ₁₃ (through either arc) are the cells of `blankCore`; so the odd cells off Γ₁₃ are
  exactly the 24 cells of `blankOne12`, and the reviewed own-cell lemma alone does not decide the stage;
* `isCornerCell_stage13_iff`: the corner cells of the actual V₁₃ are the six cells of `stage13Corners`;
* the candidate `stage13Candidate` = ⟨(0, 2), south⟩ and its COMPLETE component in the frozen stage-13 tiling,
  `stage13_candidate_component`: exactly the eight half-edges of the reviewed `loopHalfEdges (0, 2)` (both directed
  orbits, each closed by its period 4, through the reviewed `connected_iff_two_orbits` and
  `orbit_iff_period_representatives`), through the four cells (0, 2), (−1, 2), (−1, 1), (0, 1);
* the six current-stage conditions on that component (`stage13_candidate_visited`, `stage13_candidate_off_gamma`,
  `stage13_candidate_not_meetsLine`, `stage13_candidate_above`, `stage13_candidate_odd`, `stage13_candidate_no_corner`)
  and their conjunction `stage13_candidate_current_stage_conditions` (the gate theorem);
* every other candidate representative is excluded by a current-stage condition: `allOddCornerFreeResidual_of_connected`
  (the target depends on the component only), `stage13Nearby p` (p itself and three half-edges at one to three steps of
  the frozen stage-13 curve graph, each on p's component: `stage13Nearby_connected`) and the closed case split
  `stage13_candidate_cases` over every side of every cell of `blankOne12`: the half-edge is on the candidate loop, or
  its own cell lies below the mirror line, or a nearby half-edge lies at an even cell, a cell of Γ₁₃ or a corner of V₁₃;
  hence `stage13_residual_only_on_candidate_loop`: the target at stage 13 forces p onto the loop.

Of a hypothesis of the target's type only the current-stage clauses are taken: clause (d) at a cell of the component,
clause (c) at p itself, clause (e) at a cell of the component, and the first two conjuncts of `StageAnchorFree` (the
second at a cell of the component; the reviewed own-cell lemma takes the second at p's own cell). Its two lookahead
conjuncts, about the field after lap 13, are neither evaluated nor used here.
-/

namespace TurmiteLean.Parity
open Classical

/-- The six corner cells of the stage-13 visited set (`isCornerCell_stage13_iff`). -/
def stage13Corners : List Cell := [(-3, -3), (-3, 2), (2, -3), (2, -2), (2, 1), (2, 2)]

/-- The explicit candidate: the south half-edge of the cell (0, 2), a half-edge of the loop of anchor (0, 2). -/
def stage13Candidate : LatticeHalfEdge := ⟨(0, 2), Side.south⟩

/-- Four half-edges near p in the frozen stage-13 tiling: p itself; the half-edge across p's own side; the half-edge
across the side that the tile of p's cell pairs with p's side; and, from the half-edge across p's side, the half-edge
across the side that the tile of its cell pairs with its side. Each is curve-connected to p (`stage13Nearby_connected`). -/
def stage13Nearby : LatticeHalfEdge → List LatticeHalfEdge := fun p => [p, cross p, cross ((tiling blankStage13).internal p), cross ((tiling blankStage13).internal (cross p))]

/-- The odd cells of the stage-13 field are exactly the cells of `blankCore` and of `blankOne12`. -/
theorem stage13_odd_iff : ∀ x : Cell, parity (lapIter 13 blank x) = 1 ↔ x ∈ blankCore ∨ x ∈ blankOne12 := by
  intro x
  rw [lapIter_thirteen_blank]
  show parity (if x ∈ blankCore then 1 else if x ∈ blankTwo12 then 2 else if x ∈ blankOne12 then 1 else 0) = 1 ↔
    x ∈ blankCore ∨ x ∈ blankOne12
  by_cases hc : x ∈ blankCore
  · rw [ite_eq_left hc]
    exact ⟨fun _ => Or.inl hc, fun _ => by decide⟩
  · rw [ite_eq_right hc]
    by_cases hT : x ∈ blankTwo12
    · rw [ite_eq_left hT]
      have hO : x ∉ blankOne12 := (by decide : ∀ y : Cell, y ∈ blankTwo12 → y ∉ blankOne12) x hT
      exact ⟨fun h => absurd h (by decide), fun h => h.elim (fun h' => absurd h' hc) (fun h' => absurd h' hO)⟩
    · rw [ite_eq_right hT]
      by_cases hO : x ∈ blankOne12
      · rw [ite_eq_left hO]
        exact ⟨fun _ => Or.inr hO, fun _ => by decide⟩
      · rw [ite_eq_right hO]
        exact ⟨fun h => absurd h (by decide), fun h => h.elim (fun h' => absurd h' hc) (fun h' => absurd h' hO)⟩

/-- The cells of the stage-13 origin curve Γ₁₃, through either arc, are exactly the cells of `blankCore`, by the
reviewed `gammaCell_iff` and the visit counts of the complete frozen stage-13 traversal. -/
theorem gammaCell_stage13_iff : ∀ x : Cell, GammaCell (lapIter 13 blank) x ↔ x ∈ blankCore := by
  intro x
  rw [lapIter_thirteen_blank, gammaCell_iff, visitCount_blankStage13 x]
  by_cases hc : x ∈ blankCore
  · rw [ite_eq_left hc]
    exact ⟨fun _ => hc, fun _ => Nat.one_pos⟩
  · rw [ite_eq_right hc]
    exact ⟨fun h => absurd h (Nat.lt_irrefl 0), fun h => absurd h hc⟩

/-- **The odd cells off the origin curve at stage 13**: exactly the 24 cells of `blankOne12`. -/
theorem stage13_odd_off_iff : ∀ x : Cell, (parity (lapIter 13 blank x) = 1 ∧ ¬ GammaCell (lapIter 13 blank) x) ↔ x ∈ blankOne12 := by
  intro x
  rw [stage13_odd_iff x, gammaCell_stage13_iff x]
  constructor
  · intro h
    obtain ⟨hodd, hoff⟩ := h
    rcases hodd with hc | hO
    · exact absurd hc hoff
    · exact hO
  · intro hO
    exact ⟨Or.inr hO, (by decide : ∀ y : Cell, y ∈ blankOne12 → ¬ y ∈ blankCore) x hO⟩

/-- **The corner cells of the stage-13 visited set** are exactly the six cells of `stage13Corners`. -/
theorem isCornerCell_stage13_iff : ∀ x : Cell, IsCornerCell (visitedIter 13 blank emptyVisited) x ↔ x ∈ stage13Corners := by
  have hV : visitedIter 13 blank emptyVisited =
      fun y => decide (y ∈ blankCore ∨ y ∈ blankRing ∨ y ∈ blankLap10Trace.map HalfEdge.cell) := by
    funext y
    show visitedIter 13 blank emptyVisited y =
      decide (y ∈ blankCore ∨ y ∈ blankRing ∨ y ∈ blankLap10Trace.map HalfEdge.cell)
    by_cases h : y ∈ blankCore ∨ y ∈ blankRing ∨ y ∈ blankLap10Trace.map HalfEdge.cell
    · rw [decide_eq_true h]
      exact (visitedIter_thirteen_blank y).mpr h
    · rw [decide_eq_false h]
      exact Bool.eq_false_iff.mpr (fun h' => h ((visitedIter_thirteen_blank y).mp h'))
  intro x
  rw [hV, isCornerCell_iff_pairs]
  by_cases hx : x ∈ blankLap10Trace.map HalfEdge.cell
  · revert hx
    revert x
    decide
  · have hc : x ∉ blankCore := fun h =>
      hx ((by decide : ∀ y : Cell, y ∈ blankCore → y ∈ blankLap10Trace.map HalfEdge.cell) x h)
    have hr : x ∉ blankRing := fun h =>
      hx ((by decide : ∀ y : Cell, y ∈ blankRing → y ∈ blankLap10Trace.map HalfEdge.cell) x h)
    constructor
    · intro h
      rcases of_decide_eq_true h.1 with h1 | h1 | h1
      · exact absurd h1 hc
      · exact absurd h1 hr
      · exact absurd h1 hx
    · intro h
      exact absurd ((by decide : ∀ y : Cell, y ∈ stage13Corners → y ∈ blankLap10Trace.map HalfEdge.cell) x h) hx

/-- **The complete component of the candidate** in the frozen stage-13 tiling: exactly the eight half-edges of the
reviewed `loopHalfEdges (0, 2)` -- the directed orbit of the candidate and that of its crossing partner, each closed by
its period 4. -/
theorem stage13_candidate_component : ∀ q : LatticeHalfEdge, (tiling (lapIter 13 blank)).CurveConnected stage13Candidate q ↔ q ∈ loopHalfEdges (0, 2) := by
  intro q
  rw [lapIter_thirteen_blank]
  have hL : (List.range 4).map (fun i => (tiling blankStage13).curveGraph.power i stage13Candidate) ++
      (List.range 4).map (fun i => (tiling blankStage13).curveGraph.power i (cross stage13Candidate)) =
      loopHalfEdges (0, 2) := by decide
  rw [← hL]
  constructor
  · intro hq
    rcases ((tiling blankStage13).curveGraph.connected_iff_two_orbits stage13Candidate q).mp hq with ho | ho
    · obtain ⟨i, hi⟩ := ((tiling blankStage13).curveGraph.orbit_iff_period_representatives (by decide)
        (by decide : (tiling blankStage13).curveGraph.power 4 stage13Candidate = stage13Candidate) q).mp ho
      exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨i.val, List.mem_range.mpr i.isLt, hi⟩))
    · obtain ⟨i, hi⟩ := ((tiling blankStage13).curveGraph.orbit_iff_period_representatives (by decide)
        (by decide : (tiling blankStage13).curveGraph.power 4 (cross stage13Candidate) = cross stage13Candidate)
        q).mp ho
      exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨i.val, List.mem_range.mpr i.isLt, hi⟩))
  · intro hq
    rcases List.mem_append.mp hq with h | h
    · obtain ⟨i, _, hi⟩ := List.mem_map.mp h
      rw [← hi]
      exact (tiling blankStage13).curveGraph.connected_power stage13Candidate i
    · obtain ⟨i, _, hi⟩ := List.mem_map.mp h
      rw [← hi]
      exact (tiling blankStage13).curveGraph.connected_trans
        ((AlternatingGraph.Connected.refl (G := (tiling blankStage13).curveGraph) stage13Candidate).segment)
        ((tiling blankStage13).curveGraph.connected_power (cross stage13Candidate) i)

/-- Every cell of the candidate's component is visited at stage 13 (it is a cell of lap 10). -/
theorem stage13_candidate_visited : ∀ (w : Cell) (s : Side), (tiling (lapIter 13 blank)).CurveConnected stage13Candidate ⟨w, s⟩ → visitedIter 13 blank emptyVisited w = true := by
  intro w s h
  exact (visitedIter_thirteen_blank w).mpr ((by decide : ∀ r : LatticeHalfEdge, r ∈ loopHalfEdges (0, 2) →
    r.cell ∈ blankCore ∨ r.cell ∈ blankRing ∨ r.cell ∈ blankLap10Trace.map HalfEdge.cell) ⟨w, s⟩
    ((stage13_candidate_component ⟨w, s⟩).mp h))

/-- No cell of the candidate's component is a cell of Γ₁₃. -/
theorem stage13_candidate_off_gamma : ∀ (w : Cell) (s : Side), (tiling (lapIter 13 blank)).CurveConnected stage13Candidate ⟨w, s⟩ → ¬ GammaCell (lapIter 13 blank) w := by
  intro w s h
  rw [gammaCell_stage13_iff w]
  exact (by decide : ∀ r : LatticeHalfEdge, r ∈ loopHalfEdges (0, 2) → r.cell ∉ blankCore) ⟨w, s⟩
    ((stage13_candidate_component ⟨w, s⟩).mp h)

/-- The candidate's component avoids the mirror line: no half-edge of it has its midpoint on the line. -/
theorem stage13_candidate_not_meetsLine : ¬ MeetsLine (tiling (lapIter 13 blank)) stage13Candidate := by
  intro hm
  obtain ⟨q, hq, hl⟩ := hm
  exact (by decide : ∀ r : LatticeHalfEdge, r ∈ loopHalfEdges (0, 2) → (midpoint r).2 ≠ -1) q
    ((stage13_candidate_component q).mp hq) hl

/-- Every half-edge of the candidate's component lies above the mirror line (its cell is in a row ≥ 0). -/
theorem stage13_candidate_above : ∀ q : LatticeHalfEdge, (tiling (lapIter 13 blank)).CurveConnected stage13Candidate q → AboveLine q := by
  intro q hq
  exact (by decide : ∀ r : LatticeHalfEdge, r ∈ loopHalfEdges (0, 2) → 0 ≤ r.cell.2) q
    ((stage13_candidate_component q).mp hq)

/-- Every cell of the candidate's component is odd at stage 13 (a cell of `blankOne12`). -/
theorem stage13_candidate_odd : ∀ (w : Cell) (s : Side), (tiling (lapIter 13 blank)).CurveConnected stage13Candidate ⟨w, s⟩ → parity (lapIter 13 blank w) = 1 := by
  intro w s h
  exact (stage13_odd_iff w).mpr (Or.inr ((by decide : ∀ r : LatticeHalfEdge, r ∈ loopHalfEdges (0, 2) →
    r.cell ∈ blankOne12) ⟨w, s⟩ ((stage13_candidate_component ⟨w, s⟩).mp h)))

/-- No cell of the candidate's component is a corner of the actual V₁₃. -/
theorem stage13_candidate_no_corner : ∀ (w : Cell) (s : Side), (tiling (lapIter 13 blank)).CurveConnected stage13Candidate ⟨w, s⟩ → ¬ IsCornerCell (visitedIter 13 blank emptyVisited) w := by
  intro w s h
  rw [isCornerCell_stage13_iff w]
  exact (by decide : ∀ r : LatticeHalfEdge, r ∈ loopHalfEdges (0, 2) → r.cell ∉ stage13Corners) ⟨w, s⟩
    ((stage13_candidate_component ⟨w, s⟩).mp h)

/-- **The gate theorem**: the six current-stage conditions for the component of the candidate, about the authentic
σ₁₃ and V₁₃ -- every cell visited and off Γ₁₃ (the first two conjuncts of `StageAnchorFree`), no half-edge on the mirror
line, every half-edge above it, every cell odd, no cell a corner of V₁₃. -/
theorem stage13_candidate_current_stage_conditions : (∀ (w : Cell) (s : Side), (tiling (lapIter 13 blank)).CurveConnected stage13Candidate ⟨w, s⟩ → visitedIter 13 blank emptyVisited w = true ∧ ¬ GammaCell (lapIter 13 blank) w) ∧ ¬ MeetsLine (tiling (lapIter 13 blank)) stage13Candidate ∧ (∀ q : LatticeHalfEdge, (tiling (lapIter 13 blank)).CurveConnected stage13Candidate q → AboveLine q) ∧ (∀ (w : Cell) (s : Side), (tiling (lapIter 13 blank)).CurveConnected stage13Candidate ⟨w, s⟩ → parity (lapIter 13 blank w) = 1) ∧ (∀ (w : Cell) (s : Side), (tiling (lapIter 13 blank)).CurveConnected stage13Candidate ⟨w, s⟩ → ¬ IsCornerCell (visitedIter 13 blank emptyVisited) w) :=
  ⟨fun w s h => ⟨stage13_candidate_visited w s h, stage13_candidate_off_gamma w s h⟩,
    stage13_candidate_not_meetsLine, stage13_candidate_above, stage13_candidate_odd, stage13_candidate_no_corner⟩

/-- **The target depends on the component only**, for any field and visited set: every clause of
`AllOddCornerFreeResidual` is a statement about the half-edges connected to p, and connectivity is transitive. -/
theorem allOddCornerFreeResidual_of_connected : ∀ (σ : SymbolField) (V : Cell → Bool) (p q : LatticeHalfEdge), (tiling σ).CurveConnected p q → AllOddCornerFreeResidual σ V p → AllOddCornerFreeResidual σ V q := by
  intro σ V p q hpq h
  obtain ⟨hK, hL, hA, hO, hC⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro w s hw
    exact hK w s ((tiling σ).curveGraph.connected_trans hpq hw)
  · intro hm
    exact hL ((meetsLine_iff_of_connected (tiling σ) hpq).mpr hm)
  · intro r hr
    exact hA r ((tiling σ).curveGraph.connected_trans hpq hr)
  · intro w s hw
    exact hO w s ((tiling σ).curveGraph.connected_trans hpq hw)
  · intro w s hw
    exact hC w s ((tiling σ).curveGraph.connected_trans hpq hw)

/-- **The nearby half-edges lie on p's component**, for EVERY half-edge p: p itself; one external step; one internal
and one external step; one external, one internal and one external step of the curve graph of the frozen stage-13
tiling. -/
theorem stage13Nearby_connected : ∀ (p q : LatticeHalfEdge), q ∈ stage13Nearby p → (tiling (lapIter 13 blank)).CurveConnected p q := by
  intro p q hq
  rw [lapIter_thirteen_blank]
  have h0 : (tiling blankStage13).CurveConnected p p :=
    AlternatingGraph.Connected.refl (G := (tiling blankStage13).curveGraph) p
  have h1 : (tiling blankStage13).CurveConnected p (cross p) :=
    (AlternatingGraph.Connected.refl (G := (tiling blankStage13).curveGraph) p).segment
  have h2 : (tiling blankStage13).CurveConnected p (cross ((tiling blankStage13).internal p)) :=
    ((AlternatingGraph.Connected.refl (G := (tiling blankStage13).curveGraph) p).repairing).segment
  have h3 : (tiling blankStage13).CurveConnected p (cross ((tiling blankStage13).internal (cross p))) :=
    (((AlternatingGraph.Connected.refl (G := (tiling blankStage13).curveGraph) p).segment).repairing).segment
  have hq' : q ∈ [p, cross p, cross ((tiling blankStage13).internal p),
      cross ((tiling blankStage13).internal (cross p))] := hq
  rcases List.mem_cons.mp hq' with e0 | hq1
  · rw [e0]
    exact h0
  · rcases List.mem_cons.mp hq1 with e1 | hq2
    · rw [e1]
      exact h1
    · rcases List.mem_cons.mp hq2 with e2 | hq3
      · rw [e2]
        exact h2
      · rw [List.mem_singleton.mp hq3]
        exact h3

/-- **The closed case split over the candidate population**: for every cell of `blankOne12` and every side, the
half-edge is on the candidate loop, or its cell lies below the mirror line, or one of its four nearby half-edges lies at
a cell of even stage-13 symbol, at a cell of Γ₁₃ or at a corner of V₁₃ (a closed fact per side, mapped back to the
semantic predicates through `lapIter_thirteen_blank`, `gammaCell_stage13_iff` and `isCornerCell_stage13_iff`). -/
theorem stage13_candidate_cases : ∀ (w : Cell) (s : Side), w ∈ blankOne12 → (⟨w, s⟩ : LatticeHalfEdge) ∈ loopHalfEdges (0, 2) ∨ w.2 < 0 ∨ ∃ q : LatticeHalfEdge, q ∈ stage13Nearby ⟨w, s⟩ ∧ (parity (lapIter 13 blank q.cell) = 0 ∨ GammaCell (lapIter 13 blank) q.cell ∨ IsCornerCell (visitedIter 13 blank emptyVisited) q.cell) := by
  intro w s hw
  have key : (⟨w, s⟩ : LatticeHalfEdge) ∈ loopHalfEdges (0, 2) ∨ w.2 < 0 ∨
      ∃ q : LatticeHalfEdge, q ∈ stage13Nearby ⟨w, s⟩ ∧
        (parity (blankStage13 q.cell) = 0 ∨ q.cell ∈ blankCore ∨ q.cell ∈ stage13Corners) := by
    cases s
    · exact (by decide : ∀ y : Cell, y ∈ blankOne12 → (⟨y, Side.north⟩ : LatticeHalfEdge) ∈ loopHalfEdges (0, 2) ∨
        y.2 < 0 ∨ ∃ q : LatticeHalfEdge, q ∈ stage13Nearby ⟨y, Side.north⟩ ∧
          (parity (blankStage13 q.cell) = 0 ∨ q.cell ∈ blankCore ∨ q.cell ∈ stage13Corners)) w hw
    · exact (by decide : ∀ y : Cell, y ∈ blankOne12 → (⟨y, Side.east⟩ : LatticeHalfEdge) ∈ loopHalfEdges (0, 2) ∨
        y.2 < 0 ∨ ∃ q : LatticeHalfEdge, q ∈ stage13Nearby ⟨y, Side.east⟩ ∧
          (parity (blankStage13 q.cell) = 0 ∨ q.cell ∈ blankCore ∨ q.cell ∈ stage13Corners)) w hw
    · exact (by decide : ∀ y : Cell, y ∈ blankOne12 → (⟨y, Side.south⟩ : LatticeHalfEdge) ∈ loopHalfEdges (0, 2) ∨
        y.2 < 0 ∨ ∃ q : LatticeHalfEdge, q ∈ stage13Nearby ⟨y, Side.south⟩ ∧
          (parity (blankStage13 q.cell) = 0 ∨ q.cell ∈ blankCore ∨ q.cell ∈ stage13Corners)) w hw
    · exact (by decide : ∀ y : Cell, y ∈ blankOne12 → (⟨y, Side.west⟩ : LatticeHalfEdge) ∈ loopHalfEdges (0, 2) ∨
        y.2 < 0 ∨ ∃ q : LatticeHalfEdge, q ∈ stage13Nearby ⟨y, Side.west⟩ ∧
          (parity (blankStage13 q.cell) = 0 ∨ q.cell ∈ blankCore ∨ q.cell ∈ stage13Corners)) w hw
  rcases key with h | h | ⟨q, hq, hc⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · refine Or.inr (Or.inr ⟨q, hq, ?_⟩)
    rcases hc with h0 | h1 | h2
    · rw [lapIter_thirteen_blank]
      exact Or.inl h0
    · exact Or.inr (Or.inl ((gammaCell_stage13_iff q.cell).mpr h1))
    · exact Or.inr (Or.inr ((isCornerCell_stage13_iff q.cell).mpr h2))

/-- **The target at stage 13 forces p onto the candidate loop.** By the reviewed `allOddCornerFreeResidual_own_cell` p's
own cell is odd and off Γ₁₃, hence a cell of `blankOne12`; by the case split, if p is not on the loop then clause (c)
fails at p itself, or clause (d), the second conjunct of `StageAnchorFree` or clause (e) fails at a nearby half-edge of
p's component. -/
theorem stage13_residual_only_on_candidate_loop : ∀ p : LatticeHalfEdge, AllOddCornerFreeResidual (lapIter 13 blank) (visitedIter 13 blank emptyVisited) p → p ∈ loopHalfEdges (0, 2) := by
  intro p h
  obtain ⟨hodd, hoff⟩ := allOddCornerFreeResidual_own_cell _ _ p h
  have hw : p.cell ∈ blankOne12 := (stage13_odd_off_iff p.cell).mp ⟨hodd, hoff⟩
  obtain ⟨hK, _, hA, hO, hC⟩ := h
  rcases stage13_candidate_cases p.cell p.side hw with hl | hb | ⟨q, hq, hc⟩
  · exact hl
  · exact absurd (hA p (.refl _)) (Int.not_le.mpr hb)
  · have hpq := stage13Nearby_connected p q hq
    rcases hc with h0 | h1 | h2
    · exact absurd (h0.symm.trans (hO q.cell q.side hpq)) (by decide)
    · exact absurd h1 (hK q.cell q.side hpq).2.1
    · exact absurd h2 (hC q.cell q.side hpq)

end TurmiteLean.Parity
