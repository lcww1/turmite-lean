import TurmiteLean.Parity.AllLeftLoops
import TurmiteLean.Parity.Stage3Witness
import TurmiteLean.Parity.CornerCells
import TurmiteLean.Parity.AxisIncidence
import TurmiteLean.Parity.ReflectionLap

/-!
# The stage-3 components of the blank history through the odd cells off the origin curve

The m6-stage3-residual-components milestone (`docs/m6_stage3_residual_components_instruction_verbatim.md`). With
σ₃ = `lapIter 3 blank` and V₃ = `visitedIter 3 blank emptyVisited`, this module inspects the FROZEN stage-3 tiling, its
components and V₃; no symbol field beyond stage 3 is formed and the stage-3 lap is not applied.

* The tiling: `tiling_stage3_eq_allLeft` — σ₃ takes the values 0 and 1 only (`lapIter_three_blank`), both of rotor
  `left`, so the stage-3 tiling IS the all-left configuration; `stage3_connected_iff` transports the complete
  components of `AllLeftLoops.lean`.
* The visited set: `visitedIter_three_blank` — V₃ is the core and the ring, sixteen cells, DERIVED from the reviewed
  update `visitedIter_succ'`, the stage-2 visited set `visitedIter_two_blank` and the stage-2 visit counts
  `visitCount_blankStage2` (not from the support of the symbols: the core carries 0 at stage 3). Its corner cells
  (`IsCornerCell`, two absent neighbours on ADJACENT sides): exactly the four block corners `stage3Corners`
  (`stage3_corner_iff`). The odd cells of σ₃: exactly `blankRing` (`stage3_odd_iff`).
* The candidate population: a loop of the all-left configuration is named by its ANCHOR c, the cell whose south-west
  corner is the loop's centre; its half-edges are `loopHalfEdges c` (the two directed orbits of `⟨c, Side.south⟩` and
  of its crossing partner, `stage3_loop_orbits`) and its cells `loopCells c`. Twelve anchors (`stage3Anchors_length`):
  four INNER loops, each through one core cell and three ring cells, and eight OUTER loops. `stage3_component_iff`
  and `stage3_component_cells` give each COMPLETE component (half-edges and cells, not restricted to the ring);
  `stage3_ring_sides_covered` covers every side of every ring cell, hence both arcs; `stage3_components_distinct`
  deduplicates by proved component equality; `stage3_components_meet_ring`; `stage3_components_not_origin` (no
  candidate is the origin component, although each inner loop shares a cell with it through the other arc).
* Mirror partners: `stage3_mirror_component` (the raw reflection takes the loop of c to the loop of `mirrorAnchor c`,
  through the reviewed `connected_reflect_iff` for the reflection-invariant stage field), `stage3_self_mirror_iff`;
  the line and the half-plane: `stage3_meetsLine_iff`, `stage3_aboveLine_iff`.
* The stage-3 checks with explicit witnesses: an even cell in every candidate (`stage3_component_even_cell`); inner
  loops visited (`stage3_inner_visited`) but each through a cell of Γ₃ (`stage3_inner_gamma_cell`); outer loops off
  Γ₃ (`stage3_outer_off_gamma`) but each through an unvisited cell (`stage3_outer_unvisited_cell`); corner cells with
  their two adjacent sides (`stage3_component_corner`, `stage3_component_corner_isCorner`), the corner-free anchors
  (`stage3_corner_classified`, `stage3_cornerFree`).
-/

namespace TurmiteLean.Parity
open Classical

/-- The eight half-edges of the all-left loop of anchor `c`: the directed orbit of `⟨c, Side.south⟩`, then that of its
crossing partner. -/
def loopHalfEdges (c : Cell) : List LatticeHalfEdge :=
  [⟨c, Side.south⟩, ⟨(c.1 - 1, c.2), Side.east⟩, ⟨(c.1 - 1, c.2 - 1), Side.north⟩, ⟨(c.1, c.2 - 1), Side.west⟩,
   ⟨(c.1, c.2 - 1), Side.north⟩, ⟨(c.1 - 1, c.2 - 1), Side.east⟩, ⟨(c.1 - 1, c.2), Side.south⟩, ⟨c, Side.west⟩]

/-- The four cells of the all-left loop of anchor `c`: the 2 × 2 block whose north-east cell is `c`. -/
def loopCells (c : Cell) : List Cell := [c, (c.1 - 1, c.2), (c.1 - 1, c.2 - 1), (c.1, c.2 - 1)]

/-- The anchors of the four inner loops: each passes one core cell and three ring cells. -/
def stage3InnerAnchors : List Cell := [(1, 1), (-1, 1), (-1, -1), (1, -1)]

/-- The anchors of the eight outer loops. -/
def stage3OuterAnchors : List Cell := [(2, 0), (2, 2), (0, 2), (-2, 2), (-2, 0), (-2, -2), (0, -2), (2, -2)]

/-- The anchors of the twelve candidate loops. -/
def stage3Anchors : List Cell := stage3InnerAnchors ++ stage3OuterAnchors

/-- The anchor of the mirror image of a loop. -/
def mirrorAnchor (c : Cell) : Cell := (c.1, -c.2)

/-- The four corner cells of the stage-3 visited set. -/
def stage3Corners : List Cell := [(1, 1), (-2, 1), (-2, -2), (1, -2)]

/-- For every anchor, one cell of its loop whose stage-3 symbol is even. -/
def stage3EvenCells : List (Cell × Cell) :=
  [((1, 1), (0, 0)), ((-1, 1), (-1, 0)), ((-1, -1), (-1, -1)), ((1, -1), (0, -1)),
   ((2, 0), (2, 0)), ((2, 2), (2, 2)), ((0, 2), (0, 2)), ((-2, 2), (-2, 2)),
   ((-2, 0), (-3, 0)), ((-2, -2), (-3, -2)), ((0, -2), (0, -3)), ((2, -2), (2, -2))]

/-- For every anchor whose loop meets a corner cell: the anchor, the corner cell and its two absent adjacent sides. -/
def stage3CornerCells : List (Cell × Cell × Side × Side) :=
  [((1, 1), (1, 1), Side.north, Side.east), ((-1, 1), (-2, 1), Side.west, Side.north),
   ((-1, -1), (-2, -2), Side.south, Side.west), ((1, -1), (1, -2), Side.east, Side.south),
   ((2, 2), (1, 1), Side.north, Side.east), ((-2, 2), (-2, 1), Side.west, Side.north),
   ((-2, -2), (-2, -2), Side.south, Side.west), ((2, -2), (1, -2), Side.east, Side.south)]

/-- The anchors whose loops contain no corner cell of the stage-3 visited set. -/
def stage3CornerFreeAnchors : List Cell := [(2, 0), (0, 2), (-2, 0), (0, -2)]

/-- **The stage-3 tiling is the all-left configuration**: every stage-3 symbol is 0 or 1, of rotor `left`. -/
theorem tiling_stage3_eq_allLeft : tiling (lapIter 3 blank) = allLeft := by
  rw [lapIter_three_blank]
  show rotorConfiguration (fun c => rotorOf (blankStage3 c)) = rotorConfiguration (fun _ => Rotor.left)
  refine congrArg rotorConfiguration (funext fun c => ?_)
  show rotorOf (if c ∈ blankRing then 1 else 0) = Rotor.left
  by_cases hc : c ∈ blankRing
  · rw [ite_eq_left hc]
    decide
  · rw [ite_eq_right hc]
    decide

/-- The complete stage-3 components: those of the all-left configuration. -/
theorem stage3_connected_iff : ∀ (p q : LatticeHalfEdge), (tiling (lapIter 3 blank)).CurveConnected p q ↔ q ∈ allLeftOrbits p := by
  rw [tiling_stage3_eq_allLeft]
  exact allLeft_connected_iff

/-- **The stage-3 visited set**, derived from the reviewed update `visitedIter_succ'`: the core and the ring. -/
theorem visitedIter_three_blank : ∀ x : Cell, visitedIter 3 blank emptyVisited x = true ↔ x ∈ blankCore ∨ x ∈ blankRing := by
  intro x
  have h3 : visitedIter 3 blank emptyVisited = lapVisited (lapIter 2 blank) (visitedIter 2 blank emptyVisited) :=
    visitedIter_succ' 2 blank emptyVisited
  rw [h3]
  show (visitedIter 2 blank emptyVisited x || decide (0 < visitCount (lapIter 2 blank) x)) = true ↔
    x ∈ blankCore ∨ x ∈ blankRing
  rw [Bool.or_eq_true, decide_eq_true_iff, visitedIter_two_blank x, lapIter_two_blank, visitCount_blankStage2 x]
  by_cases hc : x ∈ blankCore
  · rw [ite_eq_left hc]
    exact ⟨fun _ => Or.inl hc, fun _ => Or.inl hc⟩
  · rw [ite_eq_right hc]
    by_cases hr : x ∈ blankRing
    · rw [ite_eq_left hr]
      exact ⟨fun _ => Or.inr hr, fun _ => Or.inr Nat.one_pos⟩
    · rw [ite_eq_right hr]
      refine ⟨fun h => ?_, fun h => ?_⟩
      · rcases h with h | h
        · exact absurd h hc
        · exact absurd h (Nat.lt_irrefl 0)
      · rcases h with h | h
        · exact absurd h hc
        · exact absurd h hr

/-- The odd cells of the stage-3 field are exactly the ring cells. -/
theorem stage3_odd_iff : ∀ x : Cell, parity (lapIter 3 blank x) = 1 ↔ x ∈ blankRing := by
  intro x
  rw [lapIter_three_blank]
  show parity (if x ∈ blankRing then 1 else 0) = 1 ↔ x ∈ blankRing
  by_cases hx : x ∈ blankRing
  · rw [ite_eq_left hx]
    exact ⟨fun _ => hx, fun _ => by decide⟩
  · rw [ite_eq_right hx]
    exact ⟨fun h => absurd h (by decide), fun h => absurd h hx⟩

/-- **The corner cells of the stage-3 visited set** are exactly the four block corners. -/
theorem stage3_corner_iff : ∀ x : Cell, IsCornerCell (visitedIter 3 blank emptyVisited) x ↔ x ∈ stage3Corners := by
  have hV : visitedIter 3 blank emptyVisited = fun y => decide (y ∈ blankCore ∨ y ∈ blankRing) := by
    funext y
    show visitedIter 3 blank emptyVisited y = decide (y ∈ blankCore ∨ y ∈ blankRing)
    by_cases h : y ∈ blankCore ∨ y ∈ blankRing
    · rw [decide_eq_true h]
      exact (visitedIter_three_blank y).mpr h
    · rw [decide_eq_false h]
      exact Bool.eq_false_iff.mpr (fun h' => h ((visitedIter_three_blank y).mp h'))
  intro x
  rw [hV, isCornerCell_iff_pairs]
  by_cases hx : x ∈ blankCore ++ blankRing
  · revert hx
    revert x
    decide
  · exact ⟨fun h => absurd (List.mem_append.mpr (of_decide_eq_true h.1)) hx,
      fun h => absurd ((by decide : ∀ y : Cell, y ∈ stage3Corners → y ∈ blankCore ++ blankRing) x h) hx⟩

/-- The two directed orbits of the anchor's south half-edge, as an explicit list. -/
theorem stage3_loop_orbits : ∀ c : Cell, c ∈ stage3Anchors → allLeftOrbits ⟨c, Side.south⟩ = loopHalfEdges c := by
  decide

/-- **The complete component** of a candidate: exactly the eight half-edges of its loop. -/
theorem stage3_component_iff : ∀ c : Cell, c ∈ stage3Anchors → ∀ q : LatticeHalfEdge, (tiling (lapIter 3 blank)).CurveConnected ⟨c, Side.south⟩ q ↔ q ∈ loopHalfEdges c := by
  intro c hc q
  rw [stage3_connected_iff, stage3_loop_orbits c hc]

/-- The cells of a candidate component: exactly the four cells of its loop. -/
theorem stage3_component_cells : ∀ c : Cell, c ∈ stage3Anchors → ∀ w : Cell, (∃ s : Side, (tiling (lapIter 3 blank)).CurveConnected ⟨c, Side.south⟩ ⟨w, s⟩) ↔ w ∈ loopCells c := by
  intro c hc w
  constructor
  · intro h
    obtain ⟨s, hs⟩ := h
    exact (by decide : ∀ c : Cell, c ∈ stage3Anchors → ∀ p : LatticeHalfEdge, p ∈ loopHalfEdges c →
        p.cell ∈ loopCells c) c hc ⟨w, s⟩ ((stage3_component_iff c hc ⟨w, s⟩).mp hs)
  · intro hw
    obtain ⟨s, _, hs⟩ := (by decide : ∀ c : Cell, c ∈ stage3Anchors → ∀ w : Cell, w ∈ loopCells c →
        ∃ s : Side, s ∈ [Side.north, Side.east, Side.south, Side.west] ∧
          (⟨w, s⟩ : LatticeHalfEdge) ∈ loopHalfEdges c) c hc w hw
    exact ⟨s, (stage3_component_iff c hc ⟨w, s⟩).mpr hs⟩

/-- **Coverage**: every side of every ring cell, hence both arcs, lies on a candidate component. -/
theorem stage3_ring_sides_covered : ∀ w : Cell, w ∈ blankRing → ∀ s : Side, ∃ c : Cell, c ∈ stage3Anchors ∧ (tiling (lapIter 3 blank)).CurveConnected ⟨c, Side.south⟩ ⟨w, s⟩ := by
  intro w hw s
  have hs : s ∈ [Side.north, Side.east, Side.south, Side.west] := by
    cases s <;> decide
  obtain ⟨c, hc, hm⟩ := (by decide : ∀ w : Cell, w ∈ blankRing → ∀ s : Side,
      s ∈ [Side.north, Side.east, Side.south, Side.west] → ∃ c : Cell, c ∈ stage3Anchors ∧
        (⟨w, s⟩ : LatticeHalfEdge) ∈ loopHalfEdges c) w hw s hs
  exact ⟨c, hc, (stage3_component_iff c hc ⟨w, s⟩).mpr hm⟩

/-- **Deduplication by proved component equality**: distinct anchors give distinct components. -/
theorem stage3_components_distinct : ∀ c : Cell, c ∈ stage3Anchors → ∀ d : Cell, d ∈ stage3Anchors → (tiling (lapIter 3 blank)).CurveConnected ⟨c, Side.south⟩ ⟨d, Side.south⟩ → c = d := by
  intro c hc d hd h
  exact (by decide : ∀ c : Cell, c ∈ stage3Anchors → ∀ d : Cell, d ∈ stage3Anchors →
      (⟨d, Side.south⟩ : LatticeHalfEdge) ∈ loopHalfEdges c → c = d) c hc d hd
    ((stage3_component_iff c hc ⟨d, Side.south⟩).mp h)

/-- Every candidate passes a ring cell. -/
theorem stage3_components_meet_ring : ∀ c : Cell, c ∈ stage3Anchors → ∃ w : Cell, w ∈ blankRing ∧ w ∈ loopCells c := by
  decide

/-- No candidate is the origin component. -/
theorem stage3_components_not_origin : ∀ c : Cell, c ∈ stage3Anchors → ¬ OnGamma (lapIter 3 blank) ⟨c, Side.south⟩ := by
  intro c hc h
  exact (by decide : ∀ c : Cell, c ∈ stage3Anchors → ¬ (⟨c, Side.south⟩ : LatticeHalfEdge) ∈ allLeftOrbits axisEdge)
    c hc ((stage3_connected_iff axisEdge ⟨c, Side.south⟩).mp h)

/-- Twelve candidates. -/
theorem stage3Anchors_length : stage3Anchors.length = 12 := by
  decide

/-- The mirror anchor of a candidate is a candidate. -/
theorem stage3_mirror_anchor_mem : ∀ c : Cell, c ∈ stage3Anchors → mirrorAnchor c ∈ stage3Anchors := by
  decide

/-- **Mirror partners**: the raw reflection takes the component of anchor `c` to that of `mirrorAnchor c`. -/
theorem stage3_mirror_component : ∀ c : Cell, c ∈ stage3Anchors → ∀ q : LatticeHalfEdge, (tiling (lapIter 3 blank)).CurveConnected ⟨c, Side.south⟩ q ↔ (tiling (lapIter 3 blank)).CurveConnected ⟨mirrorAnchor c, Side.south⟩ (reflectHalfEdge q) := by
  intro c hc q
  have hρ : ReflInvariant (lapIter 3 blank) := stage_reflect blank blank_reflInvariant 3
  have hm : (tiling (lapIter 3 blank)).CurveConnected ⟨mirrorAnchor c, Side.south⟩ (reflectHalfEdge ⟨c, Side.south⟩) :=
    (stage3_component_iff (mirrorAnchor c) (stage3_mirror_anchor_mem c hc) _).mpr
      ((by decide : ∀ c : Cell, c ∈ stage3Anchors →
        reflectHalfEdge ⟨c, Side.south⟩ ∈ loopHalfEdges (mirrorAnchor c)) c hc)
  rw [← connected_reflect_iff hρ ⟨c, Side.south⟩ q]
  constructor
  · intro h
    exact (tiling (lapIter 3 blank)).curveGraph.connected_trans hm h
  · intro h
    exact (tiling (lapIter 3 blank)).curveGraph.connected_trans
      ((tiling (lapIter 3 blank)).curveGraph.connected_symm hm) h

/-- The self-mirror candidates are exactly those meeting the mirror line. -/
theorem stage3_self_mirror_iff : ∀ c : Cell, c ∈ stage3Anchors → (mirrorAnchor c = c ↔ MeetsLine (tiling (lapIter 3 blank)) ⟨c, Side.south⟩) := by
  intro c hc
  constructor
  · intro h
    exact meetsLine_of_onLine _ _ ((by decide : ∀ c : Cell, c ∈ stage3Anchors → mirrorAnchor c = c →
      (midpoint (⟨c, Side.south⟩ : LatticeHalfEdge)).2 = -1) c hc h)
  · intro h
    obtain ⟨q, hq, hl⟩ := h
    exact (by decide : ∀ c : Cell, c ∈ stage3Anchors → ∀ q : LatticeHalfEdge, q ∈ loopHalfEdges c →
      (midpoint q).2 = -1 → mirrorAnchor c = c) c hc q ((stage3_component_iff c hc q).mp hq) hl

/-- A candidate meets the mirror line exactly when its anchor lies in row 0. -/
theorem stage3_meetsLine_iff : ∀ c : Cell, c ∈ stage3Anchors → (MeetsLine (tiling (lapIter 3 blank)) ⟨c, Side.south⟩ ↔ c.2 = 0) := by
  intro c hc
  constructor
  · intro h
    obtain ⟨q, hq, hl⟩ := h
    exact (by decide : ∀ c : Cell, c ∈ stage3Anchors → ∀ q : LatticeHalfEdge, q ∈ loopHalfEdges c →
      (midpoint q).2 = -1 → c.2 = 0) c hc q ((stage3_component_iff c hc q).mp hq) hl
  · intro h0
    exact meetsLine_of_onLine _ _ ((by decide : ∀ c : Cell, c ∈ stage3Anchors → c.2 = 0 →
      (midpoint (⟨c, Side.south⟩ : LatticeHalfEdge)).2 = -1) c hc h0)

/-- A candidate lies in the upper half-plane exactly when its anchor lies in a row ≥ 1. -/
theorem stage3_aboveLine_iff : ∀ c : Cell, c ∈ stage3Anchors → ((∀ q : LatticeHalfEdge, (tiling (lapIter 3 blank)).CurveConnected ⟨c, Side.south⟩ q → AboveLine q) ↔ 1 ≤ c.2) := by
  intro c hc
  constructor
  · intro h
    exact (by decide : ∀ c : Cell, c ∈ stage3Anchors → (∀ q : LatticeHalfEdge, q ∈ loopHalfEdges c →
      0 ≤ q.cell.2) → 1 ≤ c.2) c hc (fun q hq => h q ((stage3_component_iff c hc q).mpr hq))
  · intro h1 q hq
    exact (by decide : ∀ c : Cell, c ∈ stage3Anchors → ∀ q : LatticeHalfEdge, q ∈ loopHalfEdges c →
      1 ≤ c.2 → 0 ≤ q.cell.2) c hc q ((stage3_component_iff c hc q).mp hq) h1

/-- The even-cell table lists every anchor, in order. -/
theorem stage3_evenCells_anchors : stage3EvenCells.map Prod.fst = stage3Anchors := by
  decide

/-- **All-oddness fails on every candidate**: the listed cell lies on the loop and its stage-3 symbol is even. -/
theorem stage3_component_even_cell : ∀ pr : Cell × Cell, pr ∈ stage3EvenCells → pr.2 ∈ loopCells pr.1 ∧ parity (lapIter 3 blank pr.2) = 0 := by
  intro pr hpr
  rw [lapIter_three_blank]
  exact (by decide : ∀ pr : Cell × Cell, pr ∈ stage3EvenCells →
    pr.2 ∈ loopCells pr.1 ∧ parity (blankStage3 pr.2) = 0) pr hpr

/-- Every cell of an inner loop is visited at stage 3. -/
theorem stage3_inner_visited : ∀ c : Cell, c ∈ stage3InnerAnchors → ∀ w : Cell, w ∈ loopCells c → visitedIter 3 blank emptyVisited w = true := by
  intro c hc w hw
  exact (visitedIter_three_blank w).mpr ((by decide : ∀ c : Cell, c ∈ stage3InnerAnchors → ∀ w : Cell,
    w ∈ loopCells c → w ∈ blankCore ∨ w ∈ blankRing) c hc w hw)

/-- **Visitedness fails on every outer loop**: its listed even cell is unvisited at stage 3. -/
theorem stage3_outer_unvisited_cell : ∀ pr : Cell × Cell, pr ∈ stage3EvenCells → pr.1 ∈ stage3OuterAnchors → visitedIter 3 blank emptyVisited pr.2 = false := by
  intro pr hpr hout
  exact Bool.eq_false_iff.mpr (fun h => (by decide : ∀ pr : Cell × Cell, pr ∈ stage3EvenCells →
    pr.1 ∈ stage3OuterAnchors → ¬ (pr.2 ∈ blankCore ∨ pr.2 ∈ blankRing)) pr hpr hout
      ((visitedIter_three_blank pr.2).mp h))

/-- **Current-curve exclusion fails on every inner loop**: its listed even cell is a cell of Γ₃. -/
theorem stage3_inner_gamma_cell : ∀ pr : Cell × Cell, pr ∈ stage3EvenCells → pr.1 ∈ stage3InnerAnchors → GammaCell (lapIter 3 blank) pr.2 := by
  intro pr hpr hin
  exact (gammaCell_stage3_iff pr.2).mpr ((by decide : ∀ pr : Cell × Cell, pr ∈ stage3EvenCells →
    pr.1 ∈ stage3InnerAnchors → pr.2 ∈ blankCore) pr hpr hin)

/-- No cell of an outer loop is a cell of Γ₃. -/
theorem stage3_outer_off_gamma : ∀ c : Cell, c ∈ stage3OuterAnchors → ∀ w : Cell, w ∈ loopCells c → ¬ GammaCell (lapIter 3 blank) w := by
  intro c hc w hw h
  exact (by decide : ∀ c : Cell, c ∈ stage3OuterAnchors → ∀ w : Cell, w ∈ loopCells c → ¬ w ∈ blankCore)
    c hc w hw ((gammaCell_stage3_iff w).mp h)

/-- **The corners, explicitly**: the listed cell lies on the loop, is visited, and its neighbours on the two listed
adjacent sides are unvisited. -/
theorem stage3_component_corner : ∀ t : Cell × Cell × Side × Side, t ∈ stage3CornerCells → t.2.1 ∈ loopCells t.1 ∧ visitedIter 3 blank emptyVisited t.2.1 = true ∧ t.2.2.1 ≠ t.2.2.2 ∧ t.2.2.1 ≠ t.2.2.2.opposite ∧ visitedIter 3 blank emptyVisited (neighbour t.2.1 t.2.2.1) = false ∧ visitedIter 3 blank emptyVisited (neighbour t.2.1 t.2.2.2) = false := by
  have hV : visitedIter 3 blank emptyVisited = fun y => decide (y ∈ blankCore ∨ y ∈ blankRing) := by
    funext y
    show visitedIter 3 blank emptyVisited y = decide (y ∈ blankCore ∨ y ∈ blankRing)
    by_cases h : y ∈ blankCore ∨ y ∈ blankRing
    · rw [decide_eq_true h]
      exact (visitedIter_three_blank y).mpr h
    · rw [decide_eq_false h]
      exact Bool.eq_false_iff.mpr (fun h' => h ((visitedIter_three_blank y).mp h'))
  rw [hV]
  decide

/-- The listed corner cells are corner cells of the stage-3 visited set. -/
theorem stage3_component_corner_isCorner : ∀ t : Cell × Cell × Side × Side, t ∈ stage3CornerCells → IsCornerCell (visitedIter 3 blank emptyVisited) t.2.1 := by
  intro t ht
  obtain ⟨_, h1, h2, h3, h4, h5⟩ := stage3_component_corner t ht
  exact isCornerCell_of_absent_pair _ _ _ _ h1 h2 h3 h4 h5

/-- Every anchor is listed with a corner cell or as corner-free. -/
theorem stage3_corner_classified : ∀ c : Cell, c ∈ stage3Anchors → c ∈ stage3CornerCells.map (fun t => t.1) ∨ c ∈ stage3CornerFreeAnchors := by
  decide

/-- The corner-free loops contain no corner cell of the stage-3 visited set. -/
theorem stage3_cornerFree : ∀ c : Cell, c ∈ stage3CornerFreeAnchors → ∀ w : Cell, w ∈ loopCells c → ¬ IsCornerCell (visitedIter 3 blank emptyVisited) w := by
  intro c hc w hw h
  exact (by decide : ∀ c : Cell, c ∈ stage3CornerFreeAnchors → ∀ w : Cell, w ∈ loopCells c → ¬ w ∈ stage3Corners)
    c hc w hw ((stage3_corner_iff w).mp h)

end TurmiteLean.Parity
