import TurmiteLean.Highways.PlateauExteriorPathVisits.NoRepetition
import TurmiteLean.Highways.PlateauExteriorMatching.ExteriorMatching

/-!
# Exact visit counts of the exterior first-return paths at gap three: the exact cover of a curve outside the block by four first returns (new module)

New in the M2 milestone of 2026-12-17 on the exact visit counts of the exterior first-return paths at gap three. It
formalises step 5a of §6.6 of the report `docs/m2_exterior_matching_report.md` (outside the block, the curve of the
eight boundary ports is the union of the traces of four first returns, and traces of distinct pairs share no
half-edge) together with the uniqueness part of step 5b, paper reasoning until this module. It imports the sibling
module `NoRepetition` and `TurmiteLean.Highways.PlateauExteriorMatching.ExteriorMatching`; nothing of the return theory.
It changes no existing module.

**Setting.** T is an arbitrary tiling and c a cell, with the block `blockCells c` and its eight boundary ports
`boundaryPort c i`. Four first returns are given by start indices s a, end indices t a and lengths n a, a : Fin 4
(hret), one direction per unordered pair: the path a runs from `boundaryPort c (s a)` to `boundaryPort c (t a)`.
hcover says that each of the eight indices is a start or an end of a path; hdist that the start of each path is
neither the start nor the end of another path; hr that a half-edge r is curve-connected in T to all eight boundary
half-edges. The states are those of `NoRepetition`: an index k < n a stands for the tile arc from the state at k to its
tile mate, and the returning index n a is not counted.

**What is proved.** For every half-edge z whose cell lies outside the block: z is curve-connected to r exactly when,
for some path a and some k < n a, z is the state at k or its tile mate (`boundary_curve_iff_on_four_paths`, B1, from
hret, hcover and hr); a pair (a, k) with that property is unique (`boundary_path_and_index_unique`, B2, from hret and
hdist alone); together, every such z on the curve is covered by exactly one pair (`boundary_curve_exact_cover`, B3). A
first return from a boundary port determines its length and its end port (`boundary_first_return_unique`, B4). Nothing
here says that every half-edge is a state, nor that the four paths visit disjoint sets of cells.

**How.** B1, forward: by induction on the connection in T from one boundary half-edge (the helper
`block_or_trace_of_connected`), every half-edge reached has its cell in the block or lies on the trace (`OnTrace`) of a
chosen return. A cross step out of the block starts at a port whose cross partner leaves the block, which is a boundary
port (`boundaryPort_iff_cross_outside`), hence by hcover an end of a chosen return, and `onTrace_cross` keeps the
trace; a tile-mate step at a cell outside the block stays on the trace (`onTrace_internal`). Outside the block both end
alternatives of `OnTrace` are excluded, which leaves a state or its tile mate. B1, backward: the trajectory itself
connects the start half-edge to each of its states (the helper `curveConnected_trajectory`, from `connected_power`). B2:
two different paths have disjoint traces (`boundary_traces_disjoint`, with hdist); within one path A4
(`firstReturn_arc_index_unique`). B3 combines B1 and B2. B4 is `firstReturn_unique` with `boundaryPort_injective`. No
finiteness, plane, cycle or termination premise is used.

**Inherited, not reproved.** `trajectory`, `FirstReturn`, `OnTrace`, `onTrace_cross`, `onTrace_internal` and
`firstReturn_unique` (`SegmentExtraction`); `blockCells`, `boundaryHalfEdge`, `boundaryPort`, `blockCells_contains_iff`,
`boundaryHalfEdge_cell_mem`, `boundaryPort_iff_cross_outside` and `boundaryPort_injective` (`BlockPorts`);
`boundary_traces_disjoint` (`ExteriorMatching`); `FourArcBlock` (`FourArcLoop`); `Configuration.CurveConnected` and
`Configuration.curve_equivalence` (`TilingConnectivity`) with the constructors of `AlternatingGraph.Connected`,
`AlternatingGraph.connected_trans` and `AlternatingGraph.connected_power`; A4 of the sibling module `NoRepetition`.

**General.** For every tiling and every cell, under the displayed hypotheses only. Nothing here asserts that a
configuration with given properties exists.
-/

namespace TurmiteLean.Highways.PlateauExteriorPathVisits
open PlateauFourArcReduction PlateauExteriorMatching

/-- A trajectory is curve-connected in its tiling to its start half-edge at every index. -/
private theorem curveConnected_trajectory (T : Configuration) (g : LatticeHalfEdge) (k : Nat) :
    T.CurveConnected g (SegmentExtraction.trajectory T g k) :=
  T.curveGraph.connected_trans (AlternatingGraph.Connected.refl (G := T.curveGraph) g).segment
    (T.curveGraph.connected_power (cross g) k)

/-- Along a connection from a block half-edge, each half-edge has its cell in the block or lies on a chosen trace. -/
private theorem block_or_trace_of_connected (T : Configuration) (c : Cell) (s t : Fin 4 → Fin 8) (n : Fin 4 → Nat)
    (hret : ∀ a : Fin 4, SegmentExtraction.FirstReturn T (blockCells c) (boundaryPort c (s a)) (boundaryPort c (t a))
      (n a))
    (hcover : ∀ i : Fin 8, ∃ a : Fin 4, i = s a ∨ i = t a) (b w : LatticeHalfEdge)
    (hb : (blockCells c).Contains b.cell) (hbw : T.CurveConnected b w) :
    (blockCells c).Contains w.cell ∨
      ∃ a : Fin 4, SegmentExtraction.OnTrace T (blockCells c) (boundaryPort c (s a)) (boundaryPort c (t a)) (n a) w := by
  induction hbw with
  | refl => exact Or.inl hb
  | @segment y _ ih =>
    show (blockCells c).Contains (cross y).cell ∨
      ∃ a : Fin 4, SegmentExtraction.OnTrace T (blockCells c) (boundaryPort c (s a)) (boundaryPort c (t a)) (n a)
        (cross y)
    rcases ih with hy | ⟨a, ha⟩
    · by_cases hx : (blockCells c).Contains (cross y).cell
      · exact Or.inl hx
      · obtain ⟨i, hi⟩ := (boundaryPort_iff_cross_outside c ⟨⟨y.cell, hy⟩, y.side⟩).mp hx
        have hyi : y = (blockCells c).global (boundaryPort c i) := congrArg (blockCells c).global hi
        obtain ⟨a, ha | ha⟩ := hcover i
        · rw [ha] at hyi
          exact Or.inr ⟨a, SegmentExtraction.onTrace_cross T (blockCells c) (hret a) (Or.inl hyi)⟩
        · rw [ha] at hyi
          exact Or.inr ⟨a, SegmentExtraction.onTrace_cross T (blockCells c) (hret a) (Or.inr (Or.inl hyi))⟩
    · exact Or.inr ⟨a, SegmentExtraction.onTrace_cross T (blockCells c) (hret a) ha⟩
  | @repairing y _ ih =>
    show (blockCells c).Contains (T.internal y).cell ∨
      ∃ a : Fin 4, SegmentExtraction.OnTrace T (blockCells c) (boundaryPort c (s a)) (boundaryPort c (t a)) (n a)
        (T.internal y)
    rcases ih with hy | ⟨a, ha⟩
    · exact Or.inl hy
    · by_cases hy : (blockCells c).Contains y.cell
      · exact Or.inl hy
      · exact Or.inr ⟨a, SegmentExtraction.onTrace_internal T (blockCells c) (hret a) ha hy⟩

/-- **The curve outside the block is the four paths.** For any tiling T and cell c, four first returns from the
boundary ports s a to the boundary ports t a (a : Fin 4) whose starts and ends exhaust the eight boundary ports, and a
half-edge r curve-connected to the eight boundary half-edges: a half-edge z with its cell outside the block is
curve-connected to r exactly when, for some path a and some index k below its length, z is the state at k of that path
or the tile mate of that state. -/
theorem boundary_curve_iff_on_four_paths (T : Configuration) (c : Cell) (s t : Fin 4 → Fin 8) (n : Fin 4 → Nat)
    (hret : ∀ a : Fin 4, SegmentExtraction.FirstReturn T (blockCells c) (boundaryPort c (s a)) (boundaryPort c (t a))
      (n a))
    (hcover : ∀ i : Fin 8, ∃ a : Fin 4, i = s a ∨ i = t a) (r : LatticeHalfEdge)
    (hr : ∀ i : Fin 8, T.CurveConnected r (boundaryHalfEdge c i)) (z : LatticeHalfEdge)
    (hz : ¬ FourArcBlock c z.cell) :
    T.CurveConnected r z ↔ ∃ a : Fin 4, ∃ k : Nat, k < n a ∧
      (z = SegmentExtraction.trajectory T ((blockCells c).global (boundaryPort c (s a))) k ∨
        z = T.internal (SegmentExtraction.trajectory T ((blockCells c).global (boundaryPort c (s a))) k)) := by
  constructor
  · intro hrz
    have hbz : T.CurveConnected (boundaryHalfEdge c 0) z :=
      (Configuration.curve_equivalence T).trans ((Configuration.curve_equivalence T).symm (hr 0)) hrz
    have hzout : ¬ (blockCells c).Contains z.cell := fun hin => hz ((blockCells_contains_iff c z.cell).mp hin)
    rcases block_or_trace_of_connected T c s t n hret hcover (boundaryHalfEdge c 0) z
        (boundaryHalfEdge_cell_mem c 0) hbz with hin | ⟨a, ha⟩
    · exact absurd hin hzout
    · rcases ha with he | he | ⟨k, hk, hzk⟩
      · rw [he] at hzout
        exact absurd (boundaryPort c (s a)).cell.property hzout
      · rw [he] at hzout
        exact absurd (boundaryPort c (t a)).cell.property hzout
      · exact ⟨a, k, hk, hzk⟩
  · rintro ⟨a, k, _, hzk⟩
    have hstart : T.CurveConnected r ((blockCells c).global (boundaryPort c (s a))) := hr (s a)
    have htraj := (Configuration.curve_equivalence T).trans hstart (curveConnected_trajectory T _ k)
    rcases hzk with rfl | rfl
    · exact htraj
    · exact htraj.repairing

/-- **One path and one arc index.** For any tiling T and cell c, four first returns from the boundary ports s a to
the boundary ports t a such that no start is the start or the end of another path: if a half-edge z is the state at k
of the path a or its tile mate, with k below the length of a, and also the state at l of the path b or its tile mate,
with l below the length of b, then a = b and k = l. -/
theorem boundary_path_and_index_unique (T : Configuration) (c : Cell) (s t : Fin 4 → Fin 8) (n : Fin 4 → Nat)
    (hret : ∀ a : Fin 4, SegmentExtraction.FirstReturn T (blockCells c) (boundaryPort c (s a)) (boundaryPort c (t a))
      (n a))
    (hdist : ∀ a b : Fin 4, a ≠ b → s b ≠ s a ∧ s b ≠ t a) (z : LatticeHalfEdge) (a b : Fin 4) (k l : Nat)
    (hk : k < n a) (hl : l < n b)
    (hza : z = SegmentExtraction.trajectory T ((blockCells c).global (boundaryPort c (s a))) k ∨
      z = T.internal (SegmentExtraction.trajectory T ((blockCells c).global (boundaryPort c (s a))) k))
    (hzb : z = SegmentExtraction.trajectory T ((blockCells c).global (boundaryPort c (s b))) l ∨
      z = T.internal (SegmentExtraction.trajectory T ((blockCells c).global (boundaryPort c (s b))) l)) :
    a = b ∧ k = l := by
  by_cases hab : a = b
  · rw [← hab] at hl hzb
    exact ⟨hab, firstReturn_arc_index_unique T (blockCells c) (boundaryPort c (s a)) (boundaryPort c (t a)) (n a)
      (hret a) k l hk hl z hza hzb⟩
  · exact ((boundary_traces_disjoint T c (s a) (t a) (s b) (t b) (n a) (n b) (hret a) (hret b) (hdist a b hab).1
      (hdist a b hab).2 z) ⟨Or.inr (Or.inr ⟨k, hk, hza⟩), Or.inr (Or.inr ⟨l, hl, hzb⟩)⟩).elim

/-- **The exact cover.** Under the hypotheses of `boundary_curve_iff_on_four_paths` and of
`boundary_path_and_index_unique`: every half-edge z with its cell outside the block and curve-connected to r is the
state at k of the path a or its tile mate, for some a and some k below the length of a, and every pair (b, l) with that
property, l below the length of b, equals (a, k). -/
theorem boundary_curve_exact_cover (T : Configuration) (c : Cell) (s t : Fin 4 → Fin 8) (n : Fin 4 → Nat)
    (hret : ∀ a : Fin 4, SegmentExtraction.FirstReturn T (blockCells c) (boundaryPort c (s a)) (boundaryPort c (t a))
      (n a))
    (hcover : ∀ i : Fin 8, ∃ a : Fin 4, i = s a ∨ i = t a) (hdist : ∀ a b : Fin 4, a ≠ b → s b ≠ s a ∧ s b ≠ t a)
    (r : LatticeHalfEdge) (hr : ∀ i : Fin 8, T.CurveConnected r (boundaryHalfEdge c i)) (z : LatticeHalfEdge)
    (hz : ¬ FourArcBlock c z.cell) (hzr : T.CurveConnected r z) :
    ∃ a : Fin 4, ∃ k : Nat,
      (k < n a ∧ (z = SegmentExtraction.trajectory T ((blockCells c).global (boundaryPort c (s a))) k ∨
        z = T.internal (SegmentExtraction.trajectory T ((blockCells c).global (boundaryPort c (s a))) k))) ∧
      ∀ (b : Fin 4) (l : Nat), l < n b →
        (z = SegmentExtraction.trajectory T ((blockCells c).global (boundaryPort c (s b))) l ∨
          z = T.internal (SegmentExtraction.trajectory T ((blockCells c).global (boundaryPort c (s b))) l)) →
        b = a ∧ l = k := by
  obtain ⟨a, k, hk, hza⟩ := (boundary_curve_iff_on_four_paths T c s t n hret hcover r hr z hz).mp hzr
  exact ⟨a, k, ⟨hk, hza⟩, fun b l hl hzb => boundary_path_and_index_unique T c s t n hret hdist z b a l k hl hk hzb hza⟩

/-- **A boundary first return is unique.** For any tiling T and cell c, two first returns from the same boundary port
i, ending at the boundary ports k and k′, have the same length and k = k′. -/
theorem boundary_first_return_unique (T : Configuration) (c : Cell) (i k k' : Fin 8) (n m : Nat)
    (h₁ : SegmentExtraction.FirstReturn T (blockCells c) (boundaryPort c i) (boundaryPort c k) n)
    (h₂ : SegmentExtraction.FirstReturn T (blockCells c) (boundaryPort c i) (boundaryPort c k') m) :
    n = m ∧ k = k' := by
  obtain ⟨hnm, hkk⟩ := SegmentExtraction.firstReturn_unique T (blockCells c) h₁ h₂
  exact ⟨hnm, boundaryPort_injective c k k' hkk⟩

#print axioms boundary_curve_iff_on_four_paths
#print axioms boundary_path_and_index_unique
#print axioms boundary_curve_exact_cover
#print axioms boundary_first_return_unique

end TurmiteLean.Highways.PlateauExteriorPathVisits
