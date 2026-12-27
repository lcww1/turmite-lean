import TurmiteLean.Highways.PlateauExteriorPathVisits.ExactCover
import TurmiteLean.Parity.Lap

/-!
# Exact visit counts of the exterior first-return paths at gap three: the visit count as a sum of four filter lengths (new module)

New in the M2 milestone of 2026-12-17 on the exact visit counts of the exterior first-return paths at gap three. It
formalises the counting part of step 5b of §6.6 of the report `docs/m2_exterior_matching_report.md` (the four paths
pass a cell outside the block exactly as many times as that cell has tile arcs on the curve), paper reasoning until
this module, in a form that serves both pairings. It imports the sibling module `ExactCover` and
`TurmiteLean.Parity.Lap`; nothing of the return theory (no lap, history label or gap). It changes no existing module.

**Setting.** σ is an arbitrary symbol field, with tiling `tiling σ` and origin curve `OnGamma σ`; c, s, t, n, hret,
hcover and hdist are as in `ExactCover`, the four first returns taken in `tiling σ`; hΓ says that the eight boundary
half-edges of the block lie on the origin curve. The conventions are those of `NoRepetition`: state zero is the cross
partner of the start half-edge, the returning index is not counted, one index stands for one tile arc, and each
unordered pair is taken in one direction.

**What is proved.** For every tiling T, half-edge g, length n and cell x, the number of indices k < n whose state lies
at x equals the number of k whose state or its tile mate is the half-edge of x on its first entry side, plus the number
for the second entry side (`trajectory_visits_split_by_entry_sides`, C1): a state at x lies on one tile arc of x, and
that arc carries exactly one entry side. For every half-edge z with its cell outside the block, the four numbers of
indices k < n a whose state or its tile mate is z add up to `gammaIndicator σ z`, one on the curve and zero off it
(`exterior_side_multiplicity`, C2). For every cell x outside the block, `visitCount σ x` equals the sum over the four
paths of the numbers of indices k < n a whose state lies at x (`exterior_path_visits_eq_visitCount`, C3). The count is
exact: each entry side of x on the curve contributes one, also when both visits lie on one path, and a side off the
curve contributes zero; every cell outside the block is covered, the reflected block included.

**How.** C1: the helper `filter_length_split` splits a filter length over a list into two disjoint filters; the
pointwise split `arc_side_split` reads the two half-edges of the arc of a state through `on_arc_iff` and `off_arc`,
and the table `entry_arc_split` (sixteen cases of colour, tile and side, by `decide`) shows that exactly one entry side
lies on that arc. C2: on the curve, the exact cover (B3) gives one pair (a, k) and uniqueness for every other pair, so
one filter has length one and three have length zero (`filter_range_length_one`, `filter_range_length_zero`,
`sum_four_of_unique`, `sum_four_eq_one`, `fin4_cases`); off the curve, the backward direction of B1 leaves every filter
empty (`sum_four_of_none`). C3: `visitCount` is by definition the sum of the indicators of the two entry sides
(`rfl`); C1 on each path and C2 at the two entry sides give the equation by rewriting and `add_four_pairs`.

**Inherited, not reproved.** `visitCount`, `gammaIndicator`, `gammaIndicator_of`, `gammaIndicator_of_not` and
`OnGamma` (`Parity.Lap`); `entryPair`, `SymbolField` and `tiling` (`Parity.Symbols`); `axisEdge`
(`Parity.Certificate`); `oddColour` and `Tile.mate` (`TruchetTiles`); `HalfEdge.mk.injEq`; B1 and B3 of `ExactCover`;
from Lean's core library `List.filter_cons_of_pos`, `List.filter_cons_of_neg`, `List.filter_append`,
`List.filter_eq_nil_iff`, `List.range_succ`, `List.length_cons`, `List.length_append`, `List.length_nil`,
`List.mem_range`, `decide_eq_true`, `decide_eq_true_iff`, `of_decide_eq_true` and `Nat.not_lt_zero`, with `omega` and
`decide`.

**General.** For every symbol field and every cell, under the displayed hypotheses only; nothing here concerns laps.
Nothing here asserts that a configuration with given properties exists.
-/

namespace TurmiteLean.Highways.PlateauExteriorPathVisits
open TurmiteLean.Parity PlateauFourArcReduction PlateauExteriorMatching

/-- Of the two entry sides of a cell, exactly one lies on the tile arc of a given side (sixteen cases). -/
private theorem entry_arc_split (odd : Bool) (t : Tile) (s : Side) :
    (((entryPair odd).1 = s ∨ (entryPair odd).1 = t.mate s) ∨ ((entryPair odd).2 = s ∨ (entryPair odd).2 = t.mate s)) ∧
      ¬ (((entryPair odd).1 = s ∨ (entryPair odd).1 = t.mate s) ∧
        ((entryPair odd).2 = s ∨ (entryPair odd).2 = t.mate s)) := by
  cases odd <;> cases t <;> cases s <;> decide

/-- At the cell of w, a half-edge is w or its tile mate exactly when its side is the side of w or the mate side. -/
private theorem on_arc_iff (T : Configuration) (w : LatticeHalfEdge) (x : Cell) (e : Side) (hx : w.cell = x) :
    ((⟨x, e⟩ : LatticeHalfEdge) = w ∨ (⟨x, e⟩ : LatticeHalfEdge) = T.internal w) ↔
      (e = w.side ∨ e = (T x).mate w.side) := by
  obtain ⟨y, s⟩ := w
  change y = x at hx
  rw [← hx]
  show ((⟨y, e⟩ : LatticeHalfEdge) = ⟨y, s⟩ ∨ (⟨y, e⟩ : LatticeHalfEdge) = ⟨y, (T y).mate s⟩) ↔
    (e = s ∨ e = (T y).mate s)
  rw [HalfEdge.mk.injEq, HalfEdge.mk.injEq]
  exact ⟨fun h => h.imp And.right And.right, fun h => h.imp (And.intro rfl) (And.intro rfl)⟩

/-- A half-edge at another cell is neither w nor its tile mate. -/
private theorem off_arc (T : Configuration) (w : LatticeHalfEdge) (x : Cell) (e : Side) (hx : w.cell ≠ x) :
    ¬ ((⟨x, e⟩ : LatticeHalfEdge) = w ∨ (⟨x, e⟩ : LatticeHalfEdge) = T.internal w) := by
  rintro (h | h)
  · exact hx (congrArg HalfEdge.cell h).symm
  · exact hx (congrArg HalfEdge.cell h).symm

/-- A half-edge lies at x exactly when an entry side of x is on its arc, and the two entry sides never both are. -/
private theorem arc_side_split (T : Configuration) (w : LatticeHalfEdge) (x : Cell) :
    (w.cell = x ↔
      (((⟨x, (entryPair (oddColour x)).1⟩ : LatticeHalfEdge) = w ∨
          (⟨x, (entryPair (oddColour x)).1⟩ : LatticeHalfEdge) = T.internal w) ∨
        ((⟨x, (entryPair (oddColour x)).2⟩ : LatticeHalfEdge) = w ∨
          (⟨x, (entryPair (oddColour x)).2⟩ : LatticeHalfEdge) = T.internal w))) ∧
      ¬ (((⟨x, (entryPair (oddColour x)).1⟩ : LatticeHalfEdge) = w ∨
          (⟨x, (entryPair (oddColour x)).1⟩ : LatticeHalfEdge) = T.internal w) ∧
        ((⟨x, (entryPair (oddColour x)).2⟩ : LatticeHalfEdge) = w ∨
          (⟨x, (entryPair (oddColour x)).2⟩ : LatticeHalfEdge) = T.internal w)) := by
  by_cases hx : w.cell = x
  · rw [on_arc_iff T w x _ hx, on_arc_iff T w x _ hx]
    have hs := entry_arc_split (oddColour x) (T x) w.side
    exact ⟨⟨fun _ => hs.1, fun _ => hx⟩, hs.2⟩
  · exact ⟨⟨fun h => absurd h hx, fun h => h.elim (fun h₁ => absurd h₁ (off_arc T w x _ hx))
      (fun h₂ => absurd h₂ (off_arc T w x _ hx))⟩, fun h => off_arc T w x _ hx h.1⟩

/-- A filter length over a list splits into two disjoint filters whose union is the first filter. -/
private theorem filter_length_split {α : Type} (L : List α) (f g h : α → Bool)
    (hsplit : ∀ a, f a = true ↔ g a = true ∨ h a = true) (hdisj : ∀ a, ¬ (g a = true ∧ h a = true)) :
    (L.filter f).length = (L.filter g).length + (L.filter h).length := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    by_cases hg : g a = true
    · have hf : f a = true := (hsplit a).mpr (Or.inl hg)
      have hh : ¬ h a = true := fun hh => hdisj a ⟨hg, hh⟩
      rw [List.filter_cons_of_pos hf, List.filter_cons_of_pos hg, List.filter_cons_of_neg hh, List.length_cons,
        List.length_cons, ih]
      omega
    · by_cases hh : h a = true
      · have hf : f a = true := (hsplit a).mpr (Or.inr hh)
        rw [List.filter_cons_of_pos hf, List.filter_cons_of_neg hg, List.filter_cons_of_pos hh, List.length_cons,
          List.length_cons, ih]
        omega
      · have hf : ¬ f a = true := fun hf => ((hsplit a).mp hf).elim hg hh
        rw [List.filter_cons_of_neg hf, List.filter_cons_of_neg hg, List.filter_cons_of_neg hh, ih]

/-- A filter over the indices below m that no index satisfies is empty. -/
private theorem filter_range_length_zero (f : Nat → Bool) (m : Nat) (h : ∀ i, i < m → ¬ f i = true) :
    ((List.range m).filter f).length = 0 :=
  (congrArg List.length (List.filter_eq_nil_iff.mpr fun i hi => h i (List.mem_range.mp hi))).trans List.length_nil

/-- A filter over the indices below m that exactly one index k < m satisfies has length one. -/
private theorem filter_range_length_one (f : Nat → Bool) (m k : Nat) (hk : k < m) (hf : f k = true)
    (huniq : ∀ i, i < m → f i = true → i = k) : ((List.range m).filter f).length = 1 := by
  induction m with
  | zero => exact absurd hk (Nat.not_lt_zero k)
  | succ m ih =>
    rw [List.range_succ, List.filter_append, List.length_append]
    by_cases hkm : k = m
    · have hfm : f m = true := hkm ▸ hf
      have hzero := filter_range_length_zero f m (fun i hi hfi => absurd (huniq i (by omega) hfi) (by omega))
      have hlast : ([m].filter f).length = 1 := by
        rw [List.filter_cons_of_pos hfm]
        rfl
      omega
    · have hfm : ¬ f m = true := fun hfm => hkm (huniq m (by omega) hfm).symm
      have hfirst := ih (by omega) (fun i hi hfi => huniq i (by omega) hfi)
      have hlast : ([m].filter f).length = 0 := by
        rw [List.filter_cons_of_neg hfm]
        rfl
      omega

/-- A statement about the four path indices holds when it holds at 0, 1, 2 and 3. -/
private theorem fin4_cases (P : Fin 4 → Prop) (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) : ∀ a : Fin 4, P a := by
  intro a
  rcases a with ⟨_ | _ | _ | _ | m, hm⟩
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact absurd hm (by omega)

/-- Four numbers of which one is one and the other three are zero add up to one. -/
private theorem sum_four_eq_one (g : Fin 4 → Nat) (a : Fin 4) (ha : g a = 1) (hb : ∀ b : Fin 4, b ≠ a → g b = 0) :
    g 0 + g 1 + g 2 + g 3 = 1 := by
  revert ha hb
  revert a
  apply fin4_cases
  · intro ha hb
    have h1 := hb 1 (by decide)
    have h2 := hb 2 (by decide)
    have h3 := hb 3 (by decide)
    omega
  · intro ha hb
    have h0 := hb 0 (by decide)
    have h2 := hb 2 (by decide)
    have h3 := hb 3 (by decide)
    omega
  · intro ha hb
    have h0 := hb 0 (by decide)
    have h1 := hb 1 (by decide)
    have h3 := hb 3 (by decide)
    omega
  · intro ha hb
    have h0 := hb 0 (by decide)
    have h1 := hb 1 (by decide)
    have h2 := hb 2 (by decide)
    omega

/-- Four filter lengths add up to one when exactly one pair of a path and an index below its length qualifies. -/
private theorem sum_four_of_unique (f : Fin 4 → Nat → Bool) (n : Fin 4 → Nat) (a : Fin 4) (k : Nat) (hk : k < n a)
    (hfk : f a k = true) (huniq : ∀ (b : Fin 4) (l : Nat), l < n b → f b l = true → b = a ∧ l = k) :
    ((List.range (n 0)).filter (f 0)).length + ((List.range (n 1)).filter (f 1)).length +
      ((List.range (n 2)).filter (f 2)).length + ((List.range (n 3)).filter (f 3)).length = 1 :=
  sum_four_eq_one (fun b => ((List.range (n b)).filter (f b)).length) a
    (filter_range_length_one (f a) (n a) k hk hfk fun l hl hfl => (huniq a l hl hfl).2)
    (fun b hb => filter_range_length_zero (f b) (n b) fun l hl hfl => hb (huniq b l hl hfl).1)

/-- Four filter lengths add up to zero when no pair of a path and an index below its length qualifies. -/
private theorem sum_four_of_none (f : Fin 4 → Nat → Bool) (n : Fin 4 → Nat)
    (hnone : ∀ (b : Fin 4) (l : Nat), l < n b → ¬ f b l = true) :
    ((List.range (n 0)).filter (f 0)).length + ((List.range (n 1)).filter (f 1)).length +
      ((List.range (n 2)).filter (f 2)).length + ((List.range (n 3)).filter (f 3)).length = 0 := by
  have h0 := filter_range_length_zero (f 0) (n 0) (hnone 0)
  have h1 := filter_range_length_zero (f 1) (n 1) (hnone 1)
  have h2 := filter_range_length_zero (f 2) (n 2) (hnone 2)
  have h3 := filter_range_length_zero (f 3) (n 3) (hnone 3)
  omega

/-- Two sums of four numbers regroup as four sums of pairs. -/
private theorem add_four_pairs (a b c d e f g h : Nat) :
    a + b + c + d + (e + f + g + h) = a + e + (b + f) + (c + g) + (d + h) := by
  omega

/-- **A visit at a cell splits by the two entry sides.** For every tiling T, half-edge g, length n and cell x: the
number of indices k < n at which the trajectory from g has its state at x equals the number of k at which the state or
its tile mate is the half-edge of x on its first entry side, plus the number of k for the second entry side. -/
theorem trajectory_visits_split_by_entry_sides (T : Configuration) (g : LatticeHalfEdge) (n : Nat) (x : Cell) :
    ((List.range n).filter fun k => decide ((SegmentExtraction.trajectory T g k).cell = x)).length =
      ((List.range n).filter fun k => decide (⟨x, (entryPair (oddColour x)).1⟩ = SegmentExtraction.trajectory T g k ∨
        ⟨x, (entryPair (oddColour x)).1⟩ = T.internal (SegmentExtraction.trajectory T g k))).length +
      ((List.range n).filter fun k => decide (⟨x, (entryPair (oddColour x)).2⟩ = SegmentExtraction.trajectory T g k ∨
        ⟨x, (entryPair (oddColour x)).2⟩ = T.internal (SegmentExtraction.trajectory T g k))).length := by
  apply filter_length_split
  · intro k
    rw [decide_eq_true_iff, decide_eq_true_iff, decide_eq_true_iff]
    exact (arc_side_split T (SegmentExtraction.trajectory T g k) x).1
  · intro k hk
    rw [decide_eq_true_iff, decide_eq_true_iff] at hk
    exact (arc_side_split T (SegmentExtraction.trajectory T g k) x).2 hk

/-- **The multiplicity of a half-edge outside the block.** For a symbol field σ, a cell c and four first returns in
the tiling of σ from the boundary ports s a to the boundary ports t a whose starts and ends exhaust the eight boundary
ports, no start being the start or the end of another path, with the eight boundary half-edges on the origin curve of
σ: for every half-edge z with its cell outside the block, the numbers of indices below the four lengths at which z is
the state or the tile mate of the state add up to one when z lies on the origin curve and to zero otherwise. -/
theorem exterior_side_multiplicity (σ : SymbolField) (c : Cell) (s t : Fin 4 → Fin 8) (n : Fin 4 → Nat)
    (hret : ∀ a : Fin 4, SegmentExtraction.FirstReturn (tiling σ) (blockCells c) (boundaryPort c (s a))
      (boundaryPort c (t a)) (n a))
    (hcover : ∀ i : Fin 8, ∃ a : Fin 4, i = s a ∨ i = t a) (hdist : ∀ a b : Fin 4, a ≠ b → s b ≠ s a ∧ s b ≠ t a)
    (hΓ : ∀ i : Fin 8, OnGamma σ (boundaryHalfEdge c i)) (z : LatticeHalfEdge) (hz : ¬ FourArcBlock c z.cell) :
    ((List.range (n 0)).filter fun k => decide (z = SegmentExtraction.trajectory (tiling σ)
        ((blockCells c).global (boundaryPort c (s 0))) k ∨ z = (tiling σ).internal (SegmentExtraction.trajectory
        (tiling σ) ((blockCells c).global (boundaryPort c (s 0))) k))).length +
      ((List.range (n 1)).filter fun k => decide (z = SegmentExtraction.trajectory (tiling σ)
        ((blockCells c).global (boundaryPort c (s 1))) k ∨ z = (tiling σ).internal (SegmentExtraction.trajectory
        (tiling σ) ((blockCells c).global (boundaryPort c (s 1))) k))).length +
      ((List.range (n 2)).filter fun k => decide (z = SegmentExtraction.trajectory (tiling σ)
        ((blockCells c).global (boundaryPort c (s 2))) k ∨ z = (tiling σ).internal (SegmentExtraction.trajectory
        (tiling σ) ((blockCells c).global (boundaryPort c (s 2))) k))).length +
      ((List.range (n 3)).filter fun k => decide (z = SegmentExtraction.trajectory (tiling σ)
        ((blockCells c).global (boundaryPort c (s 3))) k ∨ z = (tiling σ).internal (SegmentExtraction.trajectory
        (tiling σ) ((blockCells c).global (boundaryPort c (s 3))) k))).length = gammaIndicator σ z := by
  by_cases hg : OnGamma σ z
  · obtain ⟨a, k, ⟨hk, hza⟩, huniq⟩ :=
      boundary_curve_exact_cover (tiling σ) c s t n hret hcover hdist axisEdge hΓ z hz hg
    rw [gammaIndicator_of σ z hg]
    exact sum_four_of_unique (fun b l => decide (z = SegmentExtraction.trajectory (tiling σ)
        ((blockCells c).global (boundaryPort c (s b))) l ∨ z = (tiling σ).internal (SegmentExtraction.trajectory
        (tiling σ) ((blockCells c).global (boundaryPort c (s b))) l))) n a k hk (decide_eq_true hza)
      (fun b l hl hbl => huniq b l hl (of_decide_eq_true hbl))
  · rw [gammaIndicator_of_not σ z hg]
    exact sum_four_of_none (fun b l => decide (z = SegmentExtraction.trajectory (tiling σ)
        ((blockCells c).global (boundaryPort c (s b))) l ∨ z = (tiling σ).internal (SegmentExtraction.trajectory
        (tiling σ) ((blockCells c).global (boundaryPort c (s b))) l))) n
      (fun b l hl hbl => hg ((boundary_curve_iff_on_four_paths (tiling σ) c s t n hret hcover axisEdge hΓ z hz).mpr
        ⟨b, l, hl, of_decide_eq_true hbl⟩))

/-- **The exact visit count.** Under the hypotheses of `exterior_side_multiplicity`: for every cell x outside the
block, the visit count of x for σ equals the sum over the four paths of the number of indices below the path length at
which the state lies at x. -/
theorem exterior_path_visits_eq_visitCount (σ : SymbolField) (c : Cell) (s t : Fin 4 → Fin 8) (n : Fin 4 → Nat)
    (hret : ∀ a : Fin 4, SegmentExtraction.FirstReturn (tiling σ) (blockCells c) (boundaryPort c (s a))
      (boundaryPort c (t a)) (n a))
    (hcover : ∀ i : Fin 8, ∃ a : Fin 4, i = s a ∨ i = t a) (hdist : ∀ a b : Fin 4, a ≠ b → s b ≠ s a ∧ s b ≠ t a)
    (hΓ : ∀ i : Fin 8, OnGamma σ (boundaryHalfEdge c i)) (x : Cell) (hx : ¬ FourArcBlock c x) :
    visitCount σ x =
      ((List.range (n 0)).filter fun k => decide ((SegmentExtraction.trajectory (tiling σ)
        ((blockCells c).global (boundaryPort c (s 0))) k).cell = x)).length +
      ((List.range (n 1)).filter fun k => decide ((SegmentExtraction.trajectory (tiling σ)
        ((blockCells c).global (boundaryPort c (s 1))) k).cell = x)).length +
      ((List.range (n 2)).filter fun k => decide ((SegmentExtraction.trajectory (tiling σ)
        ((blockCells c).global (boundaryPort c (s 2))) k).cell = x)).length +
      ((List.range (n 3)).filter fun k => decide ((SegmentExtraction.trajectory (tiling σ)
        ((blockCells c).global (boundaryPort c (s 3))) k).cell = x)).length := by
  have hv : visitCount σ x = gammaIndicator σ ⟨x, (entryPair (oddColour x)).1⟩ +
      gammaIndicator σ ⟨x, (entryPair (oddColour x)).2⟩ := rfl
  have e₁ := exterior_side_multiplicity σ c s t n hret hcover hdist hΓ ⟨x, (entryPair (oddColour x)).1⟩ hx
  have e₂ := exterior_side_multiplicity σ c s t n hret hcover hdist hΓ ⟨x, (entryPair (oddColour x)).2⟩ hx
  have c₀ := trajectory_visits_split_by_entry_sides (tiling σ) ((blockCells c).global (boundaryPort c (s 0))) (n 0) x
  have c₁ := trajectory_visits_split_by_entry_sides (tiling σ) ((blockCells c).global (boundaryPort c (s 1))) (n 1) x
  have c₂ := trajectory_visits_split_by_entry_sides (tiling σ) ((blockCells c).global (boundaryPort c (s 2))) (n 2) x
  have c₃ := trajectory_visits_split_by_entry_sides (tiling σ) ((blockCells c).global (boundaryPort c (s 3))) (n 3) x
  rw [hv, ← e₁, ← e₂, c₀, c₁, c₂, c₃]
  exact add_four_pairs _ _ _ _ _ _ _ _

#print axioms trajectory_visits_split_by_entry_sides
#print axioms exterior_side_multiplicity
#print axioms exterior_path_visits_eq_visitCount

end TurmiteLean.Highways.PlateauExteriorPathVisits
