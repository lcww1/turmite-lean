import TurmiteLean.Highways.PlateauFourArcReduction.CornerPotential

/-!
# Separation of two curves at a shared corner

`shared_corner_separation`: let T and U be tilings, let k be a `Fin 2` function on the grid corners whose values at the
two ends of a side differ exactly on the T-curve K of `b`, and let γ be a bit such that every cell where U differs from
T has a side with k = γ at both ends. If the sides of `b` and `y` have a common end B with k B = γ, and `b` and `y` lie
on different curves in U, then K and the U-curve F of `y` have no half-edge in common.

`exists_component_corner_potential` supplies such a function for the curve of any half-edge in any tiling.

**Scope.** No finiteness, orientation, axis or schedule is assumed. The changed cells need not meet one common curve,
and the cells of `b` and `y` may themselves be changed. The conclusion concerns half-edges: K and F may share cells and
corners.

**Route.** The `Fin 2` mark of one curve sums to zero over the sides of every cell, also when both arcs of the cell lie
on the curve (`component_mark_cell`), so `exists_corner_potential` gives the function. Take h in this way for the
U-curve of `b`, and let η be the value of h at the low end of `y`. Then h = η at both ends of every side of F.

* Every side of K has an end with k ≠ γ and h ≠ η. At `b` it is the end other than B, since k and h both change along
  `b`. `cross` keeps both ends of a side. At a tile-mate step of T (`mate_step`) either the shared corner is the witness
  and stays one, or it has k = γ; then both outer ends have k ≠ γ, no side of the cell has k = γ at both ends, the tile
  is unchanged and h takes the same value at the two outer ends.
* So no half-edge of F lies on K.

The local lemmas adapt private lemmas of `GeneralSeparation`, which is not imported.
-/

namespace TurmiteLean.Highways.PlateauRowZero
open PlateauFourArcReduction

/-! ## The potential of one curve -/

/-- A curve contains the tile mate of a side exactly when it contains the side. -/
private theorem connected_mate_iff (T : Configuration) (p : LatticeHalfEdge) (c : Cell) (s : Side) :
    T.CurveConnected p ⟨c, (T c).mate s⟩ ↔ T.CurveConnected p ⟨c, s⟩ := by
  constructor
  · intro h
    have h' : T.CurveConnected p (T.internal (T.internal ⟨c, s⟩)) := h.repairing
    rw [T.internal_involutive] at h'
    exact h'
  · intro h
    exact h.repairing

/-- A curve contains `cross z` exactly when it contains `z`. -/
private theorem connected_cross_iff (T : Configuration) (p z : LatticeHalfEdge) :
    T.CurveConnected p (cross z) ↔ T.CurveConnected p z := by
  constructor
  · intro h
    have h' : T.CurveConnected p (cross (cross z)) := h.segment
    rw [cross_involutive] at h'
    exact h'
  · intro h
    exact h.segment

/-- A mark that is constant on the two mate pairs of a tile sums to zero over the four sides. -/
private theorem component_mark_cell (t : Tile) (m : Side → Fin 2) (hm : ∀ s : Side, m (t.mate s) = m s) :
    m .north + m .east + m .south + m .west = 0 := by
  have hn := hm .north
  have hs := hm .south
  cases t <;> simp only [Tile.mate] at hn hs <;> revert hn hs <;> generalize m .north = n <;>
    generalize m .east = e <;> generalize m .south = s <;> generalize m .west = w <;> revert n e s w <;> decide

/-- **The potential of one curve.** For every curve of a tiling there is a `Fin 2` function on the corners whose values
at the two ends of a side differ exactly when the side is on the curve. -/
theorem exists_component_corner_potential (T : Configuration) (b : LatticeHalfEdge) :
    ∃ k : Cell → Fin 2, ∀ z : LatticeHalfEdge,
      k (cornerLow z) ≠ k (cornerHigh z) ↔ T.CurveConnected b z := by
  classical
  let μ : LatticeHalfEdge → Fin 2 := fun z => if T.CurveConnected b z then 1 else 0
  have hone : ∀ z, T.CurveConnected b z → μ z = 1 := fun z hz => ite_eq_left hz
  have hzero : ∀ z, ¬ T.CurveConnected b z → μ z = 0 := fun z hz => ite_eq_right hz
  have hcongr : ∀ z z', (T.CurveConnected b z ↔ T.CurveConnected b z') → μ z = μ z' := by
    intro z z' h
    by_cases hz : T.CurveConnected b z
    · rw [hone z hz, hone z' (h.mp hz)]
    · rw [hzero z hz, hzero z' (fun h' => hz (h.mpr h'))]
  obtain ⟨k, hk⟩ := exists_corner_potential μ (fun z => hcongr _ _ (connected_cross_iff T b z))
    (fun x => component_mark_cell (T x) (fun s => μ ⟨x, s⟩) (fun s => hcongr _ _ (connected_mate_iff T b x s)))
  have table : ∀ u v : Fin 2, (u + v = 1 → u ≠ v) ∧ (u + v = 0 → u = v) := by decide
  refine ⟨k, fun z => ⟨fun hne => ?_, fun hz => (table _ _).1 ((hk z).trans (hone z hz))⟩⟩
  exact Classical.byContradiction fun hz => hne ((table _ _).2 ((hk z).trans (hzero z hz)))

/-! ## The witness along the old curve -/

/-- **The step across a tile.** Let k change along two mated sides s and t.mate s of a cell. Suppose that either some
side of the cell has k = γ at both ends, or h changes along both of the two sides or along neither. Then an end of s with
k ≠ γ and h ≠ η gives such an end of t.mate s. -/
private theorem mate_step (k h : Cell → Fin 2) (γ η : Fin 2) (c : Cell) (t : Tile) (s : Side)
    (k₁ : k (cornerLow ⟨c, s⟩) ≠ k (cornerHigh ⟨c, s⟩))
    (k₂ : k (cornerLow ⟨c, t.mate s⟩) ≠ k (cornerHigh ⟨c, t.mate s⟩))
    (hc : (∃ r : Side, k (cornerLow ⟨c, r⟩) = γ ∧ k (cornerHigh ⟨c, r⟩) = γ) ∨
      (h (cornerLow ⟨c, s⟩) ≠ h (cornerHigh ⟨c, s⟩) ↔
        h (cornerLow ⟨c, t.mate s⟩) ≠ h (cornerHigh ⟨c, t.mate s⟩)))
    (hs : (k (cornerLow ⟨c, s⟩) ≠ γ ∧ h (cornerLow ⟨c, s⟩) ≠ η) ∨
      (k (cornerHigh ⟨c, s⟩) ≠ γ ∧ h (cornerHigh ⟨c, s⟩) ≠ η)) :
    (k (cornerLow ⟨c, t.mate s⟩) ≠ γ ∧ h (cornerLow ⟨c, t.mate s⟩) ≠ η) ∨
      (k (cornerHigh ⟨c, t.mate s⟩) ≠ γ ∧ h (cornerHigh ⟨c, t.mate s⟩) ≠ η) := by
  rcases hc with ⟨r, hr⟩ | hc
  · cases t <;> cases s <;> cases r <;> simp only [cornerLow, cornerHigh, Tile.mate] at * <;> grind
  · cases t <;> cases s <;> simp only [cornerLow, cornerHigh, Tile.mate] at * <;> grind

/-! ## The separation lemma -/

/-- **Separation at a shared corner.** Let the values of k at the two ends of a side differ exactly on the T-curve of
`b`, and let every cell where U differs from T have a side with k = γ at both ends. If the sides of `b` and `y` have a
common end with k = γ, and `b` and `y` are on different curves in U, then no half-edge of the T-curve of `b` is on the
U-curve of `y`. -/
theorem shared_corner_separation (T U : Configuration) (b y : LatticeHalfEdge)
    (k : Cell → Fin 2) (γ : Fin 2)
    (hk : ∀ z : LatticeHalfEdge, k (cornerLow z) ≠ k (cornerHigh z) ↔ T.CurveConnected b z)
    (hchange : ∀ c : Cell, U c ≠ T c → ∃ s : Side,
      k (cornerLow ⟨c, s⟩) = γ ∧ k (cornerHigh ⟨c, s⟩) = γ)
    (hcorner : ∃ B : Cell, (B = cornerLow b ∨ B = cornerHigh b) ∧
      (B = cornerLow y ∨ B = cornerHigh y) ∧ k B = γ)
    (hsep : ¬ U.CurveConnected b y) :
    ∀ z : LatticeHalfEdge, T.CurveConnected b z → ¬ U.CurveConnected y z := by
  obtain ⟨h, hh⟩ := exists_component_corner_potential U b
  -- h is constant along the U-curve of y.
  have hF : ∀ z, U.CurveConnected y z → h (cornerLow z) = h (cornerLow y) ∧ h (cornerHigh z) = h (cornerLow y) := by
    have hdouble : ∀ u v : Fin 2, u = v → u + v = 0 := by decide
    refine potential_constant_on_unmarked_component (fun z => h (cornerLow z) + h (cornerHigh z)) h (fun _ => rfl) U y
      (fun z hz => hdouble _ _ (Classical.byContradiction fun hne => ?_))
    exact hsep (U.curve_equivalence.trans ((hh z).mp hne) (U.curve_equivalence.symm hz))
  -- Every side of the T-curve of b has an end with k ≠ γ and h ≠ η.
  have key : ∀ z, T.CurveConnected b z →
      (k (cornerLow z) ≠ γ ∧ h (cornerLow z) ≠ h (cornerLow y)) ∨
        (k (cornerHigh z) ≠ γ ∧ h (cornerHigh z) ≠ h (cornerLow y)) := by
    intro z hz
    induction hz with
    | refl =>
      obtain ⟨B, hBb, hBy, hB⟩ := hcorner
      have kb := (hk b).mpr (.refl b)
      have hb := (hh b).mpr (.refl b)
      have hη : h B = h (cornerLow y) := by
        rcases hBy with e | e
        · rw [e]
        · rw [e]
          exact (hF y (.refl y)).2
      rw [← hη, ← hB]
      rcases hBb with e | e
      · right
        rw [e]
        exact ⟨kb.symm, hb.symm⟩
      · left
        rw [e]
        exact ⟨kb, hb⟩
    | @segment w _ ih =>
      obtain ⟨e₁, e₂⟩ := corner_ends_cross w
      show (k (cornerLow (cross w)) ≠ _ ∧ h (cornerLow (cross w)) ≠ _) ∨
        (k (cornerHigh (cross w)) ≠ _ ∧ h (cornerHigh (cross w)) ≠ _)
      rw [e₁, e₂]
      exact ih
    | @repairing w hw ih =>
      obtain ⟨c, s⟩ := w
      refine mate_step k h _ _ c (T c) s ((hk _).mpr hw) ((hk _).mpr hw.repairing) ?_ ih
      by_cases hc : U c = T c
      · right
        rw [hh, hh, ← hc, connected_mate_iff]
      · left
        exact hchange c hc
  intro z hz hzF
  rcases key z hz with hw | hw
  · exact hw.2 (hF z hzF).1
  · exact hw.2 (hF z hzF).2

end TurmiteLean.Highways.PlateauRowZero
