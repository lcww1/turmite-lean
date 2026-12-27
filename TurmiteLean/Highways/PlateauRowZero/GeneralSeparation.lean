import TurmiteLean.Highways.PlateauFourArcReduction.CornerPotential
import TurmiteLean.Parity.ContactPersistence

/-!
# The general separation lemma

`general_separation`: let T and U be tilings such that every cell where they differ has a side on the T-curve G of
`g`, and let x be a cell where they agree. If the T-curve K of ⟨x, b⟩ is not G, and ⟨x, a⟩ and ⟨x, b⟩ lie on different
curves both in T and in U, then the T-curve K of ⟨x, b⟩ and the U-curve F of ⟨x, a⟩ have no half-edge in common.

**Scope.** No finiteness, no axis, no schedule and no bound on the changed cells is assumed. The T-curve E of ⟨x, a⟩ may
be G itself, F need not contain `g`, and x may lie on G. The conclusion concerns half-edges: K and F may
share cells.

**Route.** Let Q be the U-curve of ⟨x, b⟩. The `Fin 2` mark of one curve of a tiling sums to zero over the sides of
every cell, also when both arcs of the cell lie on the curve (`component_mark_cell`), so it has a corner potential
(`exists_component_potential`): its two values at the ends of a side differ on the curve and agree off it, and it is
constant along every other curve. Take such potentials k for K and h for Q, with the value γ of k on G and the value η
of h on F.

* If E meets no changed cell, then F = E (`TurmiteLean.Parity.connected_iff_of_agree`) and E ≠ K gives the claim.
  Otherwise k has the value γ on E: either E = G, or a changed cell on E has an arc of E and an arc of G, so none of
  its sides is on K and k is constant on its four corners (`corners_agree`).
* Every side of K has an end with k ≠ γ and h ≠ η. At ⟨x, b⟩ this holds because the arc of a covers three corners of x
  with k = γ and h = η (`base_corner`). `cross` keeps both ends of a side. At a tile-mate step of T (`mate_step`) either
  the shared corner is the witness and stays one, or it has k = γ; then both outer ends have k ≠ γ, no side of the cell
  has k = γ at both ends, G misses the cell, the tile is unchanged and h takes the same value at the two outer ends.
* On F both ends have h = η, so no half-edge of F lies on K.

The potentials and their transport are inherited from `PlateauFourArcReduction.CornerPotential`.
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

/-- **The potential of one curve.** For every curve of a tiling there is a function on the corners that differs at the
two ends of every side of the curve, agrees at the two ends of every other side, and is constant along every other
curve. -/
private theorem exists_component_potential (T : Configuration) (p : LatticeHalfEdge) :
    ∃ f : Cell → Fin 2,
      (∀ z, T.CurveConnected p z → f (cornerLow z) ≠ f (cornerHigh z)) ∧
      (∀ z, ¬ T.CurveConnected p z → f (cornerLow z) = f (cornerHigh z)) ∧
      ∀ g, ¬ T.CurveConnected p g → ∀ z, T.CurveConnected g z →
        f (cornerLow z) = f (cornerLow g) ∧ f (cornerHigh z) = f (cornerLow g) := by
  classical
  let μ : LatticeHalfEdge → Fin 2 := fun z => if T.CurveConnected p z then 1 else 0
  have hone : ∀ z, T.CurveConnected p z → μ z = 1 := fun z hz => ite_eq_left hz
  have hzero : ∀ z, ¬ T.CurveConnected p z → μ z = 0 := fun z hz => ite_eq_right hz
  have hcongr : ∀ z z', (T.CurveConnected p z ↔ T.CurveConnected p z') → μ z = μ z' := by
    intro z z' h
    by_cases hz : T.CurveConnected p z
    · rw [hone z hz, hone z' (h.mp hz)]
    · rw [hzero z hz, hzero z' (fun h' => hz (h.mpr h'))]
  obtain ⟨f, hf⟩ := exists_corner_potential μ (fun z => hcongr _ _ (connected_cross_iff T p z))
    (fun x => component_mark_cell (T x) (fun s => μ ⟨x, s⟩) (fun s => hcongr _ _ (connected_mate_iff T p x s)))
  refine ⟨f, fun z hz => ?_, fun z hz => ?_, fun g hg z hz => ?_⟩
  · have h := (hf z).trans (hone z hz)
    revert h
    generalize f (cornerLow z) = u
    generalize f (cornerHigh z) = v
    revert u v
    decide
  · have h := (hf z).trans (hzero z hz)
    revert h
    generalize f (cornerLow z) = u
    generalize f (cornerHigh z) = v
    revert u v
    decide
  · exact potential_constant_on_unmarked_component μ f hf T g
      (fun w hw => hzero w (fun hp => hg (T.curve_equivalence.trans hp (T.curve_equivalence.symm hw)))) z hz

/-! ## The four corners of one cell -/

/-- If f agrees at the two ends of every side of a cell, then it takes one value on its corners. -/
private theorem corners_agree (f : Cell → Fin 2) (c : Cell)
    (hf : ∀ s : Side, f (cornerLow ⟨c, s⟩) = f (cornerHigh ⟨c, s⟩)) (s s' : Side) :
    f (cornerLow ⟨c, s⟩) = f (cornerLow ⟨c, s'⟩) := by
  have hn := hf .north
  have he := hf .east
  have hs := hf .south
  have hw := hf .west
  cases s <;> cases s' <;> simp only [cornerLow, cornerHigh] at hn he hs hw ⊢ <;> simp_all

/-- An arc covers three corners of its cell: if k = γ and h = η at the ends of both its sides, then a side off the arc
along which both k and h change has an end with k ≠ γ and h ≠ η. -/
private theorem base_corner (k h : Cell → Fin 2) (γ η : Fin 2) (x : Cell) (t : Tile) (a b : Side)
    (hba : b ≠ a) (hbm : b ≠ t.mate a)
    (ka : k (cornerLow ⟨x, a⟩) = γ ∧ k (cornerHigh ⟨x, a⟩) = γ)
    (km : k (cornerLow ⟨x, t.mate a⟩) = γ ∧ k (cornerHigh ⟨x, t.mate a⟩) = γ)
    (ha : h (cornerLow ⟨x, a⟩) = η ∧ h (cornerHigh ⟨x, a⟩) = η)
    (hm : h (cornerLow ⟨x, t.mate a⟩) = η ∧ h (cornerHigh ⟨x, t.mate a⟩) = η)
    (kb : k (cornerLow ⟨x, b⟩) ≠ k (cornerHigh ⟨x, b⟩)) (hb : h (cornerLow ⟨x, b⟩) ≠ h (cornerHigh ⟨x, b⟩)) :
    (k (cornerLow ⟨x, b⟩) ≠ γ ∧ h (cornerLow ⟨x, b⟩) ≠ η) ∨
      (k (cornerHigh ⟨x, b⟩) ≠ γ ∧ h (cornerHigh ⟨x, b⟩) ≠ η) := by
  cases t <;> cases a <;> cases b <;>
    simp only [cornerLow, cornerHigh, Tile.mate, ne_eq, not_true_eq_false] at * <;> grind

/-- **The step across a tile.** Let k change along two mated sides s and t.mate s of a cell. Suppose that either some
side of the cell has k = γ at both ends, or h changes along both of the two sides or along neither. Then an end of s with
k ≠ γ and h ≠ η gives such an end of t.mate s. -/
private theorem mate_step (k h : Cell → Fin 2) (γ η : Fin 2) (c : Cell) (t : Tile) (s : Side)
    (k₁ : k (cornerLow ⟨c, s⟩) ≠ k (cornerHigh ⟨c, s⟩))
    (k₂ : k (cornerLow ⟨c, t.mate s⟩) ≠ k (cornerHigh ⟨c, t.mate s⟩))
    (hc : (∃ r : Side, k (cornerLow ⟨c, r⟩) = γ ∧ k (cornerHigh ⟨c, r⟩) = γ) ∨
      (h (cornerLow ⟨c, s⟩) = h (cornerHigh ⟨c, s⟩) ↔
        h (cornerLow ⟨c, t.mate s⟩) = h (cornerHigh ⟨c, t.mate s⟩)))
    (hs : (k (cornerLow ⟨c, s⟩) ≠ γ ∧ h (cornerLow ⟨c, s⟩) ≠ η) ∨
      (k (cornerHigh ⟨c, s⟩) ≠ γ ∧ h (cornerHigh ⟨c, s⟩) ≠ η)) :
    (k (cornerLow ⟨c, t.mate s⟩) ≠ γ ∧ h (cornerLow ⟨c, t.mate s⟩) ≠ η) ∨
      (k (cornerHigh ⟨c, t.mate s⟩) ≠ γ ∧ h (cornerHigh ⟨c, t.mate s⟩) ≠ η) := by
  rcases hc with ⟨r, hr⟩ | hc
  · cases t <;> cases s <;> cases r <;> simp only [cornerLow, cornerHigh, Tile.mate] at * <;> grind
  · cases t <;> cases s <;> simp only [cornerLow, cornerHigh, Tile.mate] at * <;> grind

/-! ## The separation lemma -/

/-- **General separation.** Let every cell where U differs from T have a side on the T-curve of `g`, and let U agree
with T at x. If ⟨x, b⟩ is not on the T-curve of `g`, and ⟨x, a⟩ and ⟨x, b⟩ are on different curves in T and on different
curves in U, then no half-edge of the T-curve of ⟨x, b⟩ is on the U-curve of ⟨x, a⟩. -/
theorem general_separation (T U : Configuration) (g : LatticeHalfEdge)
    (x : Cell) (a b : Side)
    (hloc : ∀ c : Cell, U c ≠ T c → ∃ s : Side, T.CurveConnected g ⟨c, s⟩)
    (hx : U x = T x)
    (hbg : ¬ T.CurveConnected g ⟨x, b⟩)
    (hab : ¬ T.CurveConnected ⟨x, a⟩ ⟨x, b⟩)
    (hU : ¬ U.CurveConnected ⟨x, a⟩ ⟨x, b⟩) :
    ∀ z : LatticeHalfEdge, T.CurveConnected ⟨x, b⟩ z → ¬ U.CurveConnected ⟨x, a⟩ z := by
  have symT : ∀ {p q}, T.CurveConnected p q → T.CurveConnected q p := T.curve_equivalence.symm
  have trT : ∀ {p q r}, T.CurveConnected p q → T.CurveConnected q r → T.CurveConnected p r :=
    T.curve_equivalence.trans
  have symU : ∀ {p q}, U.CurveConnected p q → U.CurveConnected q p := U.curve_equivalence.symm
  by_cases hE : ∃ c s, T.CurveConnected ⟨x, a⟩ ⟨c, s⟩ ∧ U c ≠ T c
  case neg =>
    -- E meets no changed cell, so F = E.
    intro z hz hF
    have hagree : ∀ q, T.CurveConnected ⟨x, a⟩ q → U q.cell = T q.cell := fun q hq =>
      Classical.byContradiction fun hne => hE ⟨q.cell, q.side, hq, hne⟩
    exact hab (trT ((TurmiteLean.Parity.connected_iff_of_agree T U ⟨x, a⟩ hagree z).mp hF) (symT hz))
  obtain ⟨k, kon, koff, kconst⟩ := exists_component_potential T ⟨x, b⟩
  obtain ⟨h, hon, hoff, hconst⟩ := exists_component_potential U ⟨x, b⟩
  have kG := kconst g (fun hc => hbg (symT hc))
  have kE := kconst ⟨x, a⟩ (fun hc => hab (symT hc))
  have hF := hconst ⟨x, a⟩ (fun hc => hU (symU hc))
  -- k takes on E its value on G.
  have hγ : k (cornerLow ⟨x, a⟩) = k (cornerLow g) := by
    obtain ⟨c, s, hcs, hne⟩ := hE
    obtain ⟨s', hs'⟩ := hloc c hne
    by_cases hEG : T.CurveConnected ⟨x, a⟩ g
    · exact ((kE g hEG).1).symm
    · have hall : ∀ r : Side, k (cornerLow ⟨c, r⟩) = k (cornerHigh ⟨c, r⟩) := by
        have hsE : ∀ r, T.CurveConnected ⟨x, a⟩ ⟨c, r⟩ → k (cornerLow ⟨c, r⟩) = k (cornerHigh ⟨c, r⟩) :=
          fun r hr => (kE _ hr).1.trans (kE _ hr).2.symm
        have hsG : ∀ r, T.CurveConnected g ⟨c, r⟩ → k (cornerLow ⟨c, r⟩) = k (cornerHigh ⟨c, r⟩) :=
          fun r hr => (kG _ hr).1.trans (kG _ hr).2.symm
        have hd : s' ≠ s := fun e => hEG (trT hcs (symT (e ▸ hs')))
        have hd' : s' ≠ (T c).mate s := fun e =>
          hEG (trT ((connected_mate_iff T _ c s).mpr hcs) (symT (e ▸ hs')))
        intro r
        have hr : r = s ∨ r = (T c).mate s ∨ r = s' ∨ r = (T c).mate s' := by
          revert hd hd'
          generalize T c = t
          revert r
          cases t <;> cases s <;> cases s' <;> intro r <;> cases r <;> decide
        rcases hr with rfl | rfl | rfl | rfl
        · exact hsE _ hcs
        · exact hsE _ ((connected_mate_iff T _ c s).mpr hcs)
        · exact hsG _ hs'
        · exact hsG _ ((connected_mate_iff T _ c _).mpr hs')
      exact (kE _ hcs).1.symm.trans ((corners_agree k c hall s s').trans (kG _ hs').1)
  -- Every side of K has an end with k ≠ γ and h ≠ η.
  have key : ∀ z, T.CurveConnected ⟨x, b⟩ z →
      (k (cornerLow z) ≠ k (cornerLow g) ∧ h (cornerLow z) ≠ h (cornerLow ⟨x, a⟩)) ∨
        (k (cornerHigh z) ≠ k (cornerLow g) ∧ h (cornerHigh z) ≠ h (cornerLow ⟨x, a⟩)) := by
    intro z hz
    induction hz with
    | refl =>
      have hTm : T.CurveConnected ⟨x, a⟩ ⟨x, (T x).mate a⟩ := (connected_mate_iff T _ x a).mpr (.refl _)
      have hUm : U.CurveConnected ⟨x, a⟩ ⟨x, (T x).mate a⟩ := hx ▸ (connected_mate_iff U _ x a).mpr (.refl _)
      refine base_corner k h _ _ x (T x) a b (fun e => hab (e ▸ .refl _)) (fun e => hab (e ▸ hTm)) ?_ ?_
        (hF _ (.refl _)) (hF _ hUm) (kon _ (.refl _)) (hon _ (.refl _))
      · rw [← hγ]
        exact kE _ (.refl _)
      · rw [← hγ]
        exact kE _ hTm
    | @segment y _ ih =>
      obtain ⟨e₁, e₂⟩ := corner_ends_cross y
      show (k (cornerLow (cross y)) ≠ _ ∧ h (cornerLow (cross y)) ≠ _) ∨
        (k (cornerHigh (cross y)) ≠ _ ∧ h (cornerHigh (cross y)) ≠ _)
      rw [e₁, e₂]
      exact ih
    | @repairing y hy ih =>
      obtain ⟨c, s⟩ := y
      refine mate_step k h _ _ c (T c) s (kon _ hy) (kon _ hy.repairing) ?_ ih
      by_cases hc : U c = T c
      · right
        have hiff : ∀ w, h (cornerLow w) = h (cornerHigh w) ↔ ¬ U.CurveConnected ⟨x, b⟩ w :=
          fun w => ⟨fun e hw => hon w hw e, hoff w⟩
        rw [hiff, hiff, ← hc, connected_mate_iff]
      · left
        obtain ⟨r, hr⟩ := hloc c hc
        exact ⟨r, kG _ hr⟩
  intro z hz hzF
  rcases key z hz with hw | hw
  · exact hw.2 (hF z hzF).1
  · exact hw.2 (hF z hzF).2

end TurmiteLean.Highways.PlateauRowZero
