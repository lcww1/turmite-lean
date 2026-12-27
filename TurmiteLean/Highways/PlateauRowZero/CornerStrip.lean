import TurmiteLean.Highways.PlateauRowZero.SharedCornerSeparation

/-!
# The corner invariant of a curve and the finite strip

Two general statements about the curve of a half-edge g in a tiling T.

* `component_corner_invariant`: if the values of k at the two ends of a side differ exactly on the curve of g, then
  k + `cornerColour` takes one value at all the corners on that curve, its value at the low end of g.
* `finite_strip_north_xor`: in the cells (L, y), …, (R, y), with L and R of equal parity, let the curve use exactly two
  south sides, neither outer vertical side, and the north sides at L + 1 and R - 1. Then it uses exactly one of the
  north sides at L and R.

**Conventions.** Corners are indexed as in `CornerPotential`: the index w names the north-east corner of the cell w.
`cornerColour` is the parity of w.1 + w.2 for this integer index, not for the doubled position `cornerPoint w`.

**Scope.** No finiteness, simplicity or orientation of the curve is assumed, and no walk, lap or schedule. In the strip
nothing is asked of the other north sides, of the inner vertical sides, or of the curve outside the strip.

**Route.** Along a used side both k and the colour change, so their sum does not, and
`potential_constant_on_unmarked_component` applies to it. For the strip, k changes at exactly two steps of the bottom
line, so it agrees at the two outer bottom corners, and through the unused outer sides at the two outer top corners. The
invariant gives different values of k at the top corners L and R - 1. Hence k changes along exactly one of the two end
north sides.
-/

namespace TurmiteLean.Highways.PlateauRowZero
open PlateauFourArcReduction

/-! ## The invariant -/

/-- The chequerboard colour of a corner index: 0 when the sum of its two entries is even and 1 when it is odd. -/
def cornerColour (w : Cell) : Fin 2 :=
  if (w.1 + w.2) % 2 = 0 then 0 else 1

/-- Two corner indices whose entry sums have different parities have different colours. -/
private theorem colour_ne (v w : Cell) (h : (v.1 + v.2) % 2 ≠ (w.1 + w.2) % 2) : cornerColour v ≠ cornerColour w := by
  unfold cornerColour
  split <;> split <;> first | decide | (exfalso; omega)

/-- The two ends of every side have different colours. -/
private theorem colour_ends_ne (z : LatticeHalfEdge) : cornerColour (cornerLow z) ≠ cornerColour (cornerHigh z) := by
  obtain ⟨⟨a, d⟩, s⟩ := z
  apply colour_ne
  cases s <;> simp only [cornerLow, cornerHigh] <;> omega

/-- **The corner invariant.** Let the values of k at the two ends of a side differ exactly on the curve of `g`. Then
k + `cornerColour` has the same value at both ends of every side of that curve, namely its value at the low end of `g`.
The value depends on k and `g`. -/
theorem component_corner_invariant (T : Configuration) (g : LatticeHalfEdge) (k : Cell → Fin 2)
    (hk : ∀ z : LatticeHalfEdge, k (cornerLow z) ≠ k (cornerHigh z) ↔ T.CurveConnected g z) :
    ∀ z : LatticeHalfEdge, T.CurveConnected g z →
      k (cornerLow z) + cornerColour (cornerLow z) = k (cornerLow g) + cornerColour (cornerLow g) ∧
      k (cornerHigh z) + cornerColour (cornerHigh z) = k (cornerLow g) + cornerColour (cornerLow g) := by
  have table : ∀ a b c d : Fin 2, a ≠ b → c ≠ d → (a + c) + (b + d) = 0 := by decide
  let f : Cell → Fin 2 := fun w => k w + cornerColour w
  exact potential_constant_on_unmarked_component (fun z => f (cornerLow z) + f (cornerHigh z)) f (fun _ => rfl) T g
    (fun z hz => table _ _ _ _ ((hk z).mpr hz) (colour_ends_ne z))

/-! ## Functions on an integer interval -/

/-- A function that is unchanged on every step from i - 1 to i with m < i ≤ n has equal values at m and n. -/
private theorem eq_of_no_change (f : Int → Fin 2) (m n : Int) (hmn : m ≤ n)
    (h : ∀ i : Int, m < i → i ≤ n → f (i - 1) = f i) : f m = f n := by
  have key : ∀ t : Nat, m + (t : Int) ≤ n → f m = f (m + (t : Int)) := by
    intro t
    induction t with
    | zero =>
      intro _
      exact congrArg f (by omega)
    | succ t ih =>
      intro ht
      have e : m + ((t + 1 : Nat) : Int) - 1 = m + (t : Int) := by omega
      have hstep := h (m + ((t + 1 : Nat) : Int)) (by omega) ht
      rw [e] at hstep
      exact (ih (by omega)).trans hstep
  have e : m + ((n - m).toNat : Int) = n := by omega
  have hlast := key (n - m).toNat (by omega)
  rw [e] at hlast
  exact hlast

/-- Two changes, at the steps p < q, cancel. -/
private theorem eq_of_two_changes_lt (f : Int → Fin 2) (m n p q : Int) (hp : m < p) (hpq : p < q) (hq : q ≤ n)
    (h : ∀ i : Int, m < i → i ≤ n → (f (i - 1) ≠ f i ↔ i = p ∨ i = q)) : f m = f n := by
  have table : ∀ a b c : Fin 2, a ≠ b → b ≠ c → a = c := by decide
  have same : ∀ i : Int, m < i → i ≤ n → i ≠ p → i ≠ q → f (i - 1) = f i := fun i h₁ h₂ h₃ h₄ =>
    Classical.byContradiction fun hne => ((h i h₁ h₂).mp hne).elim h₃ h₄
  have e₁ : f m = f (p - 1) :=
    eq_of_no_change f _ _ (by omega) fun i _ _ => same i (by omega) (by omega) (by omega) (by omega)
  have e₂ : f p = f (q - 1) :=
    eq_of_no_change f _ _ (by omega) fun i _ _ => same i (by omega) (by omega) (by omega) (by omega)
  have e₃ : f q = f n :=
    eq_of_no_change f _ _ (by omega) fun i _ _ => same i (by omega) (by omega) (by omega) (by omega)
  have c₁ : f (p - 1) ≠ f p := (h p (by omega) (by omega)).mpr (Or.inl rfl)
  have c₂ : f (q - 1) ≠ f q := (h q (by omega) (by omega)).mpr (Or.inr rfl)
  rw [← e₂] at c₂
  exact e₁.trans ((table _ _ _ c₁ c₂).trans e₃)

/-- Two changes at different steps p and q, in either order, cancel. -/
private theorem eq_of_two_changes (f : Int → Fin 2) (m n p q : Int) (hp : m < p ∧ p ≤ n) (hq : m < q ∧ q ≤ n)
    (hpq : p ≠ q) (h : ∀ i : Int, m < i → i ≤ n → (f (i - 1) ≠ f i ↔ i = p ∨ i = q)) : f m = f n := by
  rcases Int.lt_or_gt_of_ne hpq with hlt | hgt
  · exact eq_of_two_changes_lt f m n p q hp.1 hlt hq.2 h
  · exact eq_of_two_changes_lt f m n q p hq.1 hgt hp.2 fun i h₁ h₂ => (h i h₁ h₂).trans Or.comm

/-! ## The strip -/

/-- **The finite strip.** Let L and R have the same parity, and let the curve of `g` use, among the south sides of the
cells (L, y), …, (R, y), exactly those at two different columns p and q. Suppose that it uses neither the west side of
(L, y) nor the east side of (R, y), and that it uses the north sides of (L + 1, y) and (R - 1, y), which may coincide.
Then it uses exactly one of the north sides of (L, y) and (R, y). -/
theorem finite_strip_north_xor (T : Configuration) (g : LatticeHalfEdge) (y L R p q : Int)
    (hpar : L % 2 = R % 2)
    (hp : L ≤ p ∧ p ≤ R) (hq : L ≤ q ∧ q ≤ R) (hpq : p ≠ q)
    (hs : ∀ i : Int, L ≤ i → i ≤ R →
      (T.CurveConnected g ⟨(i,y),Side.south⟩ ↔ i = p ∨ i = q))
    (hw : ¬ T.CurveConnected g ⟨(L,y),Side.west⟩)
    (he : ¬ T.CurveConnected g ⟨(R,y),Side.east⟩)
    (ha : T.CurveConnected g ⟨(L+1,y),Side.north⟩)
    (hb : T.CurveConnected g ⟨(R-1,y),Side.north⟩) :
    (T.CurveConnected g ⟨(L,y),Side.north⟩ ∧ ¬ T.CurveConnected g ⟨(R,y),Side.north⟩) ∨
    (¬ T.CurveConnected g ⟨(L,y),Side.north⟩ ∧ T.CurveConnected g ⟨(R,y),Side.north⟩) := by
  obtain ⟨k, hk⟩ := exists_component_corner_potential T g
  -- The two outer bottom corners carry the same value.
  have hbottom : k (L - 1, y - 1) = k (R, y - 1) :=
    eq_of_two_changes (fun i => k (i, y - 1)) (L - 1) R p q ⟨by omega, hp.2⟩ ⟨by omega, hq.2⟩ hpq
      fun i h₁ h₂ => (hk ⟨(i, y), Side.south⟩).trans (hs i (by omega) h₂)
  -- So do the two outer top corners, through the unused outer sides.
  have hwest : k (L - 1, y - 1) = k (L - 1, y) :=
    Classical.byContradiction fun hne => hw ((hk ⟨(L, y), Side.west⟩).mp hne)
  have heast : k (R, y - 1) = k (R, y) :=
    Classical.byContradiction fun hne => he ((hk ⟨(R, y), Side.east⟩).mp hne)
  have houter : k (L - 1, y) = k (R, y) := hwest.symm.trans (hbottom.trans heast)
  -- The invariant separates the two inner top corners, which have different colours.
  have hinner : k (L, y) ≠ k (R - 1, y) := by
    have hl : k (L + 1 - 1, y) + cornerColour (L + 1 - 1, y) = k (cornerLow g) + cornerColour (cornerLow g) :=
      (component_corner_invariant T g k hk _ ha).1
    have hr : k (R - 1, y) + cornerColour (R - 1, y) = k (cornerLow g) + cornerColour (cornerLow g) :=
      (component_corner_invariant T g k hk _ hb).2
    rw [Int.add_sub_cancel] at hl
    have hcolour : cornerColour (L, y) ≠ cornerColour (R - 1, y) := colour_ne _ _ (by simp only; omega)
    have table : ∀ a b c d : Fin 2, a + c = b + d → c ≠ d → a ≠ b := by decide
    exact table _ _ _ _ (hl.trans hr.symm) hcolour
  -- The two end north sides, read through k.
  have hnl : k (L - 1, y) ≠ k (L, y) ↔ T.CurveConnected g ⟨(L, y), Side.north⟩ := hk ⟨(L, y), Side.north⟩
  have hnr : k (R - 1, y) ≠ k (R, y) ↔ T.CurveConnected g ⟨(R, y), Side.north⟩ := hk ⟨(R, y), Side.north⟩
  rw [← hnl, ← hnr, houter]
  have table : ∀ a b c : Fin 2, b ≠ c → (a ≠ b ∧ ¬ c ≠ a) ∨ (¬ a ≠ b ∧ c ≠ a) := by decide
  exact table _ _ _ hinner

end TurmiteLean.Highways.PlateauRowZero
