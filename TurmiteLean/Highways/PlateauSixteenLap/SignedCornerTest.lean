import TurmiteLean.Highways.PlateauRowZero.CornerStrip

/-!
# The signed corner test and the row-above exclusion

**Setting.** T is any configuration and g any half-edge. The one assumption about crossings (`hs`) is that the curve of g
uses the south sides of the cells (x, 0) exactly at x = 0 and x = a, where a is odd. i is a nonzero even column. The signs
of i and a are independent, and a = 1 and a = -1 are allowed.

**Links and corners.** The horizontal link west (east) of a cell is its west (east) side, the vertical side which it shares
with the horizontal neighbour. By `corner_ends_table` the lower ends of the west and east sides of (i, 0) are the corners
(i - 1, -1) and (i, -1), and the upper ends are the lower ends of the same sides of (i, 1). A corner w is eligible, for a
potential k of the curve, when k w + `cornerColour` w is the common value of `component_corner_invariant`.

**Results.**
* `corner_eligibility_iff`: `WestOK a i` and `EastOK a i` say exactly that the lower end of the west and of the east side
  of (i, 0) is eligible.
* `signed_corner_test`: if the curve uses one of these sides, the condition for that side holds. This is a necessary
  condition only. Eligibility does not say that the side is used.
* `row_above_exclusion`: if the condition holds and the side of (i, 0) is not used, then the same side of (i, 1) is not
  used either. No visit to either cell is assumed.
* `corner_test_same_sign`: for a and i different and of the same sign the conditions are a < i and i < a.

**Scope.** No finiteness, orientation, walk, lap or schedule is assumed.

**Route.** On the line of corners (j, -1) the potential changes exactly at the steps into j = 0 and j = a, and so does the
indicator of the interval from min 0 a up to, but not including, max 0 a. So two corners of the line have equal potential
exactly when the interval contains both or neither. The corner (0, -1) is an end of the used south side of (0, 0), hence
eligible, and the other corners are compared with it. Up an unused side the potential is constant and the colour changes,
so its two ends are not both eligible.
-/

namespace TurmiteLean.Highways.PlateauSixteenLap
open PlateauRowZero PlateauFourArcReduction

/-- The sign condition on a and i for the west side of (i, 0). For nonzero even i and odd a it is the eligibility of the
lower end (i - 1, -1), see `corner_eligibility_iff`. -/
def WestOK (a i : Int) : Prop :=
  (0 < i ∧ 0 < a ∧ a < i) ∨ (i < 0 ∧ ¬ (i < a ∧ a < 0))

/-- The sign condition on a and i for the east side of (i, 0). For nonzero even i and odd a it is the eligibility of the
lower end (i, -1), see `corner_eligibility_iff`. -/
def EastOK (a i : Int) : Prop :=
  (0 < i ∧ ¬ (0 < a ∧ a < i)) ∨ (i < 0 ∧ i < a ∧ a < 0)

/-! ## The line of corners below row zero -/

/-- The integer j lies in the interval from min 0 a up to, but not including, max 0 a. -/
private def Between (a j : Int) : Prop := (0 ≤ j ∧ j < a) ∨ (a ≤ j ∧ j < 0)

/-- Membership in the interval changes exactly at the steps into 0 and a. -/
private theorem between_step (a j : Int) (ha : a ≠ 0) :
    (Between a (j - 1) ↔ Between a j) ↔ ¬ (j = 0 ∨ j = a) := by
  unfold Between
  omega

/-- If f changes exactly at the steps into 0 and a, then f agrees at two integers exactly when the interval contains both
or neither. First for m and m + n with n natural. -/
private theorem agree_iff_add (f : Int → Fin 2) (a : Int) (ha : a ≠ 0)
    (h : ∀ j : Int, f (j - 1) ≠ f j ↔ j = 0 ∨ j = a) (m : Int) (n : Nat) :
    f m = f (m + (n : Int)) ↔ (Between a m ↔ Between a (m + (n : Int))) := by
  have table : ∀ x y z : Fin 2, (x = z ↔ (x = y ↔ y = z)) := by decide
  induction n with
  | zero =>
    have e : m + ((0 : Nat) : Int) = m := by omega
    rw [e]
    exact ⟨fun _ => Iff.rfl, fun _ => rfl⟩
  | succ n ih =>
    have e : m + ((n + 1 : Nat) : Int) - 1 = m + (n : Int) := by omega
    have hf := h (m + ((n + 1 : Nat) : Int))
    have hb := between_step a (m + ((n + 1 : Nat) : Int)) ha
    rw [e] at hf hb
    have hstep : f (m + (n : Int)) = f (m + ((n + 1 : Nat) : Int)) ↔
        (Between a (m + (n : Int)) ↔ Between a (m + ((n + 1 : Nat) : Int))) :=
      ⟨fun he => hb.mpr fun hj => hf.mpr hj he,
        fun hi => Classical.byContradiction fun hne => hb.mp hi (hf.mp hne)⟩
    refine (table _ (f (m + (n : Int))) _).trans ((iff_congr ih hstep).trans ?_)
    by_cases h₁ : Between a m <;> by_cases h₂ : Between a (m + (n : Int)) <;> simp [h₁, h₂]

/-- The same for the integers j and 0, in either order. -/
private theorem agree_zero_iff (f : Int → Fin 2) (a : Int) (ha : a ≠ 0)
    (h : ∀ j : Int, f (j - 1) ≠ f j ↔ j = 0 ∨ j = a) (j : Int) :
    f j = f 0 ↔ (Between a j ↔ Between a 0) := by
  rcases Int.le_total 0 j with hj | hj
  · have e : (0 : Int) + (j.toNat : Int) = j := by omega
    have key := agree_iff_add f a ha h 0 j.toNat
    rw [e] at key
    exact eq_comm.trans (key.trans iff_comm)
  · have e : j + ((-j).toNat : Int) = 0 := by omega
    have key := agree_iff_add f a ha h j (-j).toNat
    rw [e] at key
    exact key

/-! ## Colours -/

/-- A corner index with even entry sum has colour 0. -/
private theorem colour_even (w : Cell) (h : (w.1 + w.2) % 2 = 0) : cornerColour w = 0 := by
  unfold cornerColour
  split
  · rfl
  · contradiction

/-- A corner index with odd entry sum has colour 1. -/
private theorem colour_odd (w : Cell) (h : (w.1 + w.2) % 2 = 1) : cornerColour w = 1 := by
  unfold cornerColour
  split
  · omega
  · rfl

/-- The corners (c, -1) and (c, 0) have different colours. -/
private theorem colour_up_ne (c : Int) : cornerColour (c, -1) ≠ cornerColour (c, 0) := by
  have hc : c % 2 = 0 ∨ c % 2 = 1 := by omega
  rcases hc with hc | hc
  · rw [colour_odd (c, -1) (by simp only; omega), colour_even (c, 0) (by simp only; omega)]
    decide
  · rw [colour_even (c, -1) (by simp only; omega), colour_odd (c, 0) (by simp only; omega)]
    decide

/-! ## The corner test -/

/-- **Eligibility of the lower corners.** For nonzero even i, the lower end (i - 1, -1) of the west side of (i, 0) carries
the common value of the curve exactly when `WestOK a i`, and the lower end (i, -1) of the east side exactly when
`EastOK a i`. Here k is any function on the corners that changes along a side exactly when the curve of g uses it. -/
theorem corner_eligibility_iff (T : Configuration) (g : LatticeHalfEdge) (a : Int) (ha : a % 2 = 1)
    (hs : ∀ x : Int, T.CurveConnected g ⟨(x,0), Side.south⟩ ↔ x = 0 ∨ x = a)
    (k : Cell → Fin 2)
    (hk : ∀ z : LatticeHalfEdge, k (cornerLow z) ≠ k (cornerHigh z) ↔ T.CurveConnected g z)
    (i : Int) (hi : i % 2 = 0) (hne : i ≠ 0) :
    (k (i-1,-1) + cornerColour (i-1,-1) = k (cornerLow g) + cornerColour (cornerLow g) ↔ WestOK a i) ∧
    (k (i,-1) + cornerColour (i,-1) = k (cornerLow g) + cornerColour (cornerLow g) ↔ EastOK a i) := by
  have line : ∀ j : Int, k (j, -1) = k (0, -1) ↔ (Between a j ↔ Between a 0) :=
    agree_zero_iff (fun j => k (j, -1)) a (by omega) fun j => (hk ⟨(j, 0), Side.south⟩).trans (hs j)
  -- The high end (0, -1) of the south side of (0, 0) is eligible.
  have horigin : k (0, -1) + cornerColour (0, -1) = k (cornerLow g) + cornerColour (cornerLow g) :=
    (component_corner_invariant T g k hk _ ((hs 0).mpr (Or.inl rfl))).2
  rw [← horigin, colour_odd (0, -1) (by decide), colour_even (i - 1, -1) (by simp only; omega),
    colour_odd (i, -1) (by simp only; omega)]
  have table : ∀ x y : Fin 2, (x + 0 = y + 1 ↔ ¬ x = y) ∧ (x + 1 = y + 1 ↔ x = y) := by decide
  refine ⟨(table _ _).1.trans ((not_congr (line (i - 1))).trans ?_), (table _ _).2.trans ((line i).trans ?_)⟩
  · unfold Between WestOK
    omega
  · unfold Between EastOK
    omega

/-- **The signed corner test.** If the curve of g uses the west side of (i, 0), then `WestOK a i`. If it uses the east side,
then `EastOK a i`. The converses are not claimed. -/
theorem signed_corner_test (T : Configuration) (g : LatticeHalfEdge) (a : Int) (ha : a % 2 = 1)
    (hs : ∀ x : Int, T.CurveConnected g ⟨(x,0), Side.south⟩ ↔ x = 0 ∨ x = a)
    (i : Int) (hi : i % 2 = 0) (hne : i ≠ 0) :
    (T.CurveConnected g ⟨(i,0), Side.west⟩ → WestOK a i) ∧
    (T.CurveConnected g ⟨(i,0), Side.east⟩ → EastOK a i) := by
  obtain ⟨k, hk⟩ := exists_component_corner_potential T g
  have elig := corner_eligibility_iff T g a ha hs k hk i hi hne
  exact ⟨fun h => elig.1.mp (component_corner_invariant T g k hk _ h).1,
    fun h => elig.2.mp (component_corner_invariant T g k hk _ h).1⟩

/-! ## The row above -/

/-- Let the corner (c, -1) carry the value v and let k agree at (c, -1) and (c, 0). Then (c, 0) does not carry v. -/
private theorem upper_not_eligible (k : Cell → Fin 2) (v : Fin 2) (c : Int)
    (hlow : k (c, -1) + cornerColour (c, -1) = v) (hsame : k (c, -1) = k (c, 0)) :
    k (c, 0) + cornerColour (c, 0) ≠ v := by
  have table : ∀ x y p q v : Fin 2, x + p = v → x = y → p ≠ q → y + q ≠ v := by decide
  exact table _ _ _ _ _ hlow hsame (colour_up_ne c)

/-- **The row-above exclusion.** If `WestOK a i` holds and the curve of g does not use the west side of (i, 0), then it does
not use the west side of (i, 1). The same holds for the east sides with `EastOK a i`. -/
theorem row_above_exclusion (T : Configuration) (g : LatticeHalfEdge) (a : Int) (ha : a % 2 = 1)
    (hs : ∀ x : Int, T.CurveConnected g ⟨(x,0), Side.south⟩ ↔ x = 0 ∨ x = a)
    (i : Int) (hi : i % 2 = 0) (hne : i ≠ 0) :
    (WestOK a i → ¬ T.CurveConnected g ⟨(i,0), Side.west⟩ →
      ¬ T.CurveConnected g ⟨(i,1), Side.west⟩) ∧
    (EastOK a i → ¬ T.CurveConnected g ⟨(i,0), Side.east⟩ →
      ¬ T.CurveConnected g ⟨(i,1), Side.east⟩) := by
  obtain ⟨k, hk⟩ := exists_component_corner_potential T g
  have elig := corner_eligibility_iff T g a ha hs k hk i hi hne
  refine ⟨fun hok hunused habove => ?_, fun hok hunused habove => ?_⟩
  · have hsame : k (i - 1, -1) = k (i - 1, 0) :=
      Classical.byContradiction fun h => hunused ((hk ⟨(i, 0), Side.west⟩).mp h)
    exact upper_not_eligible k _ (i - 1) (elig.1.mpr hok) hsame (component_corner_invariant T g k hk _ habove).1
  · have hsame : k (i, -1) = k (i, 0) :=
      Classical.byContradiction fun h => hunused ((hk ⟨(i, 0), Side.east⟩).mp h)
    exact upper_not_eligible k _ i (elig.2.mpr hok) hsame (component_corner_invariant T g k hk _ habove).1

/-! ## Equal signs -/

/-- For a and i different and of the same sign, `WestOK a i` is a < i and `EastOK a i` is i < a. No parity is needed. -/
theorem corner_test_same_sign (a i : Int) (hs : (0 < a ∧ 0 < i) ∨ (a < 0 ∧ i < 0))
    (hne : a ≠ i) :
    (WestOK a i ↔ a < i) ∧ (EastOK a i ↔ i < a) := by
  unfold WestOK EastOK
  omega

end TurmiteLean.Highways.PlateauSixteenLap
