import TurmiteLean.Highways.PlateauBoundary.ZeroDoubleBound

/-!
# Arithmetic profiles for the separation D = 8V + 8

**Setting.** u < v are odd returns of the blank LLRR history with equal return data, and D = v - u. Weights and tallies cover
the actual laps of [u, v), and columns are signed physical `Int` coordinates on row zero, negative to the west.

**Notation.**
* V = `rayRises u v true + rayRises u v false`, the sum of the cumulative level rises on the west and east rays.
* F is the sum of the tallies of `CrossesRay (-2)` and `CrossesRay 2`.
* a = `columnLevel u v (-2)`, b = `columnLevel u v 2` and s = a + b.
* x and y are the tallies of the marks: double visits to (-1, 0) from the block `left`, and to (1, 0) from the block `right`.
* W and E are the west and east edge weights of the origin, and B = 4(V + 1).
* dL and dR are the tallies of double visits to the origin from the blocks `left` and `right`.

**Results**, all under the hypothesis D = 8V + 8.
* `eight_equality_accounting`: W = B + 4p, E = B + 4r, dL = p + 3r and dR = 3p + r for natural p and r, with the balance and
  the inherited inequalities.
* `eight_equality_profiles`: the remaining values of a, b, x, y, F, W, E, dL and dR. Here s is 0, 1 or 2, and the case s = 1
  has a branch without marks and a branch with one mark.
* `eight_equality_levels`: s ≤ 2, and s > 0 exactly if 4V = F + 2s. At s = 0, F = 4V + 4.
* `eight_equality_positive_ray`: if s > 0, `ray_rises_bound` is an equality on each ray.

**Route.** The origin is not in the mask, so its symbols at u and v agree and its weights are divisible by four. With F + 2s =
4V + h the balance reads 8 + 4(x + y) = 2h + (dL + dR) + 8s, and 2(x + y) ≤ dL + dR and x, y ≤ s give s ≤ 2. The case s = 0
uses `zero_double_rise_bound`. The other cases are linear arithmetic.

**Scope.** The hypotheses are that u and v are odd, u < v, the return data agree, and D = 8V + 8. The last theorem also assumes
s > 0. No further condition on V, s, contiguity, tightness or orientation is assumed. The profiles are necessary
arithmetic alternatives. It is not shown that any of them occurs, nor that D = 8V + 8 is impossible.
-/

namespace TurmiteLean.Highways.PlateauBoundary
open TurmiteLean.Parity PlateauSixLap PlateauRowZero PlateauEightLap PlateauTenLap PlateauTwelveLap
  PlateauFourteenLap PlateauSixteenLap PlateauSeparation PlateauFirstContact PlateauEighteenLap

/-! ## The accounting -/

/-- The origin counts in terms of the excesses of the two weights over 4(V + 1), in units of four. -/
private theorem origin_arithmetic {D V W E dL dR : Nat} (heq : D = 8 * V + 8)
    (oR : 4 * dR + 2 * D = 3 * W + E) (oL : 4 * dL + 2 * D = W + 3 * E)
    (gW : 4 * (V + 1) ≤ W) (gE : 4 * (V + 1) ≤ E) (fW : 4 ∣ W) (fE : 4 ∣ E) :
    ∃ p r : Nat, W = 4 * (V + 1 + p) ∧ E = 4 * (V + 1 + r) ∧
      dL = p + 3 * r ∧ dR = 3 * p + r ∧ dL + dR = 4 * (p + r) := by
  obtain ⟨m, rfl⟩ := fW
  obtain ⟨n, rfl⟩ := fE
  refine ⟨m - (V + 1), n - (V + 1), ?_, ?_, ?_, ?_, ?_⟩ <;> omega

/-- **The accounting.** If v - u = 8V + 8, the origin weights are 4(V + 1 + p) and 4(V + 1 + r), the block counts are p + 3r and
3p + r, and the levels, marks and crossings satisfy the balance and the inherited bounds. The instantiation follows the proof of
`six_equality_profiles` in EqualityProfiles.lean. -/
theorem eight_equality_accounting (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v)
    (heq : v - u = 8 * (rayRises u v true + rayRises u v false) + 8) :
    let V := rayRises u v true + rayRises u v false
    let F := lapTally u (CrossesRay (-2)) (v-u) + lapTally u (CrossesRay 2) (v-u)
    let a := columnLevel u v (-2)
    let b := columnLevel u v 2
    let x := lapTally u (blockDouble (-1,0) .left) (v-u)
    let y := lapTally u (blockDouble (1,0) .right) (v-u)
    let W := edgeWeight u v ⟨(0,0),Side.west⟩
    let E := edgeWeight u v ⟨(0,0),Side.east⟩
    let dL := lapTally u (blockDouble (0,0) .left) (v-u)
    let dR := lapTally u (blockDouble (0,0) .right) (v-u)
    ∃ p r : Nat,
      W = 4 * (V + 1 + p) ∧ E = 4 * (V + 1 + r) ∧
      dL = p + 3 * r ∧ dR = 3 * p + r ∧ dL + dR = 4 * (p + r) ∧
      4 * V ≤ F + 2 * (a + b) ∧
      2 * F + (dL + dR) + 12 * (a + b) = 8 * V + 8 + 4 * (x + y) ∧
      2 * (x + y) ≤ dL + dR ∧ x ≤ 2 * a ∧ y ≤ 2 * b ∧ x ≤ a + b ∧ y ≤ a + b := by
  intro V F a b x y W E dL dR
  have off : ¬ returnMask u v (0,0) := fun hx => (mask_ne u v hu hv h 0 hx).1 rfl
  have same : lapIter v Parity.blank (0,0) = lapIter u Parity.blank (0,0) := by
    rw [field_eq_toggle u v hu hv h]
    exact toggleOn_of_not _ off
  have counts := origin_double_counts u v (Nat.le_of_lt huv) same
  have weights := origin_rise_bounds u v hu hv huv h
  have four := off_mask_four_dvd u v hu hv huv h 0 off
  have outW : edgeWeight u v ⟨(-1,0),Side.west⟩ = 4 * columnLevel u v (-2) := by
    have w := directional_outward_weight u v hu hv huv h (-2) (by decide) (by decide)
    rw [rayBlock_neg (by decide), ite_eq_left (by decide)] at w
    exact w
  have outE : edgeWeight u v ⟨(1,0),Side.east⟩ = 4 * columnLevel u v 2 := by
    have e := directional_outward_weight u v hu hv huv h 2 (by decide) (by decide)
    rw [rayBlock_pos (by decide), ite_eq_right (by decide)] at e
    exact e
  have pW := west_paired_outward_bound u v hu hv huv h
  have pE := east_paired_outward_bound u v hu hv huv h
  have sW := west_marked_spacing u v hu hv huv h
  have sE := east_marked_spacing u v hu hv huv h
  rw [outW] at pW sW sE
  rw [outE] at pE sW sE
  have balance : 2 * F + (dL + dR) + 12 * (a + b) = (v-u) + 4 * (x + y) :=
    ray_crossings_balance u v hu hv huv h (-2) 2 (by decide) (by decide)
  rw [heq] at balance
  obtain ⟨p, r, hW, hE, hL, hR, hd⟩ :=
    origin_arithmetic heq counts.1 counts.2 weights.1 weights.2 four.2 four.1
  exact ⟨p, r, hW, hE, hL, hR, hd, two_ray_rises_bound u v hu hv huv h, balance,
    general_marked_double_bound u v hu hv huv h, by omega, by omega, by omega, by omega⟩

/-! ## The profiles -/

/-- The levels, marks and crossings, and the number p + r of quadruples of origin doubles. -/
private theorem level_arithmetic {V F a b x y q : Nat}
    (rises : 4 * V ≤ F + 2 * (a + b))
    (balance : 2 * F + 4 * q + 12 * (a + b) = 8 * V + 8 + 4 * (x + y))
    (marked : 2 * (x + y) ≤ 4 * q)
    (xa : x ≤ 2 * a) (yb : y ≤ 2 * b) (xs : x ≤ a + b) (ys : y ≤ a + b)
    (zero : a + b = 0 → q = 0) :
    (a = 0 ∧ b = 0 ∧ x = 0 ∧ y = 0 ∧ F = 4 * V + 4 ∧ q = 0) ∨
    (((a = 1 ∧ b = 0) ∨ (a = 0 ∧ b = 1)) ∧ x = 0 ∧ y = 0 ∧ F + 2 = 4 * V ∧ q = 0) ∨
    (((a = 1 ∧ b = 0 ∧ x = 1 ∧ y = 0) ∨ (a = 0 ∧ b = 1 ∧ x = 0 ∧ y = 1)) ∧ F + 2 = 4 * V ∧ q = 1) ∨
    (a = 1 ∧ b = 1 ∧ x = 2 ∧ y = 2 ∧ F + 4 = 4 * V ∧ q = 2) := by
  have s2 : a + b ≤ 2 := by omega
  have cases : (a = 0 ∧ b = 0) ∨ (a = 1 ∧ b = 0) ∨ (a = 0 ∧ b = 1) ∨ (a = 2 ∧ b = 0) ∨ (a = 1 ∧ b = 1) ∨
      (a = 0 ∧ b = 2) := by omega
  rcases cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have q0 := zero rfl
    exact Or.inl (by omega)
  · clear zero
    by_cases x0 : x = 0
    · exact Or.inr (Or.inl ⟨Or.inl ⟨rfl, rfl⟩, by omega⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨Or.inl (by omega), by omega⟩))
  · clear zero
    by_cases y0 : y = 0
    · exact Or.inr (Or.inl ⟨Or.inr ⟨rfl, rfl⟩, by omega⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨Or.inr (by omega), by omega⟩))
  · omega
  · clear zero
    exact Or.inr (Or.inr (Or.inr (by omega)))
  · omega

/-- **The profiles.** If v - u = 8V + 8, the levels at ±2, the marks, F, the origin weights and the origin doubles have one of
the listed values: s = 0, s = 1 without marks, s = 1 with one mark, or a = b = 1 with two marks on each side. These are necessary
alternatives, and no orientation of the origin doubles relative to a mark is asserted. -/
theorem eight_equality_profiles (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v)
    (heq : v - u = 8 * (rayRises u v true + rayRises u v false) + 8) :
    let V := rayRises u v true + rayRises u v false
    let F := lapTally u (CrossesRay (-2)) (v-u) + lapTally u (CrossesRay 2) (v-u)
    let a := columnLevel u v (-2)
    let b := columnLevel u v 2
    let x := lapTally u (blockDouble (-1,0) .left) (v-u)
    let y := lapTally u (blockDouble (1,0) .right) (v-u)
    let W := edgeWeight u v ⟨(0,0),Side.west⟩
    let E := edgeWeight u v ⟨(0,0),Side.east⟩
    let dL := lapTally u (blockDouble (0,0) .left) (v-u)
    let dR := lapTally u (blockDouble (0,0) .right) (v-u)
    let B := 4 * (V + 1)
    let flat := W = B ∧ E = B ∧ dL = 0 ∧ dR = 0
    (a = 0 ∧ b = 0 ∧ x = 0 ∧ y = 0 ∧ F = 4 * V + 4 ∧ flat) ∨
    (((a = 1 ∧ b = 0) ∨ (a = 0 ∧ b = 1)) ∧ x = 0 ∧ y = 0 ∧ F + 2 = 4 * V ∧ flat) ∨
    (((a = 1 ∧ b = 0 ∧ x = 1 ∧ y = 0) ∨ (a = 0 ∧ b = 1 ∧ x = 0 ∧ y = 1)) ∧
      F + 2 = 4 * V ∧
      ((W = B ∧ E = B + 4 ∧ dL = 3 ∧ dR = 1) ∨
       (W = B + 4 ∧ E = B ∧ dL = 1 ∧ dR = 3))) ∨
    (a = 1 ∧ b = 1 ∧ x = 2 ∧ y = 2 ∧ F + 4 = 4 * V ∧
      ((W = B ∧ E = B + 8 ∧ dL = 6 ∧ dR = 2) ∨
       (W = B + 4 ∧ E = B + 4 ∧ dL = 4 ∧ dR = 4) ∨
       (W = B + 8 ∧ E = B ∧ dL = 2 ∧ dR = 6))) := by
  intro V F a b x y W E dL dR B flat
  obtain ⟨p, r, hW, hE, hL, hR, hd, rises, balance, marked, xa, yb, xs, ys⟩ :=
    eight_equality_accounting u v hu hv huv h heq
  have zero : a + b = 0 → p + r = 0 := by
    intro hs
    have gap : 8 * V + 8 + (dL + dR) ≤ v - u := zero_double_rise_bound u v hu hv huv h hs
    have heq' : v - u = 8 * V + 8 := heq
    have hd' : dL + dR = 4 * (p + r) := hd
    clear_value V dL dR a b
    omega
  have balance' : 2 * F + 4 * (p + r) + 12 * (a + b) = 8 * V + 8 + 4 * (x + y) := hd ▸ balance
  have marked' : 2 * (x + y) ≤ 4 * (p + r) := hd ▸ marked
  have hW' : W = 4 * (V + 1 + p) := hW
  have hE' : E = 4 * (V + 1 + r) := hE
  have hL' : dL = p + 3 * r := hL
  have hR' : dR = 3 * p + r := hR
  have key := level_arithmetic (V := V) (F := F) rises balance' marked' xa yb xs ys zero
  have hB : B = 4 * (V + 1) := rfl
  have mkFlat : p + r = 0 → flat := by
    intro q0
    show W = B ∧ E = B ∧ dL = 0 ∧ dR = 0
    clear_value B W E dL dR V
    omega
  rcases key with ⟨ha, hb, hx, hy, hF, q⟩ | ⟨hab, hx, hy, hF, q⟩ | ⟨hab, hF, q⟩ | ⟨ha, hb, hx, hy, hF, q⟩
  · exact Or.inl ⟨ha, hb, hx, hy, hF, mkFlat q⟩
  · exact Or.inr (Or.inl ⟨hab, hx, hy, hF, mkFlat q⟩)
  · refine Or.inr (Or.inr (Or.inl ⟨hab, hF, ?_⟩))
    clear_value B W E dL dR V
    omega
  · refine Or.inr (Or.inr (Or.inr ⟨ha, hb, hx, hy, hF, ?_⟩))
    clear_value B W E dL dR V
    omega

/-! ## Levels and tightness -/

/-- **The levels.** If v - u = 8V + 8, then s ≤ 2, F = 4V + 4 exactly if s = 0, the bound 4V ≤ F + 2s is an equality exactly if
s > 0, and s = 2 exactly if both levels are one. -/
theorem eight_equality_levels (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v)
    (heq : v - u = 8 * (rayRises u v true + rayRises u v false) + 8) :
    let V := rayRises u v true + rayRises u v false
    let F := lapTally u (CrossesRay (-2)) (v-u) + lapTally u (CrossesRay 2) (v-u)
    let a := columnLevel u v (-2)
    let b := columnLevel u v 2
    let s := a + b
    s ≤ 2 ∧ (s = 0 ↔ F = 4 * V + 4) ∧
    (0 < s ↔ 4 * V = F + 2 * s) ∧ (s = 2 ↔ a = 1 ∧ b = 1) := by
  intro V F a b s
  have hs : s = a + b := rfl
  have key : (a = 0 ∧ b = 0 ∧ F = 4 * V + 4) ∨ (a = 1 ∧ b = 0 ∧ F + 2 = 4 * V) ∨
      (a = 0 ∧ b = 1 ∧ F + 2 = 4 * V) ∨ (a = 1 ∧ b = 1 ∧ F + 4 = 4 * V) := by
    rcases eight_equality_profiles u v hu hv huv h heq with
      ⟨ha, hb, _, _, hF, _⟩ | ⟨⟨ha, hb⟩ | ⟨ha, hb⟩, _, _, hF, _⟩ |
      ⟨⟨ha, hb, _, _⟩ | ⟨ha, hb, _, _⟩, hF, _⟩ | ⟨ha, hb, _, _, hF, _⟩
    · exact Or.inl ⟨ha, hb, hF⟩
    · exact Or.inr (Or.inl ⟨ha, hb, hF⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨ha, hb, hF⟩))
    · exact Or.inr (Or.inl ⟨ha, hb, hF⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨ha, hb, hF⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨ha, hb, hF⟩))
  clear_value s F V a b
  rcases key with ⟨ha, hb, hF⟩ | ⟨ha, hb, hF⟩ | ⟨ha, hb, hF⟩ | ⟨ha, hb, hF⟩ <;>
    refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

/-- **Tightness on each ray.** If v - u = 8V + 8 and s > 0, then `ray_rises_bound` is an equality on both rays. This is the
hypothesis of `ray_rises_tight`. -/
theorem eight_equality_positive_ray (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v)
    (heq : v - u = 8 * (rayRises u v true + rayRises u v false) + 8)
    (hs : 0 < columnLevel u v (-2) + columnLevel u v 2) (west : Bool) :
    4 * rayRises u v west =
      lapTally u (CrossesRay (riseColumn west 0)) (v-u) + 2 * riseLevel u v west 0 := by
  have total : 4 * (rayRises u v true + rayRises u v false) =
      lapTally u (CrossesRay (-2)) (v-u) + lapTally u (CrossesRay 2) (v-u) +
      2 * (columnLevel u v (-2) + columnLevel u v 2) :=
    (eight_equality_levels u v hu hv huv h heq).2.2.1.mp hs
  have w : 4 * rayRises u v true ≤ lapTally u (CrossesRay (-2)) (v-u) + 2 * columnLevel u v (-2) :=
    ray_rises_bound u v hu hv huv h true
  have e : 4 * rayRises u v false ≤ lapTally u (CrossesRay 2) (v-u) + 2 * columnLevel u v 2 :=
    ray_rises_bound u v hu hv huv h false
  cases west
  · show 4 * rayRises u v false = lapTally u (CrossesRay 2) (v-u) + 2 * columnLevel u v 2
    omega
  · show 4 * rayRises u v true = lapTally u (CrossesRay (-2)) (v-u) + 2 * columnLevel u v (-2)
    omega

end TurmiteLean.Highways.PlateauBoundary
