import TurmiteLean.Highways.PlateauBoundary.YDiagonalCount

/-!
# Visits, second link and mask at H₂ in the profile (3, 0)

**Setting.** u < v are odd returns of the blank LLRR history with equal return data, v - u = 8V + 8 and s = 1. The laps m, e, q are as in
`OneLevelDoubles`, and (I, z) is a selected interface in the direction of Y = `pairCell (otherBlock b)`. The side d = `linkSide I z` of
(z, 0) has weight 3 and the opposite side -d has weight 0. Laps are absolute and lie in [u, v). Both directions of d are covered.
In all three results H₂ = (z, 2) is assumed to be visited at e+2.

**Results.** Here t₁ and t₄ are as in `YPostQSchedule`.
* `y_a_four_or_five`: the visit total of H₂ and the weights of its sides d and -d are (4, 0, 4) or (5, 2, 3).
* `y_a_mask_iff`: H₂ is in the return mask exactly in the second case.
* `y_a_mask_schedule`: off the mask H₂ never uses d and has single visits at t₁ and t₄. On the mask it uses d exactly at t₁ and t₄, and
  one of these visits is single and the other double, in either order.

**Route.** The side d is used on both of t₁, t₄ or on neither, so its weight is 0 or 2, and -d has weight 3 or 4. H₂ starts at an even
position in the block K pairing south with d and ends in K, so the total is 0 or 1 modulo 4. The mask changes the parity of the symbol,
so it is read from the parity of the total. For a total of five, H₂ is at offset 1 after e+2. A lap without d and south does not leave
offset 2, and a lap with both is double there. A double at offset 4 would exceed the total.

**Scope.** All statements are necessary conditions. The visit to H₂ at e+2 is a hypothesis. It is not shown that either case occurs.
-/

namespace TurmiteLean.Highways.PlateauBoundary
open TurmiteLean.Parity PlateauSixLap PlateauRowZero PlateauEightLap PlateauTenLap PlateauTwelveLap
  PlateauFourteenLap PlateauSixteenLap PlateauSeparation PlateauFirstContact PlateauEighteenLap

namespace YMask
open YDiagonal

/-! ## Arithmetic of the two dates -/

/-- Let a cell start K at a with a single visit by -d and make five visits on [a, v). If d and south are both used at r < t and
neither is used on another lap of (a, t), then one of the visits at r and t is single and the other is double. -/
theorem two_dates {p F R S N cF cR cS cN : Nat → Nat} (H : Hist p F R S N cF cR cS cN) (a r t v : Nat)
    (o1 : a < r) (o2 : r < t) (o3 : t < v) (start : p a % 4 = 0) (stop : p v = p a + 5) (Fa : F a = 0) (Ra : R a = 1)
    (Fr : F r = 1) (Sr : S r = 1) (Ft : F t = 1) (St : S t = 1)
    (off : ∀ k, a < k → k < t → k ≠ r → F k = 0 ∧ S k = 0) :
    (F r + R r = 1 ∧ F t + R t = 2) ∨ (F r + R r = 2 ∧ F t + R t = 1) := by
  have base : p (a+1) = p a + 1 := by
    obtain ⟨-, -, l3, -, -⟩ := H.lap a
    omega
  have atr : p r = p a + 1 ∨ p r = p a + 2 :=
    along (fun k => p k = p a + 1 ∨ p k = p a + 2) (a+1) r (Or.inl base) (fun k k1 k2 ih => by
      obtain ⟨l1, l2, l3, l4, l5⟩ := H.lap k
      have x := off k (by omega) (by omega) (by omega)
      show p (k+1) = p a + 1 ∨ p (k+1) = p a + 2
      omega) r (by omega) (Nat.le_refl r)
  have next : (F r + R r = 1 ∧ p (r+1) = p a + 2) ∨ (F r + R r = 2 ∧ p (r+1) = p a + 4) := by
    obtain ⟨l1, l2, l3, l4, l5⟩ := H.lap r
    omega
  have att : (F r + R r = 1 ∧ p t = p a + 2) ∨ (F r + R r = 2 ∧ 4 ≤ p t - p a) :=
    along (fun k => (F r + R r = 1 ∧ p k = p a + 2) ∨ (F r + R r = 2 ∧ 4 ≤ p k - p a)) (r+1) t (by omega) (fun k k1 k2 ih => by
      obtain ⟨l1, l2, l3, l4, l5⟩ := H.lap k
      have x := off k (by omega) (by omega) (by omega)
      show (F r + R r = 1 ∧ p (k+1) = p a + 2) ∨ (F r + R r = 2 ∧ 4 ≤ p (k+1) - p a)
      omega) t (by omega) (Nat.le_refl t)
  have top := H.mono (t+1) v (by omega)
  obtain ⟨l1, l2, l3, l4, l5⟩ := H.lap t
  omega

/-! ## The mask and the visit total -/

private theorem flip0_parity : ∀ a : Symbol, (flip0 a).val % 2 = (a.val + 1) % 2 := by decide

/-- For equal return data a cell is in the return mask exactly if its visit total is odd. -/
theorem mask_iff_odd_total (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1) (huv : u < v) (h : BlankReturnDataEq u v) (x : Cell) :
    returnMask u v x ↔ visitTotal u v x % 2 = 1 := by
  have total := blankVisitTotal_add_visitTotal (Nat.le_of_lt huv) x
  have su := blank_symbol_val_eq_visitTotal_mod_four u x
  have sv := blank_symbol_val_eq_visitTotal_mod_four v x
  rw [field_eq_toggle u v hu hv h] at sv
  by_cases g : returnMask u v x
  · rw [toggleOn_of _ g] at sv
    have := flip0_parity (lapIter u Parity.blank x)
    exact ⟨fun _ => by omega, fun _ => g⟩
  · rw [toggleOn_of_not _ g] at sv
    exact ⟨fun c => absurd c g, fun c => by omega⟩

/-! ## H₂ on [u, v) -/

section Interface
variable (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1) (huv : u < v) (h : BlankReturnDataEq u v)
  (heq : v - u = 8 * (rayRises u v true + rayRises u v false) + 8)
  (hs : columnLevel u v (-2) + columnLevel u v 2 = 1)
  (b : Rotor) (m e q : Nat) (ha : OneLevelDoubles u v b m e q) (I z : Int) (hy : SelectedOnY u v b I z)
  (hA : edgeWeight u v ⟨(z,0),linkSide I z⟩ = 3) (hB : edgeWeight u v ⟨(z,0),(linkSide I z).opposite⟩ = 0)
include hu hv huv h heq hs ha hy hA hB

/-- The visit total of H₂ and the weights of d and -d, together with the uses of d at t₁ and t₄. -/
theorem second_totals (t₁ t₂ t₃ t₄ t₅ t₆ : Nat) (sch : YPostQSchedule u v e q I z t₁ t₂ t₃ t₄ t₅ t₆)
    (ha2 : 0 < visitCount (lapIter (e+2) Parity.blank) (z,2)) :
    (ind t₁ 0 ⟨(z,2),linkSide I z⟩ = 0 ∧ ind t₄ 0 ⟨(z,2),linkSide I z⟩ = 0 ∧ visitTotal u v (z,2) = 4 ∧
      edgeWeight u v ⟨(z,2),linkSide I z⟩ = 0 ∧ edgeWeight u v ⟨(z,2),(linkSide I z).opposite⟩ = 4) ∨
    (ind t₁ 0 ⟨(z,2),linkSide I z⟩ = 1 ∧ ind t₄ 0 ⟨(z,2),linkSide I z⟩ = 1 ∧ visitTotal u v (z,2) = 5 ∧
      edgeWeight u v ⟨(z,2),linkSide I z⟩ = 2 ∧ edgeWeight u v ⟨(z,2),(linkSide I z).opposite⟩ = 3) := by
  obtain ⟨start, -, -, both, off, -⟩ :=
    second_facts u v hu hv huv h heq hs b m e q ha I z hy hA hB t₁ t₂ t₃ t₄ t₅ t₆ sch ha2
  obtain ⟨lo, hi, -⟩ := y_a_diagonal_count u v hu hv huv h heq hs b m e q ha I z hy hA hB ha2
  obtain ⟨-, -, ⟨q1, -⟩, -⟩ := ha
  obtain ⟨o1, o2, o3, o4, o5, o6, o7, -⟩ := sch
  have W := cell_hist (z,2) (linkSide I z) (linkSide_horizontal I z)
  have c1 : countAt t₁ ⟨(z,2),linkSide I z⟩ = countAt u ⟨(z,2),linkSide I z⟩ :=
    still (c := fun k => countAt k ⟨(z,2),linkSide I z⟩) W.stepF u t₁ (by omega) fun k h1 h2 =>
      off k h1 (by omega) (by omega) (by omega)
  have c2 : countAt t₄ ⟨(z,2),linkSide I z⟩ = countAt (t₁+1) ⟨(z,2),linkSide I z⟩ :=
    still (c := fun k => countAt k ⟨(z,2),linkSide I z⟩) W.stepF (t₁+1) t₄ (by omega) fun k h1 h2 =>
      off k (by omega) (by omega) (by omega) (by omega)
  have c3 : countAt v ⟨(z,2),linkSide I z⟩ = countAt (t₄+1) ⟨(z,2),linkSide I z⟩ :=
    still (c := fun k => countAt k ⟨(z,2),linkSide I z⟩) W.stepF (t₄+1) v (by omega) fun k h1 h2 =>
      off k (by omega) (by omega) (by omega) (by omega)
  have s1 := countAt_step t₁ ⟨(z,2),linkSide I z⟩
  have s4 := countAt_step t₄ ⟨(z,2),linkSide I z⟩
  have one := ind_le_one t₁ 0 ⟨(z,2),linkSide I z⟩
  have hU := count_opposite u (z,2) (linkSide I z)
  have hV := count_opposite v (z,2) (linkSide I z)
  have mR := countAt_add_edgeWeight (Nat.le_of_lt huv) ⟨(z,2),(linkSide I z).opposite⟩
  have mF := countAt_add_edgeWeight (Nat.le_of_lt huv) ⟨(z,2),linkSide I z⟩
  have total := blankVisitTotal_add_visitTotal (Nat.le_of_lt huv) (z,2)
  have closed := pos_closed u v (z,2) (linkSide I z) (h.2.1 (z,2))
  unfold pos at closed start
  omega

/-- In the case of five visits, one of the visits to H₂ at t₁ and t₄ is single and the other is double. -/
theorem second_dates (t₁ t₂ t₃ t₄ t₅ t₆ : Nat) (sch : YPostQSchedule u v e q I z t₁ t₂ t₃ t₄ t₅ t₆)
    (ha2 : 0 < visitCount (lapIter (e+2) Parity.blank) (z,2)) (five : visitTotal u v (z,2) = 5)
    (F1 : ind t₁ 0 ⟨(z,2),linkSide I z⟩ = 1) (F4 : ind t₄ 0 ⟨(z,2),linkSide I z⟩ = 1) :
    (visitCount (lapIter t₁ Parity.blank) (z,2) = 1 ∧ visitCount (lapIter t₄ Parity.blank) (z,2) = 2) ∨
    (visitCount (lapIter t₁ Parity.blank) (z,2) = 2 ∧ visitCount (lapIter t₄ Parity.blank) (z,2) = 1) := by
  obtain ⟨start, rest, atR, -, off, -⟩ :=
    second_facts u v hu hv huv h heq hs b m e q ha I z hy hA hB t₁ t₂ t₃ t₄ t₅ t₆ sch ha2
  have single := single_of_second u v hu hv huv h heq hs b m e q ha I z hy hA hB ha2
  obtain ⟨hq, -⟩ := y_six_quiet_laps u v hu hv huv h heq hs b m e q ha I z hy
  obtain ⟨-, ⟨e1, -⟩, -⟩ := ha
  obtain ⟨o1, o2, o3, o4, o5, o6, o7, -, -, -, -, -, -, -, south⟩ := sch
  have W := cell_hist (z,2) (linkSide I z) (linkSide_horizontal I z)
  have offS : ∀ k, u ≤ k → k < v → k ≠ t₁ → k ≠ t₄ → ind k 0 ⟨(z,2),Side.south⟩ = 0 := fun k h1 h2 h3 h4 =>
      (ind_zero_iff k 0 _).mpr fun g => by
    rcases (south k h1 h2).1.mp g with x | x | x
    · exact h3 x
    · exact h4 x
    · have := x.2
      omega
  have S1 := (ind_one_iff t₁ 0 _).mpr ((south t₁ (by omega) (by omega)).1.mpr (Or.inl rfl))
  have S4 := (ind_one_iff t₄ 0 _).mpr ((south t₄ (by omega) (by omega)).1.mpr (Or.inr (Or.inl rfl)))
  -- H₂ is not visited before e+2
  have pA : pos (z,2) (linkSide I z) (e+2) = pos (z,2) (linkSide I z) u :=
    still (X := fun k => ind k 0 ⟨(z,2),linkSide I z⟩ + ind k 0 ⟨(z,2),(linkSide I z).opposite⟩)
      (fun k => (W.lap k).2.2.1.trans (Nat.add_assoc _ _ _)) u (e+2) (by omega) fun k h1 h2 => by
        have := rest k h1 h2
        show ind k 0 ⟨(z,2),linkSide I z⟩ + ind k 0 ⟨(z,2),(linkSide I z).opposite⟩ = 0
        omega
  have pV : pos (z,2) (linkSide I z) v = pos (z,2) (linkSide I z) u + 5 := by
    have := blankVisitTotal_add_visitTotal (Nat.le_of_lt huv) (z,2)
    unfold pos
    omega
  have dates := two_dates W (e+2) t₁ t₄ v (by omega) (by omega) (by omega) (by omega) (by omega)
    (off (e+2) (by omega) (by omega) (by omega) (by omega)) atR F1 S1 F4 S4
    fun k h1 h2 h3 => ⟨off k (by omega) (by omega) h3 (by omega), offS k (by omega) (by omega) h3 (by omega)⟩
  have v1 : _ = visitCount (lapIter t₁ Parity.blank) (z,2) := ind_opp t₁ 0 (z,2) (linkSide I z)
  have v4 : _ = visitCount (lapIter t₄ Parity.blank) (z,2) := ind_opp t₄ 0 (z,2) (linkSide I z)
  rw [← v1, ← v4]
  exact dates

end Interface

end YMask

/-! ## Targets -/

open YMask in
/-- **Four or five visits.** In the profile (3, 0) let H₂ = (z, 2) be visited at e+2. Then H₂ has four visits on [u, v), all by the side
away from I, or five visits, two of them by `linkSide I z`. -/
theorem y_a_four_or_five (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v)
    (heq : v - u = 8 * (rayRises u v true + rayRises u v false) + 8)
    (hs : columnLevel u v (-2) + columnLevel u v 2 = 1)
    (b : Rotor) (m e q : Nat) (ha : OneLevelDoubles u v b m e q)
    (I z : Int) (hy : SelectedOnY u v b I z)
    (hA : edgeWeight u v ⟨(z,0),linkSide I z⟩ = 3)
    (hB : edgeWeight u v ⟨(z,0),(linkSide I z).opposite⟩ = 0)
    (ha2 : 0 < visitCount (lapIter (e+2) Parity.blank) (z,2)) :
    (visitTotal u v (z,2) = 4 ∧ edgeWeight u v ⟨(z,2),linkSide I z⟩ = 0 ∧
      edgeWeight u v ⟨(z,2),(linkSide I z).opposite⟩ = 4) ∨
    (visitTotal u v (z,2) = 5 ∧ edgeWeight u v ⟨(z,2),linkSide I z⟩ = 2 ∧
      edgeWeight u v ⟨(z,2),(linkSide I z).opposite⟩ = 3) := by
  obtain ⟨t₁, t₂, t₃, t₄, t₅, t₆, sch⟩ := y_three_post_q_schedule u v hu hv huv h heq hs b m e q ha I z hy hA hB
  exact (second_totals u v hu hv huv h heq hs b m e q ha I z hy hA hB t₁ t₂ t₃ t₄ t₅ t₆ sch ha2).imp (·.2.2) (·.2.2)

open YMask in
/-- **The mask decides the case.** In the profile (3, 0) let H₂ = (z, 2) be visited at e+2. Then H₂ is in the return mask exactly if it has
five visits, and exactly if its side `linkSide I z` has weight 2. Otherwise it has four visits and this weight is 0. -/
theorem y_a_mask_iff (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v)
    (heq : v - u = 8 * (rayRises u v true + rayRises u v false) + 8)
    (hs : columnLevel u v (-2) + columnLevel u v 2 = 1)
    (b : Rotor) (m e q : Nat) (ha : OneLevelDoubles u v b m e q)
    (I z : Int) (hy : SelectedOnY u v b I z)
    (hA : edgeWeight u v ⟨(z,0),linkSide I z⟩ = 3)
    (hB : edgeWeight u v ⟨(z,0),(linkSide I z).opposite⟩ = 0)
    (ha2 : 0 < visitCount (lapIter (e+2) Parity.blank) (z,2)) :
    (returnMask u v (z,2) ↔ visitTotal u v (z,2) = 5) ∧
    (returnMask u v (z,2) ↔ edgeWeight u v ⟨(z,2),linkSide I z⟩ = 2) ∧
    (¬ returnMask u v (z,2) ↔ visitTotal u v (z,2) = 4) ∧
    (¬ returnMask u v (z,2) ↔ edgeWeight u v ⟨(z,2),linkSide I z⟩ = 0) := by
  have cases := y_a_four_or_five u v hu hv huv h heq hs b m e q ha I z hy hA hB ha2
  rw [mask_iff_odd_total u v hu hv huv h (z,2)]
  omega

open YMask in
/-- **The dates at H₂.** In the profile (3, 0) let H₂ = (z, 2) be visited at e+2. Off the return mask H₂ never uses `linkSide I z` and has
single visits at t₁ and t₄. On the mask it uses this side exactly at t₁ and t₄, once in a single and once in a double visit. -/
theorem y_a_mask_schedule (u v : Nat) (hu : u % 2 = 1) (hv : v % 2 = 1)
    (huv : u < v) (h : BlankReturnDataEq u v)
    (heq : v - u = 8 * (rayRises u v true + rayRises u v false) + 8)
    (hs : columnLevel u v (-2) + columnLevel u v 2 = 1)
    (b : Rotor) (m e q : Nat) (ha : OneLevelDoubles u v b m e q)
    (I z : Int) (hy : SelectedOnY u v b I z)
    (hA : edgeWeight u v ⟨(z,0),linkSide I z⟩ = 3)
    (hB : edgeWeight u v ⟨(z,0),(linkSide I z).opposite⟩ = 0)
    (t₁ t₂ t₃ t₄ t₅ t₆ : Nat) (sch : YPostQSchedule u v e q I z t₁ t₂ t₃ t₄ t₅ t₆)
    (ha2 : 0 < visitCount (lapIter (e+2) Parity.blank) (z,2)) :
    (¬ returnMask u v (z,2) ∧ visitTotal u v (z,2) = 4 ∧
      (∀ k, u ≤ k → k < v → ¬ OnGamma (lapIter k Parity.blank) ⟨(z,2),linkSide I z⟩) ∧
      visitCount (lapIter t₁ Parity.blank) (z,2) = 1 ∧ visitCount (lapIter t₄ Parity.blank) (z,2) = 1) ∨
    (returnMask u v (z,2) ∧ visitTotal u v (z,2) = 5 ∧
      (∀ k, u ≤ k → k < v → (OnGamma (lapIter k Parity.blank) ⟨(z,2),linkSide I z⟩ ↔ k = t₁ ∨ k = t₄)) ∧
      ((visitCount (lapIter t₁ Parity.blank) (z,2) = 1 ∧ visitCount (lapIter t₄ Parity.blank) (z,2) = 2) ∨
       (visitCount (lapIter t₁ Parity.blank) (z,2) = 2 ∧ visitCount (lapIter t₄ Parity.blank) (z,2) = 1))) := by
  have mask := mask_iff_odd_total u v hu hv huv h (z,2)
  obtain ⟨-, -, -, -, off, -⟩ :=
    YDiagonal.second_facts u v hu hv huv h heq hs b m e q ha I z hy hA hB t₁ t₂ t₃ t₄ t₅ t₆ sch ha2
  have missing := y_row_two_missing_link u v hu hv huv h heq hs b m e q ha I z hy hA hB t₁ t₂ t₃ t₄ t₅ t₆ sch
  have q1 : u ≤ q := ha.2.2.1.1
  rcases second_totals u v hu hv huv h heq hs b m e q ha I z hy hA hB t₁ t₂ t₃ t₄ t₅ t₆ sch ha2 with
    ⟨F1, F4, total, -⟩ | ⟨F1, F4, total, -⟩
  · obtain ⟨o1, o2, o3, o4, o5, o6, o7, -, -, -, -, -, -, -, south⟩ := sch
    have free : ∀ k, u ≤ k → k < v → ¬ OnGamma (lapIter k Parity.blank) ⟨(z,2),linkSide I z⟩ := fun k h1 h2 => by
      refine (ind_zero_iff k 0 _).mp ?_
      by_cases x : k = t₁
      · rw [x]; exact F1
      · by_cases y : k = t₄
        · rw [y]; exact F4
        · exact off k h1 h2 x y
    have date : ∀ k, u ≤ k → k < v → (k = t₁ ∨ k = t₄) → visitCount (lapIter k Parity.blank) (z,2) = 1 := fun k h1 h2 g =>
      ((missing k h1 h2 (Or.inr (Or.inr g)) (free k h1 h2)).2.2.2.2.2.1
        ((south k h1 h2).1.mpr (g.imp_right Or.inl))).1
    exact Or.inl ⟨fun g => by have := mask.mp g; omega, total, free, date t₁ (by omega) (by omega) (Or.inl rfl),
      date t₄ (by omega) (by omega) (Or.inr rfl)⟩
  · refine Or.inr ⟨mask.mpr (by omega), total, fun k h1 h2 => ⟨fun g => ?_, fun g => ?_⟩,
      second_dates u v hu hv huv h heq hs b m e q ha I z hy hA hB t₁ t₂ t₃ t₄ t₅ t₆ sch ha2 total F1 F4⟩
    · refine Classical.byContradiction fun n => ?_
      exact (ind_zero_iff k 0 _).mp (off k h1 h2 (fun x => n (Or.inl x)) fun x => n (Or.inr x)) g
    · refine (ind_one_iff k 0 _).mp ?_
      rcases g with x | x <;> rw [x]
      · exact F1
      · exact F4

end TurmiteLean.Highways.PlateauBoundary
