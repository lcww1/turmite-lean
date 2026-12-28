import CrossingBudget

/-!
A partial converse can be strengthened. With logarithmic growth the positive
net loss beyond a shallow ring is eventually smaller than ANY prescribed
positive fraction of that ring's crossings, uniformly over the shallow rings.
This uses Broad of the independent LLRRL crossing study.
-/
set_option autoImplicit false
namespace TurmiteLean.Highways.PhaseOne.Budget
open Filter Asymptotics

theorem upper_of_many (den : Many) :
    (fun T : ℕ => (R T : ℝ)) =O[atTop] fun T : ℕ => Real.log T := by
  obtain ⟨K,b,k,a,Hk⟩ := den
  have poslog := Real.log_pos (growth K)
  refine IsBigO.of_bound (k * (1/Real.log (base K) + (skip b:ℝ)) + a) ?_
  filter_upwards [eventually_ge_atTop 1, RRRLL.tendsto_log.eventually_ge_atTop 1] with T pos hl
  have ex : ∃ t : ℕ, 1 ≤ t ∧ R T ≤ R t := ⟨T,pos,le_rfl⟩
  let t := Nat.find ex
  obtain ⟨ht,ge⟩ := Nat.find_spec ex
  have first : First t := by
    refine ⟨ht,fun u hu ut => lt_of_lt_of_le ?_ ge⟩
    exact lt_of_not_ge (fun h => Nat.find_min ex ut ⟨hu,h⟩)
  have le : t ≤ T := Nat.find_min' ex ⟨pos,le_rfl⟩
  have hlog := Real.log_le_log (show (0:ℝ)<t by exact_mod_cast ht)
    (show (t:ℝ)≤T by exact_mod_cast le)
  have ct := (obstruction K b t ht).trans (add_le_add_left
    (div_le_div_of_nonneg_right hlog poslog.le) (skip b:ℝ))
  have cc : (tally K b t (R t) : ℝ) ≤ (1/Real.log (base K)+(skip b:ℝ))*Real.log T := by
    rw [add_mul, one_div, inv_mul_eq_div]
    exact ct.trans (add_le_add_right (le_mul_of_one_le_right (by positivity) hl) _)
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by linarith)]
  calc
    _ ≤ (k:ℝ) * tally K b t (R t) + a := by exact_mod_cast ge.trans (Hk t first)
    _ ≤ (k:ℝ) * ((1/Real.log (base K)+(skip b:ℝ))*Real.log T) + a * Real.log T :=
      add_le_add (mul_le_mul_of_nonneg_left cc (by positivity))
        (le_mul_of_one_le_right (by positivity) hl)
    _ = _ := by ring

/-- Excess is tested on the signed board score. No division by zero. -/
def Vanishing : Prop := ∃ k : ℕ, 0 < k ∧ ∀ m : ℕ, ∃ a : ℕ, ∀ t, First t →
    a < R t → ∀ d < R t/k, (m:ℤ) * snapshot (d+1) t ≤ (crossesRing d t : ℤ)

theorem rise (d t : ℕ) :
    C d t ≤ 50*crossesRing d t + 20*area t + 140 := by
  have := area_clock (d+1) t
  have := I_le (d+1) t
  have := local_time d t
  have := split_C d t
  omega

theorem inward {t D : ℕ} (big : 14 ≤ area t) (h : rich D t)
    (j n : ℕ) (hj : j+n ≤ D) :
    200*area t + n*area t ≤ 5*C j t := by
  unfold rich at h
  induction n generalizing j with
  | zero =>
    have := mono t (show j ≤ D by omega)
    omega
  | succ n ih =>
    have u := ih (j+1) (by omega)
    have := rise j t
    have := split_C j t
    rw [Nat.succ_mul n]
    omega

theorem small_charge {t D : ℕ} (big : 14 ≤ area t) (h : rich D t)
    (d m : ℕ) (space : d+500*m ≤ D) :
    (m:ℤ) * snapshot (d+1) t ≤ (crossesRing d t:ℤ) := by
  have u := inward big h d (500*m) space
  rw [Nat.mul_assoc] at u
  have := rise d t
  have paid : 2 * (m * area t) ≤ crossesRing d t := by omega
  have z : snapshot (d+1) t ≤ (2:ℤ)*area t := by
    have := cap (d+1) t
    have := fours_le t
    have := area_bound t
    omega
  refine (mul_le_mul_of_nonneg_left z (Int.natCast_nonneg m)).trans ?_
  rw [mul_left_comm]
  exact_mod_cast paid

theorem vanishes (h : Broad) : Vanishing := by
  obtain ⟨k,b,hk,u⟩ := h
  refine ⟨2*k,by omega,fun m => ⟨b+2+2*k*(500*m),fun t ht large d hd => ?_⟩⟩
  have big : 14 ≤ area t := by
    unfold area
    have r : 5 ≤ 2*R t+1 := by omega
    exact le_trans (by decide : 14 ≤ 5^2) (Nat.pow_le_pow_left r _)
  have v := Nat.mul_div_le (R t) (2*k)
  have w := Nat.mul_le_mul_left (2*k) hd.le
  have l : (2*k)*d ≤ R t := w.trans v
  apply small_charge big (u t ht (by omega))
  rw [Nat.le_div_iff_mul_le hk, Nat.add_mul]
  rw [Nat.mul_assoc, Nat.mul_comm k d] at l
  rw [Nat.mul_assoc 2 k (500*m),Nat.mul_comm k (500*m)] at large
  omega

theorem paid_prefix {K b T j : ℕ} (h : ∀ d < j, Paid K b d T) :
    tally K b T j = j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [tally,ite_eq_left (h _ (by omega)),ih (fun d hd => h d (by omega))]

theorem many (h : Vanishing) : Many := by
  obtain ⟨k,hk,v⟩ := h
  obtain ⟨a,u⟩ := v 1
  refine ⟨1,0,k,k+a,fun t ht => ?_⟩
  by_cases big : a < R t
  · have p : ∀ d < R t/k, Paid 1 0 d t := by
      intro d hd
      simpa [Paid] using u t ht big d hd
    have pref := paid_prefix p
    have le : R t/k ≤ tally 1 0 t (R t) := by
      have g : ∀ n, R t/k ≤ tally 1 0 t (R t/k+n) := by
        intro n
        induction n with
        | zero => exact pref.ge
        | succ n ih =>
          rw [← Nat.add_assoc,tally]
          omega
      have z := g (R t-R t/k)
      rwa [Nat.add_sub_of_le (Nat.div_le_self _ _)] at z
    have := Nat.mod_add_div (R t) k
    have := Nat.mod_lt (R t) hk
    have := Nat.mul_le_mul_left k le
    omega
  · omega

theorem budget_iff : Many ↔
    ((fun T : ℕ => (R T:ℝ)) =Θ[atTop] fun T : ℕ => Real.log T) :=
  ⟨fun h => order (dense_of_broad (broad_of_upper (upper_of_many h))),
   fun h => many (vanishes (broad_of_upper h.1))⟩

theorem vanishing_iff : Vanishing ↔ Many :=
  ⟨many,fun h => vanishes (broad_of_upper (upper_of_many h))⟩

end TurmiteLean.Highways.PhaseOne.Budget
