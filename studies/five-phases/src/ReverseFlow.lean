import PhaseFlow

/-! The positive-density cut condition is also necessary. -/
set_option autoImplicit false
namespace TurmiteLean.Highways.Uniform
open Asymptotics Filter Real
open Window (sitesRead weight)
variable (a : Fin 5)

theorem mass_bound (d T : ℕ) : spent a d T ≤ 24 * (R a T + 1)^2 := by
  classical
  have z : edgeSet (world a) d T ⊆ PhaseOne.box (R a T + 1) :=
    (Finset.filter_subset _ _).trans (read_box a T)
  have h : spent a d T ≤ ∑ _ ∈ edgeSet (world a) d T, (6 : ℕ) := by
    unfold spent mass
    apply Finset.sum_le_sum
    intro x _
    have c := Window.weight_le ((world a).v x)
    split at c <;> omega
  rw [Finset.sum_const,smul_eq_mul] at h
  have b := Finset.card_le_card z
  rw [PhaseOne.box_size] at b
  nlinarith

theorem large_loss (d T : ℕ) (ht : 1 ≤ T) (miss : ¬ Good a d T) :
    log T ≤ log 20000000 + 2*log ((R a T:ℝ)+1) + (↑(d+1:ℕ):ℝ)*log (28/3) := by
  have b := mass_bound a d T
  unfold Good at miss
  have k : (H a (d+1) T:ℝ) ≤ 1176 * ((R a T:ℝ)+1)^2 := by
    exact_mod_cast (by omega : H a (d+1) T ≤ 1176 * (R a T+1)^2)
  have big : 10/3 * (H a (d+1) T + extra a T) ≤ 20000000 * ((R a T:ℝ)+1)^2 := by
    unfold extra
    nlinarith [Nat.cast_nonneg (α := ℝ) (R a T)]
  have h := outside_visits a (d+1) T (by omega)
  rw [mul_right_comm (10/3:ℝ)] at h
  have u : (0:ℝ) < T := by exact_mod_cast ht
  have v := Real.log_le_log u (h.trans (mul_le_mul_of_nonneg_right big (by positivity)))
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity),
      Real.log_pow,Real.log_pow] at v
  norm_num at v ⊢
  exact v

theorem good_inner (A : ℝ) (ha : 0 ≤ A) (k : ℕ)
    (hk : A * log (28/3) < k) :
    ∃ b : ℕ, ∀ T : ℕ, 1 ≤ T → (R a T:ℝ) ≤ A * log T → b < R a T →
      ∀ r : ℕ, k*r < R a T → Good a r T := by
  have hlog : 0 < log (28/3) := Real.log_pos (by norm_num)
  have kp : (0:ℝ) < k := lt_of_le_of_lt (by positivity) hk
  let δ := ((k:ℝ) - A*log (28/3))/(2*k)
  have hδ : 0 < δ := div_pos (by linarith) (by positivity)
  have id : 2*δ*k = (k:ℝ)-A*log (28/3) := by unfold δ;field_simp
  let C := A * log 20000000 + δ + 2*A*log ((2*A+1)/δ) + A * log (28/3)
  obtain ⟨b,hb⟩ := exists_nat_gt (C/δ)
  refine ⟨b, fun T ht small big d close => ?_⟩
  by_contra miss
  have u := mul_le_mul_of_nonneg_left (large_loss a d T ht miss) ha
  have v := absorb A (R a T) δ ha (by positivity) hδ
  have bound : C < δ*(R a T:ℝ) := by
    rw [mul_comm]
    exact (div_lt_iff₀ hδ).mp (hb.trans (by exact_mod_cast big))
  have rem : A*log (28/3)*((d+1:ℕ):ℝ) ≤ (1-2*δ)*(R a T:ℝ) + A*log (28/3) := by
    apply le_of_mul_le_mul_left _ kp
    have w : (k:ℝ)*((d+1:ℕ):ℝ) ≤ (R a T:ℝ)+k := by
      exact_mod_cast (by rw [Nat.mul_succ];omega : k*(d+1) ≤ R a T+k)
    have b1 := mul_le_mul_of_nonneg_left w (show 0 ≤ A*log (28/3) by positivity)
    have b2 := congrArg (fun z : ℝ => z * R a T) id
    linarith
  unfold C at bound
  linarith


theorem dense_of_upper (up : (fun T : ℕ => (R a T:ℝ)) =O[atTop] fun T : ℕ => log T) :
    Density a := by
  obtain ⟨A,hA⟩ := up.bound
  let C := |A|+1
  have cp : 0 ≤ C := by unfold C; positivity
  obtain ⟨k,hk⟩ := exists_nat_gt (C * log (28/3))
  have kp : 0 < k := by
    have t : (0:ℝ) < k := lt_of_le_of_lt (mul_nonneg cp (Real.log_nonneg (by norm_num))) hk
    exact_mod_cast t
  obtain ⟨b,hb⟩ := good_inner a C cp k hk
  obtain ⟨n,hn⟩ := eventually_atTop.1 (hA.and (RRRLL.tendsto_log.eventually_ge_atTop 0))
  let L := max b ((Finset.range n).sup (R a))
  refine ⟨k,L,fun T first => ?_⟩
  by_cases large : L < R a T
  · have nt : n ≤ T := by
      by_contra! h
      have c := Finset.le_sup (f := R a) (Finset.mem_range.mpr h)
      unfold L at large
      omega
    obtain ⟨ha,hl⟩ := hn T nt
    simp only [Real.norm_of_nonneg (Nat.cast_nonneg _),Real.norm_of_nonneg hl] at ha
    have h := ha.trans (mul_le_mul_of_nonneg_right (show A ≤ C by unfold C; linarith [le_abs_self A]) hl)
    have g := hb T first.1 h ((le_max_left _ _).trans_lt large)
    have enough (d : ℕ) : R a T ≤ k * count a T d ∨ d ≤ count a T d := by
      induction d with
      | zero => exact Or.inr (Nat.zero_le _)
      | succ d ih =>
        rw [count]
        split
        · rw [Nat.mul_add,mul_one]; omega
        · rename_i no
          rw [Nat.add_zero]
          have x : R a T ≤ k*d := le_of_not_gt fun l => no (g d l)
          exact Or.inl (ih.elim id (fun y => x.trans (Nat.mul_le_mul_left k y)))
    rcases enough (R a T) with u|u
    · omega
    · exact (u.trans (Nat.le_mul_of_pos_left _ kp)).trans (Nat.le_add_right _ _)
  · omega

theorem flow_iff :
    ((fun T : ℕ => (R a T : ℝ)) =Θ[atTop] fun T : ℕ => log T) ↔ Density a :=
  ⟨fun h => dense_of_upper a h.1,
    fun h => order a (frequent_of_solid a (solid_of_upper a (flow_upper a h)))⟩

end TurmiteLean.Highways.Uniform
