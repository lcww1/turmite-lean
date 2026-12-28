import Threshold

/-! Upper and lower implications for a single exterior count. The lower
comparison uses the M5 diagonal bound from the layer-visits study. -/
set_option autoImplicit false
namespace TurmiteLean.Highways.PhaseOne
open Memory Short MillerMirror Filter Asymptotics
open Real (log)

def area (T : ℕ) := (2 * R T + 1)^2

theorem area_bound (T : ℕ) : active T ≤ area T := by
  let a := (Finset.Icc (-(R T:ℤ)) (R T:ℤ))
  have incl : Window.sitesRead world T ⊆ a ×ˢ a := by
    intro z hz
    obtain ⟨t,mem,rfl⟩ := Finset.mem_image.mp hz
    have h := Uniform.distance 1 (Finset.mem_range.mp mem).le
    have h' : Ant.norm (Window.walk world t).p ≤ R T := by
      change Ant.norm (Window.walk (Uniform.world 1) t).p ≤ Uniform.R 1 T
      rw [Uniform.pose_at]
      exact h
    simp only [a,Finset.mem_product,Finset.mem_Icc]
    unfold Ant.norm at h'
    omega
  have eq : a.card = 2 * R T + 1 := by simp [a, Int.card_Icc]; omega
  exact (Finset.card_le_card incl).trans_eq (by rw [Finset.card_product,eq,area,sq])

theorem area_clock (d T : ℕ) : 5*C d T ≤ 2*I d T + 2*area T := by
  have a := cap d T
  rw [snapshot_eq] at a
  have b := fours_le T
  have c := area_bound T
  omega

def rich (d T : ℕ) := 40 * area T ≤ C d T

theorem rich_reads {d T : ℕ} (r : rich d T) : 99 * area T ≤ I d T := by
  have := area_clock d T
  unfold rich at r; omega

theorem paid_interior {d T : ℕ} (r : rich d T) : ∀ j ≤ d, Good j T :=
  original_cut (area_bound T) (.inr r)

theorem shell_paid {T m d : ℕ} (ht : First T) (far : d + m < R T)
    (count : 40 * area T ≤ A (landing T) m T) : ∀ j ≤ d, Good j T :=
  paid_interior (show rich d T from count.trans (record_shell ht far))

theorem sparse_time (d T : ℕ) (miss : ¬rich d T) :
    (T:ℝ) ≤ 1400 * ((R T:ℝ)+1)^2 * (28/3:ℝ)^(d+1) := by
  have small : H (d+1) T ≤ 98 * area T + 7 := by
    have := local_time d T
    unfold rich at miss; omega
  have x : (H (d+1) T : ℝ) ≤ 98 * (2*(R T:ℝ)+1)^2 + 7 := by
    unfold area at small; exact_mod_cast small
  have y : (T:ℝ) ≤ (10/3:ℝ) * (28/3:ℝ)^(d+1) *
      ((H (d+1) T:ℝ) + 8*((R T:ℝ)+1)) :=
    Uniform.outside_visits 1 (d+1) T (by omega)
  refine y.trans ?_
  rw [mul_right_comm (10/3:ℝ)]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  nlinarith [Nat.cast_nonneg (α:=ℝ) (R T),sq_nonneg (R T:ℝ)]

theorem sparse_log (d T : ℕ) (ht : 1 ≤ T) (miss : ¬rich d T) :
    log T ≤ log 1400 + 2*log ((R T:ℝ)+1) + ((d:ℝ)+1)*log (28/3) := by
  have u : (0:ℝ) < T := by exact_mod_cast ht
  have k := Real.log_le_log u (sparse_time d T miss)
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity),
      Real.log_pow,Real.log_pow] at k
  norm_num at k
  exact k

/-- Along logarithmically bounded prefixes every sufficiently shallow cut
carries at least forty times the whole bounding-square area in crossings. -/
theorem no_sparse (a : ℝ) (ha : 0 ≤ a) (k : ℕ)
    (hk : a * log (28/3) < k) :
    ∃ b : ℕ, ∀ T : ℕ, 1 ≤ T → (R T:ℝ) ≤ a * log T → b < R T →
      ∀ d : ℕ, k*d ≤ R T → rich d T := by
  have hlog : 0 < log (28/3) := Real.log_pos (by norm_num)
  have kp : (0:ℝ) < k := lt_of_le_of_lt (by positivity) hk
  let δ := ((k:ℝ) - a*log (28/3))/(2*k)
  have hδ : 0 < δ := div_pos (by linarith) (by positivity)
  have id : 2*δ*k = (k:ℝ)-a*log (28/3) := by unfold δ;field_simp
  let B := a * log 1400 + δ + 2*a*log ((2*a+1)/δ) + a * log (28/3)
  obtain ⟨b,hb⟩ := exists_nat_gt (B/δ)
  refine ⟨b, fun T ht small big d close => ?_⟩
  by_contra miss
  have u := mul_le_mul_of_nonneg_left (sparse_log d T ht miss) ha
  have v := Uniform.absorb a (R T) δ ha (by positivity) hδ
  have bound : B < δ*(R T:ℝ) := by
    rw [mul_comm]
    exact (div_lt_iff₀ hδ).mp (hb.trans (by exact_mod_cast big))
  have rem : a*log (28/3)*d ≤ (1-2*δ)*(R T:ℝ) := by
    apply le_of_mul_le_mul_left _ kp
    have w : (k:ℝ)*d ≤ (R T:ℝ) := by exact_mod_cast close
    have b1 := mul_le_mul_of_nonneg_left w (show 0 ≤ a*log (28/3) by positivity)
    have b2 := congrArg (fun z : ℝ => z * R T) id
    linarith
  unfold B at bound
  linarith

end TurmiteLean.Highways.PhaseOne
