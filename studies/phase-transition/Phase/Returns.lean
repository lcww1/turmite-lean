import Phase.Uniform
import Mathlib.Data.Nat.Log
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology BigOperators symmDiff
namespace TurmiteLean.Redraw.Probability.Phase
noncomputable section
open Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096
open TurmiteLean.EvenDilation TurmiteLean.Highways TurmiteLean.Redraw.Percolation Ports Home Escape HalfLap Locks Paired Bias
variable {v : Word} {f : Tiles}
variable {p q r t a : ℝ} {E T A B S U Q : Patch} {s : Rotor} {x y z u w c e : Cell} {n k : ℕ}


variable {C : ℝ}

/-- No independence between laps. The input is purely static. -/
theorem fractional (V : Both v) (c : 0 ≤ C) (b : 0 ≤ q) (u : q < 1)
    (g : Annuli v s C q) :
    ∃ η : ℝ, 0 < η ∧ ∀ k : ℕ,
      (∫⁻ w, ENNReal.ofReal ((elapsed k ∅ w : ℝ)^η) ∂weather v) < ∞ := by
  obtain ⟨t,M,a,_,h⟩ := criticalInput V c b u g
  have co : Continuous (fun x : ℝ => (4:ℝ)^x) := by fun_prop (disch:=norm_num)
  have near : ∀ᶠ x in 𝓝[>] (0:ℝ), (4:ℝ)^x < t :=
    ((co.tendsto 0).mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds (by simpa using a))
  obtain ⟨η,d,j⟩ := ((show ∀ᶠ x : ℝ in 𝓝[>] (0:ℝ), 0 < x from self_mem_nhdsWithin).and near).exists
  refine ⟨η,d,fun k => ?_⟩
  calc
    _ ≤ ∫⁻ w, ENNReal.ofReal (((72:ℝ)*k)^η) *
      ENNReal.ofReal (t^rangeLevel s k w) ∂weather v := by
      refine lintegral_mono fun w => ?_
      dsimp only
      rw [← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      have m : (elapsed k ∅ w : ℝ) ≤ 72*k*4^rangeLevel s k w := by
        exact_mod_cast deterministicBound s k w
      refine (Real.rpow_le_rpow (by positivity) m d.le).trans ?_
      rw [Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 4),mul_comm (_:ℝ) η,
        Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 4)]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) j.le _) (by positivity)
    _ < ∞ := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ((h k).trans_lt ENNReal.ofReal_lt_top)

theorem linearLevel (V : Both v) (c : 0 ≤ C) (b : 0 ≤ q) (u : q < 1)
    (g : Annuli v s C q) :
    ∃ D : ℕ, ∀ᵐ w ∂weather v, ∀ᶠ k in atTop, rangeLevel s k w ≤ D*k := by
  obtain ⟨t,M,a,l,h⟩ := criticalInput V c b u g
  obtain ⟨D,d⟩ := pow_unbounded_of_one_lt (2*M) a
  have z : 0 < t := by linarith
  have r : 0 < M := by linarith
  let U := t^level (seed s)
  have j : 0 ≤ U := (pow_pos z _).le
  let E := fun k => {w | D*k < rangeLevel s k w}
  have v₁ (k) : (weather v).real (E k) ≤ U * (1/2)^k := by
    let F := fun w => ENNReal.ofReal (t^rangeLevel s k w)
    have m : Measurable F :=
      (measurable_of_countable fun A => scaleCost t A).comp (footprintM _ _ _ _)
    have sub : E k ⊆ {w | ENNReal.ofReal ((2*M)^k) ≤ F w} := by
      intro w b
      refine ENNReal.ofReal_le_ofReal ((pow_le_pow_left₀ (by positivity) d.le k).trans ?_)
      rw [← pow_mul]
      exact pow_le_pow_right₀ a.le (le_of_lt b)
    have w := (mul_le_mul_right (measure_mono (μ:=weather v) sub) _).trans
      ((mul_meas_ge_le_lintegral m _).trans (h k))
    have o : ENNReal.ofReal ((2*M)^k * (weather v).real (E k)) ≤ ENNReal.ofReal (M^k*U) := by
      rw [ENNReal.ofReal_mul (by positivity),ofReal_measureReal];exact w
    have p := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (pow_nonneg r.le k) j)).mp o
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (2*M)^k)
    refine p.trans_eq ?_
    rw [mul_left_comm,← mul_pow];ring_nf
  refine ⟨D,?_⟩
  filter_upwards [ultimately (E:=E) (μ:=weather v) (Eventually.of_forall v₁)] with w e
  exact e.mono fun k n => le_of_not_gt n

theorem returns (V : Both v) (c : 0 ≤ C) (b : 0 ≤ q) (u : q < 1) (g : Annuli v s C q) :
    ∃ L : ℕ, 1 < L ∧ ∀ᵐ w ∂weather v, ∀ᶠ n in atTop, elapsed (Nat.log L n) ∅ w ≤ n := by
  obtain ⟨D,a⟩ := linearLevel V c b u g
  let L := 144*4^D
  have l : 1 < L := by unfold L;have := Nat.one_le_pow D 4 (by decide);omega
  refine ⟨L,l,?_⟩
  filter_upwards [a] with w m
  obtain ⟨N,h⟩ := eventually_atTop.1 m
  filter_upwards [eventually_ge_atTop (L^(N+1)),eventually_ge_atTop 1] with n e z
  let k := Nat.log L n
  have a : N+1 ≤ k := Nat.le_log_of_pow_le l e
  have f : 72*k ≤ 144^k := by
    have v : 72^1 ≤ 72^k := Nat.pow_le_pow_right (by decide) (by omega)
    rw [show 144 = 72*2 by rfl,mul_pow]
    rw [pow_one] at v
    exact Nat.mul_le_mul v (Nat.lt_two_pow_self (n:=k)).le
  refine (deterministicBound s k w).trans ((Nat.mul_le_mul f
    (Nat.pow_le_pow_right (by decide) (h k (by omega)))).trans ?_)
  rw [pow_mul,← mul_pow]
  exact Nat.pow_log_le_self L (by omega)

end
end TurmiteLean.Redraw.Probability.Phase
