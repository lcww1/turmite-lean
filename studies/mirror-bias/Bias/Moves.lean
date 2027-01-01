import Bias.Clock
import Mathlib.Probability.StrongLaw
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology BigOperators
namespace TurmiteLean.Redraw.Probability.Bias
noncomputable section
open Classical
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

theorem quarter :
    Tendsto (fun n : ℕ => (↑(n/4:ℕ):ℝ)/n) atTop (𝓝 (1/4)) := by
  have t := (tendsto_const_nhds (x := (1:ℝ)/4)).sub
    (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
  rw [sub_zero] at t
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' t tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have h : (0:ℝ) < n := by exact_mod_cast hn
    have k : (n:ℝ) ≤ ↑(n/4:ℕ)*4+4 := by exact_mod_cast (show n ≤ n/4*4+4 by omega)
    field_simp
    linarith
  filter_upwards [eventually_gt_atTop 0] with n hn
  have h : (0:ℝ) < n := by exact_mod_cast hn
  have k : (↑(n/4:ℕ):ℝ)*4 ≤ n := by exact_mod_cast (show n/4*4 ≤ n by omega)
  field_simp
  linarith

theorem physicalSigned {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (X : ℕ → Ω → ℝ) (hint : Integrable (X 0) μ)
    (hind : Pairwise fun i j => IndepFun (X i) (X j) μ)
    (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    {d : ℝ} (mean : (∫ u, X 0 u ∂μ) = d)
    (D : Ω → ℕ → ℝ)
    (data : ∀ᵐ u ∂μ, (∀ i, |X i u| ≤ 1) ∧
      ∃ (m : ℕ → ℕ) (U N t : ℕ → ℝ),
        Tendsto (fun n : ℕ => (N n+((n:ℝ)-t n)/4+1)/n) atTop (𝓝 0) ∧
        ∀ n, 2*D u n=2*(∑ i ∈ Finset.range (m n), X i u)-U n ∧
          (m n:ℝ)=t n/4+N n/2 ∧ |U n| ≤ N n ∧ t n ≤ n) :
    ∀ᵐ u ∂μ, Tendsto (fun n : ℕ => D u n / n) atTop (𝓝 (d/4)) := by
  have s := strong_law_ae_real X hint hind hid
  rw [mean] at s
  filter_upwards [s,data] with u p q
  obtain ⟨b,m,U,N,t,h,e⟩ := q
  let Z (n : ℕ) := ∑ i ∈ Finset.range (n/4), X i u
  have r := (p.comp (Nat.tendsto_div_const_atTop (by decide : 4 ≠ (0:ℕ)))).mul quarter
  rw [← mul_div_assoc,mul_one] at r
  have l : Tendsto (fun n : ℕ => Z n/n) atTop (𝓝 (d/4)) := by
    apply r.congr'
    filter_upwards [eventually_ge_atTop 4] with n hn
    have a : (↑(n/4:ℕ):ℝ) ≠ 0 := by exact_mod_cast (show n/4 ≠ 0 by omega)
    change Z n / (↑(n/4:ℕ):ℝ) * ((↑(n/4:ℕ):ℝ)/n) = _
    field_simp
  have j := l.sub h
  have k := l.add h
  rw [sub_zero] at j
  rw [add_zero] at k
  have err (n : ℕ) : |D u n-Z n| ≤ N n+((n:ℝ)-t n)/4+1 :=
    roundedClock (fun i => X i u) b (e n).1 (e n).2.1 (e n).2.2.1 (e n).2.2.2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le j k ?_ ?_
  · intro n
    dsimp only
    rw [← sub_div]
    exact div_le_div_of_nonneg_right (by linarith [(abs_le.mp (err n)).1]) (Nat.cast_nonneg n)
  intro n
  dsimp only
  rw [← add_div]
  exact div_le_div_of_nonneg_right (by linarith [(abs_le.mp (err n)).2]) (Nat.cast_nonneg n)

theorem physicalTotal {a b : ℝ} (gap : 0 < 1+a^2-2*b^2)
    (H L noise : ℕ → ℝ)
    (signed : Tendsto (fun n : ℕ => (H n-2*L n)/n) atTop (𝓝 ((a-b)/4)))
    (rare : ∀ᶠ n in atTop, b^2*H n ≤ (1+a^2)*L n + noise n)
    (err : Tendsto (fun n : ℕ => noise n/n) atTop (𝓝 0)) :
    ∀ c < (a-b)/(4*(1-2*b^2/(1+a^2))), ∀ᶠ n : ℕ in atTop, c < H n / n := by
  have t := ((signed.const_mul (1+a^2)).sub (err.const_mul 2)).div_const (1+a^2-2*b^2)
  have eq : ((1+a^2)*((a-b)/4)-2*0)/(1+a^2-2*b^2) = (a-b)/(4*(1-2*b^2/(1+a^2))) := by
    have u : 1-2*b^2/(1+a^2) = (1+a^2-2*b^2)/(1+a^2) := by field_simp
    rw [u];field_simp;ring
  intro c h
  rw [← eq] at h
  filter_upwards [t.eventually (lt_mem_nhds h),rare] with n p q
  refine lt_of_lt_of_le p ((div_le_iff₀ gap).mpr ?_)
  rw [← mul_div_assoc,← mul_div_assoc,← sub_div,div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (by linarith [q]) (Nat.cast_nonneg n)

end
end TurmiteLean.Redraw.Probability.Bias
