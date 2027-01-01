import Bias.Ring
import Bias.Tail
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology BigOperators
namespace TurmiteLean.Redraw.Probability.Bias
noncomputable section
open Classical
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Fixed horizon, common probability space. The deterministic ring is
chosen only *after* bounding every fixed-ring bad event. -/
theorem radiusTail {d A B H₀ M : ℝ} {q n K h : ℕ} (hd : 0 < d) (ha : 0 ≤ A)
    (hb : 0 < B) (hm : 1 ≤ M) (he : 0 < H₀)
    (dep : (32/(32+d))^q * 8 ≤ 1) (cap : A ≤ h)
    (F S D : Ω → ℕ → ℝ) (W : ℕ → ℕ → Ω → ℝ) (J : ℕ → ℕ → Ω → ℕ)
    (E : Set Ω)
    (box : ∀ᵐ x ∂μ, F x (2*(q*n)+1) - F x 0 ≤ A * 8^n)
    (turn : ∀ᵐ x ∂μ, ∀ i ≤ 2*(q*n), |S x i| ≤ 8 * visits (F x) i)
    (bias : ∀ᵐ x ∂μ, ∀ i < 2*(q*n), d/2 * visits (F x) (i+1) ≤
      S x i - S x (i+1) + D x (i+1))
    (mgf : ∀ i ≤ 2*(q*n), Integrable (fun x => Real.exp (H₀ * D x i)) μ ∧
      (∫ x, Real.exp (H₀ * D x i) ∂μ) ≤ Real.exp (H₀ * (d/4 * h)) * (1/4:ℝ)^n)
    (init : ∀ i ≤ 2*(q*n), (∫ x, W i 0 x / M ^ J i 0 x ∂μ) ≤ B^n)
    (step : ∀ i ≤ 2*(q*n), ∀ t < K, (∫ x, W i (t+1) x / M ^ J i (t+1) x ∂μ) ≤
      ∫ x, W i t x / M ^ J i t x ∂μ)
    (pos : ∀ i ≤ 2*(q*n), ∀ᵐ x ∂μ, 0 ≤ W i K x)
    (int : ∀ i ≤ 2*(q*n), Integrable (fun x => W i K x / M ^ J i K x) μ)
    (depart : ∀ᵐ x ∂μ, ∀ i ≤ 2*(q*n), (J i K x : ℝ) ≤ visits (F x) i)
    (cover : ∀ᵐ x ∂μ, x ∈ E → ∀ i ≤ 2*(q*n), (4*B)^n * M^h ≤ W i K x) :
    μ.real E ≤ (2*(2*q+1):ℝ) * (1/2:ℝ)^n := by
  let U (i : ℕ) := {x | d/4 * h < D x i}
  let V (i : ℕ) := {x | x ∈ E ∧ visits (F x) i ≤ h}
  let I := Finset.range (2*(q*n)+1)
  have lo : μ.real (⋃ i ∈ I, U i) ≤ (2*q+1:ℝ) * (1/2:ℝ)^n := by
    apply unionRate U
    intro i hi
    apply le_of_mul_le_mul_left _ (Real.exp_pos (H₀ * (d/4 * h)))
    refine (rare (Real.exp_pos _) (Eventually.of_forall (fun x => (Real.exp_pos _).le))
      (mgf i hi).1 ?_).trans (mgf i hi).2
    exact Eventually.of_forall fun x e => Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (le_of_lt e) he.le)
  have hi : μ.real (⋃ i ∈ I, V i) ≤ (2*q+1:ℝ) * (1/2:ℝ)^n := by
    apply unionRate V
    intro i hi
    apply exterior hm hb (H:=h) (init i hi) (step i hi) (pos i hi) (int i hi)
    filter_upwards [depart,cover] with x a b e
    exact ⟨by exact_mod_cast (a i hi).trans e.2,b e.1 i hi⟩
  have sub : E ≤ᵐ[μ] (⋃ i ∈ I, U i) ∪ (⋃ i ∈ I, V i) := by
    filter_upwards [box,turn,bias] with x a b c e
    by_cases g : ∀ i ≤ 2*(q*n), D x i ≤ d/4 * h
    · obtain ⟨i,u,w⟩ := quiet hd b c g (startCost hd ha dep a cap)
      exact .inr (mem_iUnion₂.mpr ⟨i,Finset.mem_range.mpr (by omega),e,w⟩)
    · push Not at g
      obtain ⟨i,u,w⟩ := g
      exact .inl (mem_iUnion₂.mpr ⟨i,Finset.mem_range.mpr (by omega),w⟩)
  have r := (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae sub))
  change μ.real E ≤ μ.real _ at r
  exact (r.trans (measureReal_union_le _ _)).trans ((add_le_add lo hi).trans (by linarith))

/-- Pass from dyadic horizons to all lap indices, without independence. -/
theorem logarithmic {C : ℝ} {R : Ω → ℕ → ℕ} {a : ℕ}
    (mono : ∀ᵐ x ∂μ, Monotone (R x))
    (bound : ∀ᶠ n : ℕ in atTop, μ.real {x | a*n < R x (2^n)} ≤ C * (1/2:ℝ)^n) :
    ∀ᵐ x ∂μ, ∀ᶠ k : ℕ in atTop, R x k ≤ a*(k.log2+1) := by
  filter_upwards [mono, ultimately (E:=fun n => {x | a*n < R x (2^n)}) bound] with x m t
  obtain ⟨i,h⟩ := eventually_atTop.mp t
  filter_upwards [eventually_ge_atTop (2^i)] with k hk
  have l : i ≤ k.log2+1 := by
    by_contra! e
    exact (Nat.lt_log2_self (n:=k)).not_ge ((Nat.pow_le_pow_right (by decide : 0 < 2) e.le).trans hk)
  exact (m Nat.lt_log2_self.le).trans (le_of_not_gt (h _ l))

end
end TurmiteLean.Redraw.Probability.Bias
