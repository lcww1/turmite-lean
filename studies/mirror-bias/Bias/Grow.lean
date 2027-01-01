import Bias.Cover
import Bias.Tail
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology BigOperators
namespace TurmiteLean.Redraw.Probability.Bias
noncomputable section
open Classical
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

open TurmiteLean.EvenDilation TurmiteLean.Redraw.Percolation
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- The finite weighted covering inequality pays once for each seed, even
when their fresh clusters overlap. -/
theorem coverCost {S A : Finset Cell} (w : Cell → ℝ) (hw : ∀ y, 0 ≤ w y)
    (C : Cell → Finset Cell) (h : ∀ y ∈ A, ∃ x ∈ S, y ∈ C x) :
    ∑ y ∈ A, w y ≤ ∑ x ∈ S, ∑ y ∈ C x, w y := by
  calc
    _ ≤ ∑ y ∈ A, ∑ x ∈ S, if y ∈ C x then w y else 0 := by
      refine Finset.sum_le_sum ?_
      intro y hy
      obtain ⟨x,hx,cy⟩ := h y hy
      have g : ∀ i ∈ S, 0 ≤ if y ∈ C i then w y else 0 :=
        fun i _ => by split <;>simp [hw]
      simpa only [ite_eq_left cy] using Finset.single_le_sum g hx
    _ ≤ _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_le_sum
      intro x _
      rw [← Finset.sum_filter]
      exact Finset.sum_le_sum_of_subset_of_nonneg (fun _ i => (Finset.mem_filter.mp i).2)
        (fun i _ _ => hw i)

/-- Apply this on a departure, after fixing past and interior draws.
C is the family of fresh clusters, w the exponential weight. -/
theorem clusterStep {S : Finset Cell} {A : Ω → Finset Cell}
    (w : Cell → ℝ) (hw : ∀ y, 0 ≤ w y)
    (C : Cell → Ω → Finset Cell)
    (cover : ∀ᵐ u ∂μ, ∀ y ∈ A u, ∃ x ∈ S, y ∈ C x u)
    {M : ℝ} (hm : 0 < M) (j : ℕ)
    (int : Integrable (fun u => ∑ y ∈ A u, w y) μ)
    (finite : ∀ x ∈ S, Integrable (fun u => ∑ y ∈ C x u, w y) μ)
    (bound : ∀ x ∈ S, (∫ u, ∑ y ∈ C x u, w y ∂μ) ≤ M*w x) :
    (∫ u, (∑ y ∈ A u, w y) / M^(j+1) ∂μ) ≤ (∑ y ∈ S, w y) / M^j := by
  have a := integral_mono_ae int (integrable_finsetSum S finite)
    (cover.mono fun u h => coverCost w hw (fun x => C x u) h)
  rw [integral_finsetSum S finite] at a
  have b := a.trans (Finset.sum_le_sum bound)
  rw [← Finset.mul_sum] at b
  rw [integral_div, pow_succ', ← div_div]
  exact div_le_div_of_nonneg_right ((div_le_iff₀ hm).mpr (by rwa [mul_comm])) (by positivity)

/-- A summable exceptional bound for a *single* pair of local feed tests
over the whole square suffices. The horizon function can be any sequence. -/
theorem fill [IsProbabilityMeasure μ] {g : ℕ} (hg : 1 ≤ g)
    (v : ℕ → Ω → ℤ → ℤ → ℕ) (E : ℕ → Set Ω) {C : ℝ}
    (exception : ∀ᶠ n in atTop, μ.real (E n) ≤ C*(1/2:ℝ)^n)
    (root : ∀ᵐ x ∂μ, ∀ᶠ n : ℕ in atTop, g^(2*n+1)*n ≤ v n x 0 0)
    (feed : ∀ n, ∀ u ∉ E n, ∀ x y : ℤ, - (n:ℤ) ≤ x → x ≤ n → 0 ≤ y → y ≤ n →
      ∀ z : ℕ, n ≤ z → g*z ≤ v n u x y →
      ( (x+y)%2=0 → ∀ a : ℤ, a=x+1 ∨ a=x-1 → z ≤ v n u a y ) ∧
      ( (x+y)%2=1 → ∀ a : ℤ, 0 ≤ a → a=y+1 ∨ a=y-1 → z ≤ v n u x a )) :
    ∀ᵐ u ∂μ, ∀ᶠ n : ℕ in atTop, ∀ x y : ℤ,
      -(n:ℤ) ≤ x → x ≤ n → 0 ≤ y → y ≤ n → n ≤ v n u x y := by
  filter_upwards [ultimately exception,root] with u b h
  filter_upwards [b,h] with n c e
  exact inner hg e (feed n u c)

end
end TurmiteLean.Redraw.Probability.Bias
