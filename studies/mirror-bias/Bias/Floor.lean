import Bias.Clock
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology BigOperators
namespace TurmiteLean.Redraw.Probability.Bias
noncomputable section
open Classical
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

/-- Algebraic checks only for Uriel's general (unequal-bias) formula. -/
def floorRate (q : ℝ) := ((1-q)^2+q^2+q^3)/(1+q^2)

theorem numericFloor (q : ℝ) (h : 0 ≤ q) : 99/200 < floorRate q := by
  unfold floorRate
  rw [lt_div_iff₀ (by positivity)]
  linarith only [mul_nonneg h (sq_nonneg (q-9/20)),sq_nonneg (1924*q-881)]

theorem costs (q : ℝ) (h : 0 ≤ q) (k : q ≤ 1/2) :
    let p := 1-q
    let c := p*(2+q)/(1+q^2)
    let z := c*p*q
    q^2 ≤ z ∧ z ≤ p^2 ∧
      q+q^2+c*p^2 = 2*floorRate q ∧
      q+q^2+c*p^2 ≤ p+p^2+c*q^2 ∧
      2*(p^2+q^2)+p*q*(q^2-z) = 2*floorRate q := by
  dsimp only [floorRate]
  have t : 0 < 1+q^2 := by positivity
  refine ⟨?_,?_,?_,?_,?_⟩ <;> field_simp
  · linarith only [mul_nonneg h (show 0 ≤ 1-2*q by linarith)]
  · linarith only [mul_nonneg (sq_nonneg (1-q)) (show 0 ≤ 1-2*q by linarith)]
  · ring
  · linarith only [mul_nonneg (show 0 ≤ 1-2*q by linarith) (show 0 ≤ q+3*q^2 by positivity)]
  · ring

theorem floorValues : floorRate (1/2) = 1/2 ∧ floorRate (1/3) = 8/15 := by
  norm_num [floorRate]

end
end TurmiteLean.Redraw.Probability.Bias
