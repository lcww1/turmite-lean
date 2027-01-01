import Bias.Footprint
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology BigOperators symmDiff
namespace TurmiteLean.Redraw.Probability.Bias
noncomputable section
open Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096
open TurmiteLean.EvenDilation TurmiteLean.Highways TurmiteLean.Redraw.Percolation Ports Home Escape HalfLap Locks Paired
variable {v : Word} {f : Tiles}

theorem baseCard (s : Rotor) (i : ℕ) : (baseCorners s i).card ≤ 4*(i+1)^2 := by
  unfold baseCorners
  refine (Finset.card_union_le _ _).trans ((Nat.add_le_add Finset.card_image_le Finset.card_image_le).trans ?_)
  rw [rectCard]
  omega

theorem baseDist {s : Rotor} {i : ℕ} {z} (h : z ∈ baseCorners s i) :
    taxicab z ≤ 2*i+3 := by
  rcases Finset.mem_union.mp h with g|g <;> obtain ⟨c,t,rfl⟩ := Finset.mem_image.mp g <;>
    simp only [rect,Finset.mem_product,Finset.mem_Icc] at t
  · unfold taxicab lo;split <;> (try simp only) <;> omega
  · unfold taxicab hi;split <;> simp only <;> omega

theorem seedBound (s : Rotor) (q : ℕ) {L : ℝ} (l : 1 < L) :
    ∃ B : ℝ, 0 < B ∧ ∀ n : ℕ, 1 ≤ n → ∀ i ≤ 2*(q*n), worth L (baseCorners s i) ≤ B^n := by
  let C := (4:ℝ)*(2*q+1)^2
  have a : 1 ≤ C := by
    unfold C
    have j := one_le_pow₀ (by simp : (1:ℝ) ≤ 2*q+1) (n:=2)
    linarith
  have lp : 0 < L := by linarith
  have cp : 0 < C := by linarith
  refine ⟨C*4*L^(4*q+3),by positivity,?_⟩
  intro n hn i hi
  have b : i+1 ≤ (2*q+1)*2^n := by
    have k : n+1 ≤ (2:ℕ)^n := Nat.lt_two_pow_self
    refine le_trans ?_ (Nat.mul_le_mul_left (2*q+1) k)
    nlinarith
  have d : (baseCorners s i).card ≤ 4*((2*q+1)*2^n)^2 :=
    (baseCard _ _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left b _))
  have e : ((baseCorners s i).card : ℝ) ≤ C * 4^n := by
    rw [show C * 4^n = 4*((2*(q:ℝ)+1)*2^n)^2 by
      unfold C;rw [mul_pow,← pow_mul (2:ℝ) n 2,mul_comm n 2,pow_mul];norm_num;ring]
    exact_mod_cast d
  have x : C ≤ C^n := by simpa using pow_le_pow_right₀ a hn
  unfold worth
  calc
    _ ≤ ∑ _z ∈ baseCorners s i, L^((4*q+3)*n) := by
      refine Finset.sum_le_sum fun z h => pow_le_pow_right₀ l.le ((baseDist h).trans ?_)
      nlinarith
    _ = ((baseCorners s i).card : ℝ) * L^((4*q+3)*n) := by simp
    _ ≤ _ := by
      rw [mul_pow,mul_pow,pow_mul]
      exact mul_le_mul_of_nonneg_right (e.trans (mul_le_mul_of_nonneg_right x
        (by positivity))) (by positivity)

end
end TurmiteLean.Redraw.Probability.Bias
