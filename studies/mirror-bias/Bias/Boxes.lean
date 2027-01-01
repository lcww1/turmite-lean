import Bias.Grow
import Bias.Radius
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology BigOperators
namespace TurmiteLean.Redraw.Probability.Bias
noncomputable section
open Classical
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

def inside (r : ℕ) (x y : ℤ) := -(r:ℤ) ≤ x ∧ x ≤ (r:ℤ)+1 ∧ 0 ≤ y ∧ y ≤ (r:ℤ)

/-- Take g to be a power of two. This gives explicit constants and allows
the extra right-hand column in the definition of B. -/
theorem innerAll {b : ℕ} (hb : 0 < b) (v : Ω → ℕ → ℤ → ℤ → ℕ)
    (mono : ∀ᵐ u ∂μ, ∀ x y, Monotone (fun k => v u k x y))
    (root : ∀ᵐ u ∂μ, ∀ k, k ≤ v u k 0 0)
    (E : ℕ → Set Ω) {C : ℝ}
    (exception : ∀ᶠ n in atTop, μ.real (E n) ≤ C*(1/2:ℝ)^n)
    (feed : ∀ n, ∀ u ∉ E n, ∀ x y : ℤ, - (n:ℤ) ≤ x → x ≤ n → 0 ≤ y → y ≤ n →
      ∀ z : ℕ, n ≤ z → 2^b*z ≤ v u ((2^b)^(4*n)) x y →
      ( (x+y)%2=0 → ∀ a : ℤ, a=x+1 ∨ a=x-1 → z ≤ v u ((2^b)^(4*n)) a y ) ∧
      ( (x+y)%2=1 → ∀ a : ℤ, 0 ≤ a → a=y+1 ∨ a=y-1 → z ≤ v u ((2^b)^(4*n)) x a )) :
    ∀ᵐ u ∂μ, ∀ᶠ k : ℕ in atTop, ∀ x y, inside (k.log2/(8*b)) x y →
      k.log2/(8*b)+1 ≤ v u k x y := by
  let g := 2^b
  have hg : 2 ≤ g := by simpa [g] using Nat.pow_le_pow_right (by decide : 0 < 2) hb
  have r : ∀ᵐ u ∂μ, ∀ᶠ n : ℕ in atTop, g^(2*n+1)*n ≤ v u (g^(4*n)) 0 0 := by
    filter_upwards [root] with u a
    filter_upwards [eventually_ge_atTop 1] with n hn
    refine le_trans ?_ (a _)
    have t : n ≤ g^n := (Nat.lt_two_pow_self (n:=n)).le.trans (Nat.pow_le_pow_left hg _)
    exact (Nat.mul_le_mul_left _ t).trans (by rw [← pow_add];exact Nat.pow_le_pow_right (by omega) (by omega))
  have p := fill (by omega : 1 ≤ g) (fun n u => v u (g^(4*n))) E exception r feed
  filter_upwards [p,mono] with u t m
  obtain ⟨i,a⟩ := eventually_atTop.mp t
  filter_upwards [eventually_ge_atTop (2^(8*b*(i+1)))] with k hk
  have pos : k ≠ 0 := (lt_of_lt_of_le (by positivity) hk).ne'
  have hi := (Nat.le_log2 pos).mpr hk
  let j := k.log2/(8*b)
  have le : i+1 ≤ j := by unfold j;rw [Nat.le_div_iff_mul_le (by positivity : 0 < 8*b),mul_comm];exact hi
  have time : g^(4*(j+1)) ≤ k := by
    unfold g
    rw [← pow_mul,← Nat.le_log2 pos]
    calc
      b*(4*(j+1)) ≤ b*(4*(j+j)) := Nat.mul_le_mul_left _ (by omega)
      _ = j*(8*b) := by ring
      _ ≤ k.log2 := Nat.div_mul_le_self _ _
  intro x y h
  unfold inside at h
  exact (a (j+1) (by omega) x y (by omega) (by omega) h.2.2.1 (by omega)).trans (m x y time)

theorem boxes {a b : ℕ} {C : ℝ} (v : Ω → ℕ → ℤ → ℤ → ℕ) (R : Ω → ℕ → ℕ)
    (innerPart : ∀ᵐ u ∂μ, ∀ᶠ k : ℕ in atTop, ∀ x y, inside (k.log2/(8*b)) x y →
      k.log2/(8*b)+1 ≤ v u k x y)
    (mono : ∀ᵐ u ∂μ, Monotone (R u))
    (bound : ∀ᶠ n : ℕ in atTop, μ.real {u | a*n < R u (2^n)} ≤ C * (1/2:ℝ)^n)
    (rad : ∀ᵐ u ∂μ, ∀ k x y, 0 < v u k x y → inside (R u k) x y) :
    ∀ᵐ u ∂μ, ∀ᶠ k : ℕ in atTop, ∀ x y,
      (inside (k.log2/(8*b)) x y → 0 < v u k x y) ∧
      (0 < v u k x y → inside (a*(k.log2+1)) x y) := by
  filter_upwards [innerPart,logarithmic mono bound,rad] with u i o r
  filter_upwards [i,o] with k p q
  intro x y
  refine ⟨fun t => lt_of_lt_of_le (Nat.succ_pos _) (p x y t), fun h => ?_⟩
  have f := r k x y h
  unfold inside at *
  omega

end
end TurmiteLean.Redraw.Probability.Bias
