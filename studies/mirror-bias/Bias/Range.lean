import Bias.Boxes
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology BigOperators
namespace TurmiteLean.Redraw.Probability.Bias
noncomputable section
open Classical
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Conditional form of both inclusions, in integer base-two logarithms.
The quiet-ring threshold at scale n is h*n. -/
theorem rangeFromEstimates {b : ℕ} (hb : 0 < b) (v : Ω → ℕ → ℤ → ℤ → ℕ)
    (mono : ∀ᵐ u ∂μ, ∀ x y, Monotone (fun k => v u k x y))
    (root : ∀ᵐ u ∂μ, ∀ k, k ≤ v u k 0 0)
    (E : ℕ → Set Ω) {C : ℝ}
    (exception : ∀ᶠ n in atTop, μ.real (E n) ≤ C*(1/2:ℝ)^n)
    (feed : ∀ n, ∀ u ∉ E n, ∀ x y : ℤ, - (n:ℤ) ≤ x → x ≤ n → 0 ≤ y → y ≤ n →
      ∀ z : ℕ, n ≤ z → 2^b*z ≤ v u ((2^b)^(4*n)) x y →
      ( (x+y)%2=0 → ∀ a : ℤ, a=x+1 ∨ a=x-1 → z ≤ v u ((2^b)^(4*n)) a y ) ∧
      ( (x+y)%2=1 → ∀ a : ℤ, 0 ≤ a → a=y+1 ∨ a=y-1 → z ≤ v u ((2^b)^(4*n)) x a ))
    {a q : ℕ} (R : Ω → ℕ → ℕ)
    (mr : ∀ᵐ u ∂μ, Monotone (R u))
    (rad : ∀ᵐ u ∂μ, ∀ k x y, 0 < v u k x y → inside (R u k) x y)
    {d A B lam M : ℝ} {h : ℕ} (hd : 0 < d) (ha : 0 ≤ A)
    (hb' : 0 < B) (hm : 1 ≤ M) (he : 0 < lam)
    (dep : (32/(32+d))^q * 8 ≤ 1) (cap : A ≤ h)
    (outer : ∀ᶠ n : ℕ in atTop, ∃ (F S D : Ω → ℕ → ℝ) (W : ℕ → ℕ → Ω → ℝ)
      (J : ℕ → ℕ → Ω → ℕ), (∀ᵐ x ∂μ, F x (2*(q*n)+1) - F x 0 ≤ A * 8^n) ∧
      (∀ᵐ x ∂μ, ∀ i ≤ 2*(q*n), |S x i| ≤ 8 * visits (F x) i) ∧
      (∀ᵐ x ∂μ, ∀ i < 2*(q*n), d/2 * visits (F x) (i+1) ≤
      S x i - S x (i+1) + D x (i+1)) ∧
      (∀ i ≤ 2*(q*n), Integrable (fun x => Real.exp (lam * D x i)) μ ∧
      (∫ x, Real.exp (lam * D x i) ∂μ) ≤ Real.exp (lam * (d/4 * (↑(h*n) : ℝ))) * (1/4:ℝ)^n) ∧
      (∀ i ≤ 2*(q*n), (∫ x, W i 0 x / M ^ J i 0 x ∂μ) ≤ B^n) ∧
      (∀ i ≤ 2*(q*n), ∀ t < (2^n), (∫ x, W i (t+1) x / M ^ J i (t+1) x ∂μ) ≤
      ∫ x, W i t x / M ^ J i t x ∂μ) ∧
      (∀ i ≤ 2*(q*n), ∀ᵐ x ∂μ, 0 ≤ W i (2^n) x) ∧
      (∀ i ≤ 2*(q*n), Integrable (fun x => W i (2^n) x / M ^ J i (2^n) x) μ) ∧
      (∀ᵐ x ∂μ, ∀ i ≤ 2*(q*n), (J i (2^n) x : ℝ) ≤ visits (F x) i) ∧
      (∀ᵐ x ∂μ, a*n < R x (2^n) → ∀ i ≤ 2*(q*n), (4*B)^n * M^(h*n) ≤ W i (2^n) x)) :
    ∀ᵐ u ∂μ, ∀ᶠ k : ℕ in atTop, ∀ x y,
      (inside (k.log2/(8*b)) x y → 0 < v u k x y) ∧
      (0 < v u k x y → inside (a*(k.log2+1)) x y) := by
  apply boxes (C:=2*(2*(q:ℝ)+1)) v R (innerAll hb v mono root E exception feed) mr _ rad
  filter_upwards [outer,eventually_ge_atTop 1] with n p hn
  obtain ⟨F,S,D,W,J,box,turn,bias,mgf,init,step,pos,int,depart,cover⟩ := p
  have scaled : A ≤ (↑(h*n) : ℝ) :=
    cap.trans (by exact_mod_cast (Nat.le_mul_of_pos_right h hn))
  exact radiusTail hd ha hb' hm he dep scaled F S D W J _ box turn bias mgf init step pos int depart cover

end
end TurmiteLean.Redraw.Probability.Bias
