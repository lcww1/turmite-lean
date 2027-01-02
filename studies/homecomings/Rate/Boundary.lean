import Rate.Perimeter
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
open Filter Finset
open scoped Topology
namespace TurmiteLean.Redraw.Probability.Rate
noncomputable section

/-- Finite ordered coupling at one translated port. Fields use coordinates
relative to that port. n bounds the number of forced common updates. -/
def pairedData (δ : ℝ) (h : ℕ) (odd : Bool) (l r : ℝ) : Prop :=
  ∃ (N : ℕ) (m a b : Fin N → ℝ) (hit : Fin N → Bool) (loss : ℕ → ℝ),
    l = ∑ i, m i * a i ∧ r = ∑ i, m i * b i ∧
    (∀ i, 0 ≤ m i) ∧ (∀ i, a i ≤ b i) ∧
    (∀ i, hit i = true → ∃ lo hi : Field,
      strip lo h ∧ strip hi h ∧ cap lo h odd ∧ cap hi h odd ∧
      markedTurn lo h odd = false ∧ markedTurn hi h odd = true ∧
      readsExit lo (a i) ∧ readsExit hi (b i)) ∧
    δ ≤ loss 0 ∧ (∀ i, loss i / 3 ≤ loss (i+1)) ∧
    loss (4*h+4) ≤ ∑ i, if hit i then m i else 0

theorem detect {δ l r : ℝ} {h : ℕ} {odd : Bool} (data : pairedData δ h odd l r) :
    2 * (δ * (1/3 : ℝ)^(4*h+4)) ≤ r-l := by
  obtain ⟨N,m,a,b,hit,loss,rfl,rfl,hm,le,good,s,t,u⟩ := data
  refine coupling m a b hit hm le ?_ loss s t _ u
  intro i hi
  obtain ⟨lo,up,p,q,c,d,e,f,g,k⟩ := good i hi
  exact forceGap h odd lo up _ _ p q c d e f g k

/-- The outer comparison uses n translates in a box of radius n+O(1).
The cost of the perimeter is a constant times the two vertical sums and
the horizontal sum. The finite-volume and connection bounds are inputs. -/
def boundaryData (δ : ℝ) : Prop :=
  ∃ (h : ℕ) (odd : Bool) (C : ℝ) (arm : ℕ → ℝ),
  Tendsto arm atTop (𝓝 0) ∧
  ∀ᶠ n : ℕ in atTop, ∃ l r : ℕ → ℝ,
    (∀ i < n, pairedData δ h odd (l i) (r i)) ∧
    tally n l arm C ∧ tally n r arm C

theorem uniqueness {δ : ℝ} (nonneg : 0 ≤ δ) (input : boundaryData δ) : δ = 0 := by
  obtain ⟨h,odd,C,u,decay,bound⟩ := input
  let d := 2 * (δ * (1/3 : ℝ)^(4*h+4))
  have van : Tendsto (fun n : ℕ => 8*C * ((n:ℝ)⁻¹ * (∑ j ∈ range n, u j) + u n))
      atTop (𝓝 0) := by simpa using (decay.cesaro.add decay).const_mul (8*C)
  have dl : d ≤ 0 := by
    apply ge_of_tendsto van
    filter_upwards [bound,eventually_gt_atTop 0] with n hs hn
    obtain ⟨l,r,data,b₁,b₂⟩ := hs
    have b := bothSides b₁ b₂
    have k : (n:ℝ)*d ≤ 8*C * ((∑ j ∈ range n, u j) + n * u n) := by
      rw [← sum_sub_distrib] at b
      apply le_trans _ b
      simpa [d] using sum_le_sum (s := range n)
        (fun i hi => detect (data i (mem_range.mp hi)))
    have pos : 0 < (n:ℝ) := by exact_mod_cast hn
    apply (mul_le_mul_iff_right₀ pos).mp
    convert k using 1
    field_simp
  by_contra ne
  have a := lt_of_le_of_ne nonneg (Ne.symm ne)
  exact (not_lt.mpr dl) (by unfold d; positivity)

end
end TurmiteLean.Redraw.Probability.Rate

