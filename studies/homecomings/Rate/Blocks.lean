import Rate.Fields
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped ENNReal Topology BigOperators symmDiff
namespace TurmiteLean.Redraw.Probability.Rate
noncomputable section
open Classical
open TurmiteLean.EvenDilation TurmiteLean.Highways TurmiteLean.Redraw.Percolation Ports Home Escape HalfLap Locks Paired Bias Phase
set_option maxHeartbeats 1200000
variable {v : Word} {x : Mask} {s A : ℝ} {n k : ℕ}

/-- Cap the whole duration at n squared. -/
def capped (n : ℕ) (x : Mask) (w : Weather) : ℝ := ↑(min (elapsed n x w) (n^2) : ℕ)

def block (v : Word) (A : ℝ) (n : ℕ) :=
  ∀ x, accessible v x → 4*A*n ≤ ∫ w, capped n x w ∂weather v

theorem capI (v n x) : Integrable (capped n x) (weather v) := by
  refine Integrable.of_bound ((measurable_of_countable
    (fun j : ℕ => ((min j (n^2) : ℕ) : ℝ))).comp (elapsedM n x)).aestronglyMeasurable
    ((n^2 : ℕ) : ℝ) (Eventually.of_forall fun w => ?_)
  rw [Real.norm_eq_abs,abs_of_nonneg (by unfold capped; positivity)]
  exact Nat.cast_le.mpr (min_le_right _ _)

theorem chord {a b : ℝ} (u : 0 ≤ b) (t : b ≤ 1) (h : b ≤ a) :
    exp (-a) ≤ 1 - b/2 := by
  apply (exp_le_exp.mpr (neg_le_neg h)).trans
  rw [exp_neg, inv_le_iff_one_le_mul₀ (exp_pos _)]
  nlinarith [mul_le_mul_of_nonneg_right (add_one_le_exp b) (show 0 ≤ 1-b/2 by linarith)]

theorem oneBlock (hn : 0 < n) (b : block v A n) (hx : accessible v x) :
    transform v ((n:ℝ)^2)⁻¹ n x ≤ exp (-(2*((n:ℝ)^2)⁻¹*A*n)) := by
  let s := ((n:ℝ)^2)⁻¹
  have hs : 0 < s := by unfold s; positivity
  have e : ∀ w, discount s n x w ≤ 1 - (s/2)*capped n x w := by
    intro w
    rw [div_mul_eq_mul_div]
    apply chord
    · unfold capped; positivity
    · have c : capped n x w ≤ (n:ℝ)^2 := by
        simp [capped]
      exact (mul_le_mul_of_nonneg_left c hs.le).trans (by unfold s;rw [inv_mul_cancel₀ (by positivity)])
    · exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (min_le_left _ _)) hs.le
  have q := integral_mono (discI v hs.le n x)
    ((integrable_const (1:ℝ)).sub ((capI v n x).const_mul (s/2))) e
  simp only [Pi.sub_apply,integral_sub (integrable_const _) ((capI v n x).const_mul _),
    integral_const,probReal_univ,one_smul,integral_const_mul] at q
  refine q.trans (le_trans ?_ (add_one_le_exp _))
  change 1 - s/2 * _ ≤ -(2*s*A*n)+1
  nlinarith [mul_le_mul_of_nonneg_left (b x hx) hs.le]

theorem appendBlock (V : Both v) (hs : 0 ≤ s) {c : ℝ}
    (h : ∀ y, accessible v y → transform v s n y ≤ c)
    (k : ℕ) (hx : accessible v x) :
    transform v s (n+k) x ≤ c * transform v s k x := by
  induction k generalizing x with
  | zero => simpa [transform,discount,elapsed] using h x hx
  | succ k ih =>
    obtain ⟨u,e⟩ := splitTransform v hs (n+k) x
    obtain ⟨t,f⟩ := splitTransform v hs k x
    rw [← Nat.add_assoc,e,f,← integral_const_mul]
    apply integral_mono_ae u (t.const_mul c)
    filter_upwards [move V hx] with g a
    simp only [stepPay]
    rw [mul_left_comm c]
    exact mul_le_mul_of_nonneg_left (ih a.2) (exp_pos _).le

end
end TurmiteLean.Redraw.Probability.Rate

