import Phase.Disjoint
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


theorem atomNonnegative (hp : p ∈ Icc (0:ℝ) 1) (E A : Patch) : 0 ≤ atomWt p E A :=
  Finset.prod_nonneg fun _ _ => by split;exact hp.1;exact sub_nonneg.mpr hp.2

theorem reflectedWeights (p : ℝ) (E A : Patch) :
    (4*p*(1-p))^E.card * (atomWt (1/2) E A)^2 =
      atomWt p E A * atomWt (1-p) E A := by
  unfold atomWt
  rw [← Finset.prod_const,← Finset.prod_pow,← Finset.prod_mul_distrib,← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro c _
  split <;> ring

/-- The event may use both colours and need not be increasing. -/
theorem twins (hp : p ∈ Icc (0:ℝ) 1) (P : EventP) (E : Patch) :
    (4*p*(1-p))^E.card * prob (1/2) E P ^ 2 ≤ prob p E P * prob (1-p) E P := by
  let K := (4*p*(1-p))^E.card
  have z : 0 ≤ K := pow_nonneg (mul_nonneg (mul_nonneg (by norm_num) hp.1)
    (sub_nonneg.mpr hp.2)) _
  let F := fun q A => atomWt q E A * Bias.bit (P A)
  have hq : 1-p ∈ Icc (0:ℝ) 1 := ⟨sub_nonneg.mpr hp.2,sub_le_self _ hp.1⟩
  have w (q) (a : q ∈ Icc (0:ℝ) 1) (A) (_ : A ∈ E.powerset) : 0 ≤ F q A :=
    mul_nonneg (atomNonnegative a E A) (bitRange _).1
  calc
    _ = (∑ A ∈ E.powerset, Real.sqrt K * F (1/2) A)^2 := by
      rw [← Finset.mul_sum,mul_pow (Real.sqrt K),Real.sq_sqrt z];rfl
    _ ≤ prob p E P * prob (1-p) E P := by
      refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (w p hp) (w _ hq) ?_
      intro A _
      rw [mul_pow,Real.sq_sqrt z]
      unfold F K
      rw [mul_pow (atomWt (1/2) E A),← mul_assoc _ ((atomWt (1/2) E A)^2),reflectedWeights]
      exact le_of_eq (by ring)

theorem transfer (hp : p ∈ Icc (0:ℝ) 1) (P : EventP) (E : Patch) :
    (4*p*(1-p))^E.card * prob (1/2) E P ^ 2 ≤ prob p E P := by
  have hq : 1-p ∈ Icc (0:ℝ) 1 := ⟨sub_nonneg.mpr hp.2,sub_le_self _ hp.1⟩
  have b : prob (1-p) E P ≤ 1 := avUnit hq fun _ => (bitRange _).2
  exact (twins hp P E).trans (mul_le_of_le_one_right (avPos hp fun _ => (bitRange _).1) b)

theorem stableTransfer (hp : p ∈ Icc (0:ℝ) 1) (P : EventP) (E : Patch)
    (d : (E.card:ℝ)*(2*p-1)^2 ≤ 1/2) :
    prob (1/2) E P ^ 2 / 2 ≤ prob p E P := by
  have a : -2 ≤ -((2*p-1)^2) := by nlinarith [mul_nonneg hp.1 (sub_nonneg.mpr hp.2)]
  have m := one_add_mul_le_pow a E.card
  rw [show 1 + -((2*p-1)^2) = 4*p*(1-p) by ring] at m
  have k : 1/2 ≤ (4*p*(1-p))^E.card := by linarith
  exact le_trans (by nlinarith [mul_le_mul_of_nonneg_right k (sq_nonneg (prob (1/2) E P))])
    (transfer hp P E)

/-- Finite events invariant in law under interchanging the two biases.
    No monotonicity or rarity restriction. -/
theorem tapeBound (hp : p ∈ Icc (0:ℝ) 1) (P : EventP) (E : Patch)
    (mirror : prob (1-p) E P = prob p E P) (d : (E.card:ℝ)*(2*p-1)^2 ≤ 1/2) :
    prob (1/2) E P / 2 ≤ prob p E P := by
  have a : -2 ≤ -((2*p-1)^2) := by nlinarith [mul_nonneg hp.1 (sub_nonneg.mpr hp.2)]
  have m := one_add_mul_le_pow a E.card
  rw [show 1 + -((2*p-1)^2) = 4*p*(1-p) by ring] at m
  have k : 1/2 ≤ (4*p*(1-p))^E.card := by linarith
  have v := twins hp P E
  rw [mirror] at v
  have h : 0 ≤ prob p E P := avPos hp fun _ => (bitRange _).1
  nlinarith [mul_le_mul_of_nonneg_right k (sq_nonneg (prob (1/2) E P)),sq_nonneg (prob (1/2) E P)]

end
end TurmiteLean.Redraw.Probability.Phase
