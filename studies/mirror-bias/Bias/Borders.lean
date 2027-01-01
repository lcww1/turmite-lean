import Bias.Secants
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology BigOperators symmDiff
namespace TurmiteLean.Redraw.Probability.Bias
noncomputable section
open Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096
open TurmiteLean.EvenDilation TurmiteLean.Highways TurmiteLean.Redraw.Percolation Ports Home Escape HalfLap Locks Paired
variable {v : Word} {f : Tiles}


variable {P : ℕ → Cell} {a b : ℕ}

/-- Away from the cut the small changes telescope without wrapping. -/
theorem offTrace (A D : ℕ → ℤ) (u : a ≤ b)
    (c : ∀ j, a ≤ j → j ≤ b → 1 ≤ A j ∧ A j ≤ 7)
    (d : ∀ j, a ≤ j → j < b → -1 ≤ D j ∧ D j ≤ 1 ∧
      (A (j+1)-A j-D j)%8 = 0) :
    (∑ i ∈ Finset.Ico a b, D i) = A b - A a := by
  have t : ∀ k, a ≤ k → k ≤ b → (∑ i ∈ Finset.Ico a k, D i) = A k - A a := by
    intro k p q
    induction k, p using Nat.le_induction with
    | base => simp
    | succ i l ih =>
      rw [Finset.sum_Ico_succ_top l,ih (by omega)]
      have x := c i l (by omega)
      have y := c (i+1) (by omega) q
      have z := d i l q
      omega
  exact t b u le_rfl

theorem endCorrection (s : Simple P a b) (u : a ≤ b)
    (start : ∀ j, a < j → j ≤ b → aboveCut (P a) (P j))
    (finishCut : ∀ j, a < j → j ≤ b → aboveCut (P (b+1)) (P j)) :
    |(∑ i ∈ Finset.Ico a b, (row P i i + col P i (i+1))) +
      bearing (P a) (P (a+1)) - (bearing (P b) (P (b+1))+4)%8| ≤ 4 := by
  rw [secantSum s u]
  rcases eq_or_lt_of_le u with rfl|l
  · simp only [Finset.Ico_self,Finset.sum_empty,zero_add,abs_le]
    unfold bearing
    have := sectorBounds ((P (a+1)).1-(P a).1) ((P (a+1)).2-(P a).2)
    omega
  have y := offTrace (fun i => (bearing (P i) (P (b+1))+4)%8)
    (fun i => col P i b) (show a+1 ≤ b from l)
    (fun i h k => (clearCut (finishCut i h k)).2.2) (by
      intro i h k
      have t := colSmall s (show a ≤ i by omega) k le_rfl
      refine ⟨t.1,t.2,?_⟩
      unfold col bend;omega)
  rw [Finset.sum_eq_sum_Ico_succ_bot l (fun i => col P i b)]
  have n := colSmall s le_rfl l le_rfl
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show b ≠ 0 by omega)
  have x := offTrace (fun i => bearing (P a) (P (i+1))) (row P a)
    (show a ≤ j by omega) (fun i h k => And.intro (clearCut (start (i+1) (by omega) (by omega))).1
      (clearCut (start (i+1) (by omega) (by omega))).2.1) (by
      intro i h k
      have t := rowSmall s le_rfl h (by omega)
      refine ⟨t.1,t.2,?_⟩
      unfold row bend;omega)
  have z := rowSmall s le_rfl (show a ≤ j by omega) (by omega)
  rw [Finset.sum_Ico_succ_top (show a ≤ j by omega)]
  rw [x,y,abs_le]
  have e := clearCut (start (j+1) l le_rfl)
  have d := clearCut (finishCut (a+1) (by omega) l)
  simp only [row,col,bend,Nat.succ_eq_add_one] at z n e d ⊢
  omega

end
end TurmiteLean.Redraw.Probability.Bias
