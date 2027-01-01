import Bias.Compass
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

structure Simple (P : ℕ → Cell) (a b : ℕ) : Prop where
  diff : ∀ i j, a ≤ i → i < j → j ≤ b+1 → P i ≠ P j
  step : ∀ i, a ≤ i → i ≤ b → diagonal (P i) (P (i+1))
  odd : ∀ i, a ≤ i → i ≤ b+1 → ((P i).1+(P i).2)%2 = 1

def row (P : ℕ → Cell) (i j : ℕ) :=
  bend (bearing (P i) (P (j+1))) (bearing (P i) (P (j+1+1)))
def col (P : ℕ → Cell) (i j : ℕ) :=
  bend (bearing (P i) (P (j+1))) (bearing (P (i+1)) (P (j+1)))

theorem rowSmall (s : Simple P a b) {i j : ℕ} (u : a ≤ i) (v : i ≤ j) (w : j < b) :
    -1 ≤ row P i j ∧ row P i j ≤ 1 := by
  have h := s.diff i (j+1) u (by omega) (by omega)
  have k := s.diff i (j+1+1) u (by omega) (by omega)
  simp only [Ne,Prod.ext_iff] at h k
  have m := s.odd i u (by omega)
  have n := s.odd (j+1) (by omega) (by omega)
  obtain ⟨d,e⟩ := s.step (j+1) (by omega) (by omega)
  apply closeSector <;> omega

theorem colSmall (s : Simple P a b) {i j : ℕ} (u : a ≤ i) (v : i < j) (w : j ≤ b) :
    -1 ≤ col P i j ∧ col P i j ≤ 1 := by
  have h := s.diff i (j+1) u (by omega) (by omega)
  have k := s.diff (i+1) (j+1) (by omega) (by omega) (by omega)
  simp only [Ne,Prod.ext_iff] at h k
  have m := s.odd i u (by omega)
  have n := s.odd (j+1) (by omega) (by omega)
  obtain ⟨d,e⟩ := s.step i u (by omega)
  apply closeSector <;> omega

theorem stripSum (s : Simple P a b) (j : ℕ) (u : a ≤ j) (w : j < b) :
    (∑ i ∈ Finset.Ico a j, col P i j) + row P j j =
      row P a j + ∑ i ∈ Finset.Ico a j, col P i (j+1) := by
  have l (k : ℕ) (p : a ≤ k) (q : k ≤ j) :
      (∑ i ∈ Finset.Ico a k, col P i j) + row P k j =
        row P a j + ∑ i ∈ Finset.Ico a k, col P i (j+1) := by
    induction k, p using Nat.le_induction with
    | base => simp
    | succ i hi ih =>
      have e : col P i j + row P (i+1) j = row P i j + col P i (j+1) :=
        flatSquare (colSmall s hi q w.le) (rowSmall s (by omega) q w)
          (rowSmall s hi (by omega) w) (colSmall s hi (by omega) w)
      rw [Finset.sum_Ico_succ_top hi,Finset.sum_Ico_succ_top hi]
      specialize ih (by omega)
      omega
  exact l j u le_rfl

/-- Two ways round the triangle of nonzero secants. -/
theorem secantSum (s : Simple P a b) (u : a ≤ b) :
    (∑ i ∈ Finset.Ico a b, (row P i i + col P i (i+1))) =
    (∑ j ∈ Finset.Ico a b, row P a j) + ∑ i ∈ Finset.Ico a b, col P i b := by
  suffices ∀ k, a ≤ k → k ≤ b →
      (∑ i ∈ Finset.Ico a k, (row P i i + col P i (i+1))) =
      (∑ j ∈ Finset.Ico a k, row P a j) + ∑ i ∈ Finset.Ico a k, col P i k from
    this b u le_rfl
  intro k p q
  induction k, p using Nat.le_induction with
  | base => simp
  | succ j u ih =>
    simp only [Finset.sum_Ico_succ_top u]
    specialize ih (by omega)
    have h := stripSum s j u q
    omega

end
end TurmiteLean.Redraw.Probability.Bias
