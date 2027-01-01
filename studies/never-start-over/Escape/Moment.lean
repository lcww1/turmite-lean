import Escape.Duration
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal symmDiff
namespace TurmiteLean.Redraw.Probability.Escape
open TurmiteLean.EvenDilation TurmiteLean.Highways TurmiteLean.Redraw.Percolation Ports Home
noncomputable section
open Classical
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

variable {v : Word}

theorem cut (v : Word) (i j : ℕ) :
    ∑' x, weight v x * hit v (i+1) x * hit v (j+1) x = after v (i+j+1) ∅ := by
  have a (k : ℕ) : advance v (hit v (k+1)) = after v (k+1) := by
    funext x
    unfold advance after avg
    apply tsum_congr
    intro y
    by_cases e : y=∅ <;> simp [hit,kill,e]
  induction i generalizing j with
  | zero =>
    rw [dual,a,tsum_eq_single ∅]
    · simp [hit,weight_free]
    · intro x hx
      simp [hit,hx]
  | succ i ih =>
    rw [dual,a,show i+1+j+1=i+(j+1)+1 by omega,← ih (j+1)]
    apply tsum_congr
    intro x
    by_cases e : x=∅
    · simp [hit,kill,e]
    · rw [step_hit v (j+1)]
      simp [kill,e]

theorem diagonal (f : ℕ → ℝ≥0∞) :
    ∑' n : ℕ, (n:ℝ≥0∞) * f n = ∑' i : ℕ, ∑' j : ℕ, f (i+j+1) := by
  let g := fun n i : ℕ => if i<n then f n else 0
  have a (n : ℕ) : (n:ℝ≥0∞)*f n = ∑' i, g n i := by
    rw [tsum_eq_sum (s := Finset.range n) (fun i h => by simp [g,show ¬i<n by simpa using h])]
    rw [Finset.sum_congr rfl (g := fun _ => f n)
      (fun i h => ite_eq_left (Finset.mem_range.mp h))]
    simp
  rw [tsum_congr a, ENNReal.tsum_comm]
  apply tsum_congr
  intro i
  have inj : Function.Injective (fun j : ℕ => i+j+1) := by intro x y e;dsimp at e;omega
  have s : Function.support (fun n => g n i) ⊆ Set.range (fun j => i+j+1) := by
    intro n h
    have l : i<n := by by_contra e; exact h (by simp [g,e])
    exact ⟨n-i-1,by dsimp;omega⟩
  rw [← inj.tsum_eq s]
  exact tsum_congr fun j => ite_eq_left (by omega : i < i+j+1)

theorem square_sum (v : Word) :
    (∑' n : ℕ, (n:ℝ≥0∞) * after v n ∅) = ∑' x, weight v x * (ever v x)^2 := by
  rw [diagonal]
  simp_rw [← cut v]
  conv_lhs => arg 1;ext i;rw [ENNReal.tsum_comm]
  rw [ENNReal.tsum_comm (f := fun i x => ∑' j, weight v x * hit v (i+1) x * hit v (j+1) x)]
  apply tsum_congr
  intro x
  simp_rw [ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_mul_right,ENNReal.tsum_mul_left]
  simp only [ever,pow_two,mul_assoc]

/-- Unnormalised first moment on the event of a finite return. -/
theorem finite_part (V : Both v) :
    ∑' n : ℕ, ((n:ℝ≥0∞)+1)*Home.law V (firstAt ∅ n) =
      Home.law V (reaches ∅ 1) + ∑' x, weight v x * (ever v x)^2 := by
  simp_rw [first_mass V,add_mul,one_mul]
  rw [ENNReal.tsum_add,square_sum,reach_prob V,add_comm]

theorem moment_criterion (V : Both v) :
    (∑' n : ℕ, ((n:ℝ≥0∞)+1)*Home.law V (firstAt ∅ n)) ≠ ∞ ↔
      (∑' x, weight v x * (ever v x)^2) ≠ ∞ := by
  rw [finite_part V,ENNReal.add_ne_top,and_iff_right (measure_ne_top _ _)]

end
end TurmiteLean.Redraw.Probability.Escape
