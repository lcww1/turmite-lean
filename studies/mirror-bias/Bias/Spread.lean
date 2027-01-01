import Bias.Account
import Bias.Boxes
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology BigOperators
namespace TurmiteLean.Redraw.Probability.Bias
noncomputable section
open Classical
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
open TurmiteLean.EvenDilation TurmiteLean.Highways TurmiteLean.Redraw.Percolation Ports Home Escape HalfLap Locks
variable {v : Word}
open Paired
open scoped symmDiff


def poor (g n K : ℕ) (p : Cell × Cell) : Set Weather :=
  {w | ∃ z : ℕ, n ≤ z ∧ g*z ≤ countLaps p.1 K ∅ w ∧ countLaps p.2 K ∅ w < z}

theorem poorBound (V : Both v) {A : ℝ} (ha : 1 ≤ A)
    (rate : ∀ z, A^2*(1-chance v z/2) ≤ 1)
    {g : ℕ} (hg : 64 ≤ A^g) (n K : ℕ) {p : Cell × Cell} (a : Adj p.1 p.2) :
    (weather v).real (poor g n K p) ≤ (1/32:ℝ)^n := by
  have k : AnyKey v ∅ := ⟨(home_good v).1,_,blank⟩
  have big : ∀ᵐ w ∂weather v, w ∈ poor g n K p → (32:ℝ)^n ≤ capital A p.1 p.2 K ∅ w := by
    filter_upwards [account V ha p.1 p.2 K ∅ k] with w h
    rintro ⟨z,m,l,r⟩
    rw [ind_false (by simp [pinned] : ¬pinned p.1 ∅),pow_zero,one_mul] at h
    apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < 2^countLaps p.2 K ∅ w)
    calc
      _ ≤ (2:ℝ)^z * 32^z := mul_le_mul (pow_le_pow_right₀ (by norm_num) r.le)
        (pow_le_pow_right₀ (by norm_num) m) (by positivity) (by positivity)
      _ = 64^z := by rw [← mul_pow];norm_num
      _ ≤ (A^g)^z := pow_le_pow_left₀ (by norm_num) hg _
      _ ≤ _ := by rw [← pow_mul]; exact (pow_le_pow_right₀ ha l).trans h
  have m := (rare (by positivity : (0:ℝ)<32^n)
    (Eventually.of_forall fun w => (capitalB ha p.1 p.2 K ∅ w).1)
    (capitalI ha p.1 p.2 K ∅) big).trans (capitalMean ha rate a K ∅)
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ)<32^n)
  rw [← mul_pow,show (32:ℝ)*(1/32) = 1 by norm_num,one_pow];exact m

def testGrid (n : ℕ) : Finset Cell :=
  Finset.Icc (-(n:ℤ)-1) ((n:ℤ)+1) ×ˢ Finset.Icc 0 ((n:ℤ)+1)

def tests (n : ℕ) := (testGrid n ×ˢ testGrid n).filter fun p => Adj p.1 p.2

theorem tested {n : ℕ} {x y : ℤ} (l : -(n:ℤ) ≤ x) (r : x ≤ n) (h : 0 ≤ y) (j : y ≤ n)
    {d} (a : Adj (x,y) d) : ((x,y),d) ∈ tests n := by
  refine Finset.mem_filter.mpr ⟨?_,a⟩
  obtain ⟨u,w⟩ := d
  simp only [testGrid,Finset.mem_product,Finset.mem_Icc]
  unfold Adj at a
  dsimp only at a
  omega

theorem gridSize (n : ℕ) : ((tests n).card : ℝ) ≤ 36 * 16^n := by
  have b : n+1 ≤ (2:ℕ)^n := Nat.lt_two_pow_self
  have p : (testGrid n).card ≤ 6*4^n := by
    rw [testGrid,Finset.card_product,Int.card_Icc,Int.card_Icc]
    calc
      _ ≤ (3*2^n) * (2*2^n) := Nat.mul_le_mul (by omega) (by omega)
      _ = _ := by rw [mul_mul_mul_comm,← mul_pow];norm_num
  have z := (Finset.card_filter_le (testGrid n ×ˢ testGrid n) (fun p => Adj p.1 p.2))
  rw [Finset.card_product] at z
  have t := z.trans (Nat.mul_le_mul p p)
  rw [mul_mul_mul_comm,← mul_pow] at t
  exact_mod_cast (show (tests n).card ≤ 36 * 16^n from t)

def exceptions (g n : ℕ) := ⋃ p ∈ tests n, poor g n (g^(4*n)) p

theorem feedTail (V : Both v) {A : ℝ} (ha : 1 ≤ A)
    (rate : ∀ z, A^2*(1-chance v z/2) ≤ 1)
    {g : ℕ} (hg : 64 ≤ A^g) (n : ℕ) :
    (weather v).real (exceptions g n) ≤ 36*(1/2:ℝ)^n := by
  refine (measureReal_biUnion_finset_le _ _).trans ?_
  have z := Finset.sum_le_sum (s:=tests n) (fun p hp =>
    poorBound V ha rate hg n (g^(4*n)) (p:=p) (Finset.mem_filter.mp hp).2)
  rw [Finset.sum_const,nsmul_eq_mul] at z
  refine (z.trans (mul_le_mul_of_nonneg_right (gridSize n) (by positivity))).trans ?_
  rw [mul_assoc,← mul_pow];norm_num

end
end TurmiteLean.Redraw.Probability.Bias
