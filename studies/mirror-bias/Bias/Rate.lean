import Bias.Drift
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology BigOperators
namespace TurmiteLean.Redraw.Probability.Bias
noncomputable section
open Classical
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
open TurmiteLean.EvenDilation TurmiteLean.Highways TurmiteLean.Redraw.Percolation Ports Home Escape HalfLap Locks
variable {v : Word}

theorem ledger (V : Both v) {r l : Rotor} (ne : r ≠ l) (le : chance v l ≤ chance v r)
    {w} (hw : Legal v w) (m : ℕ) :
    let a := chance v r
    let b := chance v l
    let F := charge v l
    m*(2-5*a*b) + 2*(a-b)*held l (atLap w (2*m)) ≤
      Locks.tally w (2*m) (predict V short) + Locks.tally w (2*m) (predict V (credit V)) -
      pay w (2*m) (credit V) +
      2*(a-b)*(Locks.tally w (2*m) (predict V F) - pay w (2*m) F) := by
  dsimp only
  induction m with
  | zero => simp [pay,Locks.tally,atLap,held]
  | succ m ih =>
    have e : (number (atLap w (2*m)) : ℤ)%2 = 0 := by rw [evenIndex hw];omega
    have o : (number (atLap w (2*m+1)) : ℤ)%2 ≠ 0 := by rw [evenIndex hw];omega
    have h := reward V ne le (legal_even hw m) e
    have t := mul_le_mul_of_nonneg_left (refund V l (legal_key hw (2*m+1)) o)
      (show 0 ≤ 2*(chance v r-chance v l) by linarith)
    have c : credit V (atLap w (2*m)) (atLap w (2*m+1)) = predict V short (atLap w (2*m+1)) :=
      ite_eq_left e
    have g : credit V (atLap w (2*m+1)) (atLap w (2*m+1+1)) = 0 := ite_eq_right o
    have j : 0 ≤ predict V (credit V) (atLap w (2*m+1)) := (upP V (credit01 V _) _).1
    have i : charge v l (atLap w (2*m)) (atLap w (2*m+1)) =
        chance v l*(1-free (atLap w (2*m+1))) := ite_eq_left e
    have u : charge v l (atLap w (2*m+1)) (atLap w (2*m+1+1)) =
        1-held l (atLap w (2*m+1+1)) := ite_eq_right o
    unfold pay Locks.tally at *
    rw [Nat.mul_succ,Nat.cast_succ]
    simp only [Finset.sum_range_succ,c,g,i,u]
    dsimp only at h
    linarith only [t,ih,h,j]

theorem pairRate (V : Both v) {r l : Rotor} (ne : r ≠ l) (le : chance v l ≤ chance v r) :
    ∀ᵐ w ∂Home.law V, ∀ δ : ℝ, 0 < δ → ∀ᶠ m : ℕ in atTop,
      m * (2-5*chance v r*chance v l) ≤ pay w (2*m) short + δ*m := by
  filter_upwards [forecasts V sh01,forecasts V (credit01 V),forecasts V (charge01 v l),allowed V]
    with w a b c hw
  intro δ d
  obtain ⟨i,u⟩ := eventually_atTop.1 (a (δ/8) (by linarith))
  obtain ⟨j,t⟩ := eventually_atTop.1 (b (δ/8) (by linarith))
  obtain ⟨k,z⟩ := eventually_atTop.1 (c (δ/8) (by linarith))
  filter_upwards [eventually_ge_atTop (i+j+k)] with m g
  have L := u (2*m) (by omega)
  have R := t (2*m) (by omega)
  have C := z (2*m) (by omega)
  push_cast at L R C
  have T : 0 ≤ 2*(chance v r-chance v l) := by linarith
  have h := mul_le_mul_of_nonneg_left C.le T
  have p := mul_nonneg T (held01 l (atLap w (2*m))).1
  have f := mul_le_mul_of_nonneg_right (show 2*(chance v r-chance v l) ≤ 2 by
    linarith [(ch01 v r).2,(ch01 v l).1]) (show 0 ≤ δ/8*(2*(m:ℝ)) by positivity)
  have s := ledger V ne le hw m
  dsimp only at s
  linarith only [L,R,h,p,f,s]

/-- Sharpens the published universal floor using the actual lock kernel. -/
theorem improved (V : Both v) {r l : Rotor} (ne : r ≠ l) (le : chance v l ≤ chance v r) :
    ∀ᵐ w ∂Home.law V, ∀ a : ℝ, a < (2-5*chance v r*chance v l)/2 →
      ∀ᶠ n : ℕ in atTop, a < pay w n short / n := by
  filter_upwards [pairRate V ne le] with w h
  intro a b
  let δ := (2-5*chance v r*chance v l)/2 - a
  have d : 0 < δ := by unfold δ;linarith
  obtain ⟨i,u⟩ := eventually_atTop.1 (h δ d)
  obtain ⟨j,t⟩ := exists_nat_gt (a / δ)
  filter_upwards [eventually_gt_atTop (2*(i+j)+2)] with n hn
  let m := n/2
  have k := u m (by unfold m;omega)
  have y : a < (m:ℝ)*δ := (div_lt_iff₀ d).mp (t.trans_le (by exact_mod_cast (show j ≤ m by unfold m;omega)))
  have p : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  rw [lt_div_iff₀ p]
  have s : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by unfold m;omega)
  have L : 2*(m:ℝ)*a + (m:ℝ)*δ ≤ pay w (2*m) short := by
    unfold δ at *
    linarith
  have a1 : 0 < (m:ℝ)*δ := mul_pos s d
  rcases (show n = 2*m ∨ n = 2*m+1 by unfold m;omega) with r|r
  · rw [r];push_cast;linarith
  · have ext : pay w (2*m) short ≤ pay w (2*m+1) short := by
      unfold pay
      rw [Finset.sum_range_succ]
      exact le_add_of_nonneg_right (sh01 _ _).1
    rw [r];push_cast;linarith


theorem twoThirds (V : Both v) (p : chance v .right = 2/3) :
    ∀ᵐ w ∂Home.law V, ∀ a : ℝ, a < 4/9 →
      ∀ᶠ n : ℕ in atTop, a < pay w n short / n := by
  have e : Rotor.right ≠ Rotor.left := by decide
  have b : chance v .left = 1/3 := by linarith [bothWeights e v]
  filter_upwards [improved V e (by rw [p,b];norm_num)] with w h
  exact fun a ha => h a (by rw [p,b];linarith)

end
end TurmiteLean.Redraw.Probability.Bias
