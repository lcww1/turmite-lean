import Locks.Sample
import Locks.Late
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal symmDiff
namespace TurmiteLean.Redraw.Probability.Locks
open TurmiteLean.EvenDilation TurmiteLean.Highways TurmiteLean.Redraw.Percolation Ports Home Escape HalfLap
noncomputable section
open Classical
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096
open scoped Topology
variable {v : Word}

/-- Conditional chance of the short circuit on the following lap,
credited only when the current lap starts at an even boundary. -/
def credit (V : Both v) (x y : Mask) :=
  if (number x : ℤ)%2 = 0 then predict V short y else 0

theorem credit01 (V : Both v) (x : Mask) : UnitF (credit V x) := by
  intro y
  unfold credit
  split
  · exact upP V (sh01 y) y
  · simp

theorem second (V : Both v) {x} (k : Good v x) (even : (number x : ℤ)%2 = 0) :
    q v ^ 2 ≤ predict V (credit V) x := by
  obtain ⟨g,a⟩ := nonempty_of_measure_ne_zero k.1
  let z := g (0,0)
  let y := dest x z
  have t := remains V k (can_one a)
  have fin : kernel v x y * kernel v y x ≠ ∞ :=
    ENNReal.mul_ne_top (by rw [← atom V];exact measure_ne_top _ _)
      (by rw [← atom V];exact measure_ne_top _ _)
  have b := ENNReal.toReal_mono fin t
  rw [ENNReal.toReal_pow,ENNReal.toReal_mul] at b
  have r : x = dest y z := by ext; simp only [y,dest,Finset.mem_symmDiff];tauto
  have e : short y x = 1 := ite_eq_left ⟨z,r⟩
  have d := atPoint V (sh01 y) y x
  rw [e,mul_one] at d
  refine b.trans ((mul_le_mul_of_nonneg_left d ENNReal.toReal_nonneg).trans ?_)
  simpa only [credit,ite_eq_left even,predict] using atPoint V (credit01 V x) x y

theorem evenIndex {w : Home.Stream} (hw : Legal v w) (n : ℕ) :
    (number (atLap w n) : ℤ)%2 = (n:ℤ)%2 := by
  induction n with
  | zero => simp [atLap,number]
  | succ n ih =>
    rw [atLap,(odd_change (legal_key hw n).1 (hw _ _)).2]
    omega

theorem banked (V : Both v) {w} (hw : Legal v w) (m : ℕ) :
    m * (q v + q v ^ 2) + pay w (2*m) (credit V) ≤
    tally w (2*m) (predict V short) + tally w (2*m) (predict V (credit V)) := by
  induction m with
  | zero => simp [pay,tally]
  | succ m ih =>
    have l := legal_even hw m
    have a : (number (atLap w (2*m)) : ℤ)%2 = 0 := by rw [evenIndex hw];omega
    have d : (number (atLap w (2*m+1)) : ℤ)%2 ≠ 0 := by rw [evenIndex hw];omega
    have h : q v ≤ predict V short (atLap w (2*m)) := price V l
    have b := second V l a
    have j : 0 ≤ predict V (credit V) (atLap w (2*m+1)) := (upP V (credit01 V _) _).1
    have c : credit V (atLap w (2*m)) (atLap w (2*m+1)) = predict V short (atLap w (2*m+1)) :=
      ite_eq_left a
    have e : credit V (atLap w (2*m+1)) (atLap w (2*m+1+1)) = 0 := ite_eq_right d
    unfold pay tally at *
    rw [Nat.mul_succ,Nat.cast_succ]
    simp only [Finset.sum_range_succ,c,e]
    linarith

theorem pairs_ae (V : Both v) :
    ∀ᵐ w ∂Home.law V, ∀ δ : ℝ, 0 < δ → ∀ᶠ m : ℕ in atTop,
      m * (q v + q v ^ 2) ≤ pay w (2*m) short + δ*m := by
  filter_upwards [forecasts V sh01,forecasts V (credit01 V),allowed V] with w a b hw
  intro δ d
  obtain ⟨i,u⟩ := eventually_atTop.1 (a (δ/4) (by linarith))
  obtain ⟨j,t⟩ := eventually_atTop.1 (b (δ/4) (by linarith))
  filter_upwards [eventually_ge_atTop (i+j)] with m g
  have l := u (2*m) (by omega)
  have r := t (2*m) (by omega)
  push_cast at l r
  linarith [banked V hw m]

/-- Every rate strictly below the bound is eventually exceeded. -/
theorem four_moves (V : Both v) :
    ∀ᵐ w ∂Home.law V, ∀ a : ℝ, a < (q v + q v^2)/2 →
      ∀ᶠ n : ℕ in atTop, a < pay w n short / n := by
  filter_upwards [pairs_ae V] with w h
  intro a b
  let δ := (q v + q v^2)/2 - a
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

theorem three_eighths (V : Both v) (B : Balanced v) :
    ∀ᵐ w ∂Home.law V, ∀ a : ℝ, a < 3/8 →
      ∀ᶠ n : ℕ in atTop, a < pay w n short / n := by
  filter_upwards [four_moves V] with w h
  exact fun a b => h a (by rw [balQ B];linarith)

end
end TurmiteLean.Redraw.Probability.Locks
