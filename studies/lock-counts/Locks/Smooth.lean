import Locks.Energy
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

theorem allowed (V : Both v) :
    ∀ᵐ w ∂Home.law V, ∀ (n : ℕ) (x : Mask), kernel v x (w n x) ≠ 0 := by
  refine ae_all_iff.mpr fun n => ae_all_iff.mpr fun x => ?_
  have h : MeasurePreserving (fun w : Home.Stream => w n x) (Home.law V) (trans V x) :=
    (measurePreserving_eval_infinitePi (trans V) x).comp
      (measurePreserving_eval_infinitePi (fun _ : ℕ => Home.menu V) n)
  exact h.quasiMeasurePreserving.ae (on_step V x)

def Legal (v : Word) (w : Home.Stream) := ∀ (n : ℕ) (x : Mask), kernel v x (w n x) ≠ 0

theorem legal_even {w} (h : Legal v w) (n : ℕ) : Good v (atLap w (2*n)) := by
  induction n with
  | zero => exact home_good _
  | succ n ih =>
    rw [Nat.mul_succ,show 2*n+2 = 2*n+1+1 by omega,atLap,atLap]
    exact nextGood ih (h _ _) (h _ _)

theorem legal_key {w} (h : Legal v w) (n : ℕ) : AnyKey v (atLap w n) := by
  induction n with
  | zero => exact ⟨(home_good _).1,_,blank⟩
  | succ n ih => exact nextKey ih (h _ _)

theorem energy (V : Both v) {f} (h : UnitF f) (n : ℕ) :
    n * q v ^ 2 * (E V (2*n) f ∅ - E V (2*n+2) f ∅)^2 ≤ E V (2*n+2) (sq f) ∅ := by
  induction n generalizing f with
  | zero =>
    rw [Nat.cast_zero,zero_mul,zero_mul]
    exact (upE V _ (sq01 h) _).1
  | succ n ih =>
    let g := E V 2 f
    have b := upE V 2 h
    have plus {u} (k : UnitF u) (m : ℕ) : E V (m+2) u = E V m (E V 2 u) := by
      rw [ER V (m+1) k,ER V m (upP V k),twoE V k]
    have J := mul_le_mul_of_nonneg_left (jensenDiff V (2*n+2) ∅ h b) (sq_nonneg (q v))
    have t := ih b
    have ig {a} (ha : UnitF a) : Integrable (fun w => a (Escape.state (2*n+2) ∅ w)) (Home.law V) :=
      real_int ((measurable_of_countable a).comp (ms _ _)) (fun _ => small ha _)
    have m := integral_mono_ae (((ig (diff01 h b)).const_mul (q v ^ 2)).add (ig (sq01 b)))
      (ig (upE V 2 (sq01 h))) (by
        filter_upwards [allowed V] with w hw
        simp only [Pi.add_apply,location]
        rw [show 2*n+2 = 2*(n+1) by ring]
        exact varHold V (legal_even hw (n+1)) h)
    simp only [Pi.add_apply] at m
    rw [integral_add ((ig (diff01 h b)).const_mul _) (ig (sq01 b)),integral_const_mul] at m
    change q v^2 * E V (2*n+2) (diffSq f g) ∅ + E V (2*n+2) (sq g) ∅ ≤
      E V (2*n+2) (E V 2 (sq f)) ∅ at m
    rw [Nat.mul_succ,plus (sq01 h) (2*n+2),plus h (2*n+2),Nat.cast_succ]
    rw [plus h (2*n)] at J ⊢
    dsimp only [g] at m
    linarith only [m,t,J]

theorem smooth (V : Both v) {f} (h : UnitF f) {δ : ℝ} (d : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, E V (2*n+2) f ∅ ≤ E V (2*n) f ∅ + δ := by
  have p := qpos V
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_gt_atTop (1 / (q v^2*δ^2)))] with n hn
  have a := (energy V h n).trans (upE V _ (sq01 h) ∅).2
  by_contra! j
  have l : δ^2 ≤ (E V (2*n) f ∅ - E V (2*n+2) f ∅)^2 := by
    rw [← neg_sq δ]
    exact sq_le_sq.mpr (by rw [abs_neg,abs_of_pos d,abs_of_neg (by linarith)];linarith)
  have g := (mul_le_mul_of_nonneg_left l (by positivity : 0 ≤ (n:ℝ)*q v^2)).trans a
  rw [div_lt_iff₀ (by positivity)] at hn
  linarith

end
end TurmiteLean.Redraw.Probability.Locks
