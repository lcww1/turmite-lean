import Locks.Pair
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

theorem atPoint (V : Both v) {f : Mask → ℝ} (h : UnitF f) (x y : Mask) :
    (kernel v x y).toReal * f y ≤ P V f x := by
  have g := (integrable_const (μ := trans V x) (f y)).indicator (measurableSet_singleton y)
  have e := integral_mono g (integr h) (show ({y} : Set Mask).indicator (fun _ => f y) ≤ f from by
    intro z
    by_cases hz : z = y
    · subst z; simp
    · simpa [hz] using (h z).1)
  simpa only [P,integral_indicator (measurableSet_singleton _),setIntegral_const,
    measureReal_def,atom,smul_eq_mul] using e

theorem hold (V : Both v) {x : Mask} (k : Good v x) {f : Mask → ℝ} (h : UnitF f) :
    q v ^ 2 * f x ≤ P V (P V f) x := by
  obtain ⟨g,a⟩ := nonempty_of_measure_ne_zero k.1
  let y := dest x (g (0,0))
  have t := remains V k (can_one a)
  have fin : kernel v x y * kernel v y x ≠ ∞ :=
    ENNReal.mul_ne_top (by rw [← atom V];exact measure_ne_top _ _)
      (by rw [← atom V];exact measure_ne_top _ _)
  have b := ENNReal.toReal_mono fin t
  rw [ENNReal.toReal_pow,ENNReal.toReal_mul] at b
  exact (mul_le_mul_of_nonneg_right b (h x).1).trans (by
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left (atPoint V h y x) ENNReal.toReal_nonneg).trans
      (atPoint V (upP V h) x y))

def sq (f : Mask → ℝ) := fun x => f x ^ 2
def diffSq (f g : Mask → ℝ) := fun x => (f x - g x)^2
theorem sq01 {f} (h : UnitF f) : UnitF (sq f) :=
  fun x => ⟨sq_nonneg _,pow_le_one₀ (h x).1 (h x).2⟩
theorem diff01 {f g} (h : UnitF f) (k : UnitF g) : UnitF (diffSq f g) := by
  intro x
  refine ⟨sq_nonneg _,?_⟩
  unfold diffSq
  obtain ⟨a,b⟩ := h x
  obtain ⟨c,d⟩ := k x
  nlinarith [mul_nonneg (show 0 ≤ 1-(f x-g x) by linarith) (show 0 ≤ 1+(f x-g x) by linarith)]

theorem meanSquare (V : Both v) (n : ℕ) (x : Mask) {f} (h : UnitF f) (t : ℝ)
    (_b : t ∈ Icc (0:ℝ) 1) :
    E V n (diffSq f (fun _ => t)) x = E V n (sq f) x - 2*t*E V n f x + t^2 := by
  let g := fun w => f (Escape.state n x w)
  have ig : Integrable g (Home.law V) :=
    real_int ((measurable_of_countable f).comp (ms n x)) (fun _ => small h _)
  have isq : Integrable (fun w => g w^2) (Home.law V) :=
    real_int ((measurable_of_countable (sq f)).comp (ms n x)) (fun _ => small (sq01 h) _)
  change (∫ w, (g w-t)^2 ∂Home.law V) = _
  simp_rw [show ∀ w, (g w-t)^2 = g w ^ 2 - 2*t*g w + t^2 from fun w => by ring]
  rw [integral_add (isq.sub' (ig.const_mul (2*t))) (integrable_const _),
    integral_sub isq (ig.const_mul _),integral_const_mul,integral_const]
  simp [E,sq,g]

theorem twoE (V : Both v) {f} (h : UnitF f) : E V 2 f = P V (P V f) := by
  rw [ES V 1 h,ES V 0 h,initial]

theorem varHold (V : Both v) {x} (k : Good v x) {f} (h : UnitF f) :
    q v ^ 2 * diffSq f (E V 2 f) x + sq (E V 2 f) x ≤ E V 2 (sq f) x := by
  let t := E V 2 f x
  have b : t ∈ Icc (0:ℝ) 1 := upE V 2 h x
  have c := hold V k (diff01 h (g := fun _ => t) (fun _ => b))
  rw [← twoE V (diff01 h (fun _ => b)),meanSquare V 2 x h t b] at c
  change q v^2 * (f x-t)^2 + t^2 ≤ _
  change q v^2 * (f x-t)^2 ≤ E V 2 (sq f) x - 2*t*t+t^2 at c
  linarith

theorem jensenDiff (V : Both v) (n : ℕ) (x : Mask) {f g} (h : UnitF f) (b : UnitF g) :
    (E V n f x - E V n g x)^2 ≤ E V n (diffSq f g) x := by
  let t := E V n f x - E V n g x
  have ig {a} (ha : UnitF a) : Integrable (fun w => a (Escape.state n x w)) (Home.law V) :=
    real_int ((measurable_of_countable a).comp (ms n x)) (fun _ => small ha _)
  have e := integral_mono ((((ig h).sub (ig b)).const_mul (2*t)).sub (integrable_const (t^2)))
    (ig (diff01 h b)) (by
      intro w
      simp only [Pi.sub_apply,diffSq]
      nlinarith [sq_nonneg (f (Escape.state n x w)-g (Escape.state n x w)-t)])
  simp only [Pi.sub_apply] at e
  rw [integral_sub (((ig h).sub' (ig b)).const_mul (2*t)) (integrable_const _), integral_const_mul,
      integral_sub (ig h) (ig b),integral_const] at e
  simp only [probReal_univ,one_smul] at e
  unfold t at e
  unfold E at e ⊢
  linarith

end
end TurmiteLean.Redraw.Probability.Locks
