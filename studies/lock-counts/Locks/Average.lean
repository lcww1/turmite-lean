import Escape
import Home
import Mathlib.MeasureTheory.Integral.Prod
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal symmDiff
namespace TurmiteLean.Redraw.Probability.Locks
open TurmiteLean.EvenDilation TurmiteLean.Highways TurmiteLean.Redraw.Percolation Ports Home Escape HalfLap
noncomputable section
open Classical
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096
variable {v : Word}

open scoped Topology
theorem splitLaw (V : Both v) (x : Mask) :
    MeasurePreserving (fun w : Home.Stream => (w 0 x,skip w)) (Home.law V)
      ((trans V x).prod (Home.law V)) := by
  have m : Measurable (fun w : Home.Stream => (w 0 x,skip w)) :=
    ((measurable_pi_apply x).comp (measurable_pi_apply 0)).prodMk
      (Measurable.of_eval fun i => measurable_pi_apply _)
  refine ⟨m,(Measure.prod_eq (μ := trans V x) (ν := Home.law V) ?_).symm⟩
  intro s t hs ht
  rw [Measure.map_apply m (hs.prod ht)]
  have E : (fun w : Home.Stream => (w 0 x,skip w)) ⁻¹' (s ×ˢ t) =
      ⋃ i : s, branch x i.val t := by
    ext w
    simp [branch]
  have d : Pairwise (Function.onFun Disjoint fun i : s => branch x i.val t) := by
    intro i j ne
    exact Set.disjoint_left.mpr fun _ a b => ne (Subtype.ext (a.1.symm.trans b.1))
  rw [E,measure_iUnion d (fun _ => branch_meas _ _ ht)]
  simp_rw [factor V _ _ ht,← atom V]
  rw [ENNReal.tsum_mul_right]
  exact congrArg (fun u => u * Home.law V t) (tsum_measure_preimage_singleton (μ := trans V x)
    (f := id) s.to_countable (fun y _ => measurableSet_singleton y))

theorem real_int {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
    {f : α → ℝ} (hf : Measurable f) {b : ℝ} (h : ∀ x, |f x| ≤ b) : Integrable f μ :=
  (integrable_const b).mono' hf.aestronglyMeasurable
    (Eventually.of_forall fun x => by simpa using h x)

theorem step_int (V : Both v) (x : Mask) (f : Mask → Home.Stream → ℝ)
    (m : ∀ y, Measurable (f y)) {b : ℝ} (h : ∀ y w, |f y w| ≤ b) :
    (∫ w, f (w 0 x) (skip w) ∂Home.law V) = ∫ y, ∫ w, f y w ∂Home.law V ∂trans V x := by
  let g := Function.uncurry f
  have mg : Measurable g := measurable_from_prod_countable_right m
  trans ∫ p, g p ∂(trans V x).prod (Home.law V)
  swap
  · exact integral_prod g (real_int mg (fun z => h z.1 z.2))
  have P := splitLaw V x
  have j := integral_map P.measurable.aemeasurable (mg.aestronglyMeasurable (μ := (Home.law V).map (fun w => (w 0 x,skip w))))
  rw [P.map_eq] at j
  exact j.symm


theorem on_step (V : Both v) (x : Mask) :
    ∀ᵐ y ∂trans V x, kernel v x y ≠ 0 := by
  rw [ae_iff]
  simp only [ne_eq,not_not]
  apply measure_mono_null (t := ⋃ y : {y // kernel v x y = 0}, ({y.val} : Set Mask))
  · intro y h; exact mem_iUnion.mpr ⟨⟨y,h⟩,rfl⟩
  · exact le_bot_iff.mp ((measure_iUnion_le _).trans (by simp [atom]))

theorem ms (n : ℕ) (x : Mask) : Measurable (Escape.state n x) :=
  measurable_to_countable' fun y => here_meas n x y

def P (V : Both v) (f : Mask → ℝ) (x : Mask) := ∫ y, f y ∂trans V x
def E (V : Both v) (n : ℕ) (f : Mask → ℝ) (x : Mask) :=
  ∫ w, f (Escape.state n x w) ∂Home.law V
def UnitF (f : Mask → ℝ) := ∀ x, f x ∈ Icc (0:ℝ) 1

theorem small {f : Mask → ℝ} (h : UnitF f) (x : Mask) : |f x| ≤ 1 :=
  (abs_of_nonneg (h x).1).trans_le (h x).2

theorem integr {f : Mask → ℝ} (h : UnitF f) {μ : Measure Mask} [IsProbabilityMeasure μ] :
    Integrable f μ := real_int (measurable_of_countable _) (small h)

theorem int01 {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
    {f : α → ℝ} (m : Measurable f) (h : ∀ x, f x ∈ Icc (0:ℝ) 1) :
    (∫ x, f x ∂μ) ∈ Icc (0:ℝ) 1 := by
  have a : Integrable f μ := real_int m (fun x => (abs_of_nonneg (h x).1).trans_le (h x).2)
  exact ⟨integral_nonneg (fun x => (h x).1),
    (integral_mono a (integrable_const (1:ℝ)) (fun x => (h x).2)).trans (by simp)⟩

theorem upP (V : Both v) {f : Mask → ℝ} (h : UnitF f) : UnitF (P V f) :=
  fun _ => int01 (measurable_of_countable _) h

theorem upE (V : Both v) (n : ℕ) {f : Mask → ℝ} (h : UnitF f) : UnitF (E V n f) :=
  fun x => int01 ((measurable_of_countable f).comp (ms n x)) fun w => h (Escape.state n x w)

theorem initial (V : Both v) (f : Mask → ℝ) : E V 0 f = f := by ext; simp [E,Escape.state]

theorem ES (V : Both v) (n : ℕ) {f : Mask → ℝ} (h : UnitF f) :
    E V (n+1) f = P V (E V n f) := by
  ext x
  exact step_int V x (fun y w => f (Escape.state n y w))
    (fun y => (measurable_of_countable _).comp (ms n y)) (fun y w => small h (Escape.state n y w))

theorem ER (V : Both v) (n : ℕ) {f : Mask → ℝ} (h : UnitF f) :
    E V (n+1) f = E V n (P V f) := by
  induction n with
  | zero => rw [ES V 0 h,initial,initial]
  | succ n ih => rw [ES V _ h,ih,ES V _ (upP V h)]

end
end TurmiteLean.Redraw.Probability.Locks
