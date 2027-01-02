import Rate.Law
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped ENNReal Topology BigOperators symmDiff
namespace TurmiteLean.Redraw.Probability.Rate
noncomputable section
open Classical
open TurmiteLean.EvenDilation TurmiteLean.Highways TurmiteLean.Redraw.Percolation Ports Home Escape HalfLap Locks Paired Bias Phase
set_option maxHeartbeats 1200000
variable {v : Word} {x : Mask} {s A : ℝ} {n k : ℕ}

/-- Two state codes, the whole filled board, and the unary physical clock. -/
abbrev Bits := ℕ → Bool
abbrev Frame := Bits × Bits × (Cell → Bool) × Bits

def recordLap (code : Mask → Bits) (_ : Word) (x : Mask) (g : Tiles) : Frame :=
  (code x, code (advance x g), fun c => decide (board x g c = .right),
    fun j => decide (j < 2*spanOf (board x g)))

theorem recordM (code v x) : Measurable (recordLap code v x) := by
  have b : Measurable (fun g c => decide (board x g c = .right)) :=
    Measurable.of_eval fun c =>
      (measurable_of_countable (fun r : Rotor => decide (r = .right))).comp
        ((measurable_pi_apply c).comp (boardM x))
  have t : Measurable (fun g (j : ℕ) => decide (j < 2*spanOf (board x g))) :=
    Measurable.of_eval fun j =>
      (measurable_of_countable (fun i : ℕ => decide (j < 2*i))).comp (spanMeas.comp (boardM x))
  exact measurable_const.prodMk (((measurable_of_countable code).comp (advanceM x)).prodMk
    (b.prodMk t))

def stillGoing (j : ℕ) := {z : Frame | z.2.2.2 j = true}

def timeTest (m : ℕ) (z : Frame) : ℝ :=
  ∑ j ∈ Finset.range m, (stillGoing j).indicator (1 : Frame → ℝ) z

theorem timeCont (m) : Continuous (timeTest m) := by
  apply continuous_finsetSum
  intro j _
  have c : Continuous (fun z : Frame => z.2.2.2 j) :=
    (continuous_apply j).comp continuous_snd.snd.snd
  have e : (stillGoing j).indicator (1 : Frame → ℝ) =
      (fun b : Bool => if b then (1:ℝ) else 0) ∘ fun z : Frame => z.2.2.2 j := by
    funext z
    cases e : z.2.2.2 j <;> simp [Set.indicator,stillGoing,e]
  rw [e]
  exact continuous_of_discreteTopology.comp c

theorem timeEq (code v x g m) :
    timeTest m (recordLap code v x g) = firstClip m x g := by
  induction m with
  | zero => simp [timeTest,firstClip]
  | succ m ih =>
    unfold timeTest at *
    rw [Finset.sum_range_succ,ih]
    simp only [firstClip,Set.indicator,stillGoing,mem_ofPred_eq,recordLap,decide_eq_true_eq,
      Pi.one_apply]
    split
    · rw [min_eq_right (by omega),min_eq_right (by omega),Nat.cast_succ]
    · rw [min_eq_left (by omega),min_eq_left (by omega),add_zero]

theorem finiteTime {μ : Measure Frame} [IsProbabilityMeasure μ]
    (b : ∀ m, (∫ z, timeTest m z ∂μ) ≤ 4*A) :
    (∑' j, μ (stillGoing j)) ≤ ENNReal.ofReal (4*A) := by
  rw [ENNReal.tsum_eq_iSup_nat]
  apply iSup_le
  intro m
  have ms (j) : MeasurableSet (stillGoing j) := by
    have h : Measurable (fun z : Frame => z.2.2.2 j) :=
      (measurable_pi_apply j).comp measurable_snd.snd.snd
    exact h (measurableSet_singleton true)
  have u := b m
  unfold timeTest at u
  rw [integral_finsetSum _ (f := fun j => (stillGoing j).indicator (1 : Frame → ℝ))
    (fun j _ => (integrable_const (1:ℝ)).indicator (ms j))] at u
  simp only [integral_indicator_one (ms _)] at u
  have t := ENNReal.ofReal_le_ofReal u
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => measureReal_nonneg)] at t
  simpa only [measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)] using t

end
end TurmiteLean.Redraw.Probability.Rate

