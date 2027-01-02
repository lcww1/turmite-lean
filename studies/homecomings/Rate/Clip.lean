import Rate.Occupation
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped ENNReal Topology BigOperators symmDiff
namespace TurmiteLean.Redraw.Probability.Rate
noncomputable section
open Classical
open TurmiteLean.EvenDilation TurmiteLean.Highways TurmiteLean.Redraw.Percolation Ports Home Escape HalfLap Locks Paired Bias Phase
set_option maxHeartbeats 1200000
variable {v : Word} {x : Mask} {s A : ℝ} {n k : ℕ}

def firstClip (m : ℕ) (x : Mask) (g : Tiles) : ℝ :=
  ↑(min (2*spanOf (board x g)) m : ℕ)

def price (m : ℕ) : TestFn := fun v x => ∫ g, firstClip m x g ∂plane v

theorem firstB (m x g) : ‖firstClip m x g‖ ≤ (m : ℝ) := by
  rw [Real.norm_eq_abs,abs_of_nonneg (by unfold firstClip;positivity)]
  exact Nat.cast_le.mpr (min_le_right _ _)

theorem priceB (m : ℕ) : limited (price m) m := by
  intro v x
  rw [price,← Real.norm_eq_abs]
  simpa using (norm_integral_le_of_norm_le_const (μ := plane v)
    (f := firstClip m x) (Eventually.of_forall (firstB m x)))

def truncateAt (m k : ℕ) (x : Mask) (w : Weather) : ℝ :=
  ↑(min (elapsed k x w) (k*m) : ℕ)

/-- Each of k laps is charged at most m, while the whole clock is
capped at k*m. The inequality is taken before integration. -/
theorem clippedTotal (m k : ℕ) (v x) :
    total (price m) k v x ≤ ∫ w, truncateAt m k x w ∂weather v := by
  induction k generalizing x with
  | zero => simp [total,truncateAt]
  | succ k ih =>
    let F := fun z : Tiles × Weather =>
      (↑(min (2*spanOf (board x z.1) + elapsed k (advance x z.1) z.2) ((k+1)*m) : ℕ) : ℝ)
    have a : Measurable (fun z : Mask × Weather => elapsed k z.1 z.2) :=
      measurable_from_prod_countable_right (elapsedM k)
    have mf : Measurable F := (measurable_of_countable
      (fun j : ℕ => (↑(min j ((k+1)*m)) : ℝ))).comp
      ((measurable_const.mul (spanMeas.comp ((boardM x).comp measurable_fst))).add
        (a.comp (((advanceM x).comp measurable_fst).prodMk measurable_snd)))
    have i : Integrable F ((plane v).prod (weather v)) := by
      refine Integrable.of_bound mf.aestronglyMeasurable (((k+1)*m : ℕ) : ℝ)
        (Eventually.of_forall fun z => ?_)
      rw [Real.norm_eq_abs,abs_of_nonneg (by unfold F;positivity)]
      exact Nat.cast_le.mpr (min_le_right _ _)
    have r := weatherSplit v
    have e := integral_map r.measurable.aemeasurable
      (mf.aestronglyMeasurable (μ := (weather v).map (fun w : Weather => (w 0,rest w))))
    rw [r.map_eq,integral_prod _ i] at e
    have d : Integrable (firstClip m x) (plane v) := Integrable.of_bound
      ((measurable_of_countable (fun j : ℕ => (↑(min (2*j) m) : ℝ))).comp
        (spanMeas.comp (boardM x))).aestronglyMeasurable _ (Eventually.of_forall (firstB m x))
    change total (price m) (k+1) v x ≤ ∫ w : Weather, F (w 0,rest w) ∂weather v
    have j := predI (totalB (priceB m) k) v x
    rw [← e,total]
    change (∫ g, firstClip m x g ∂plane v) + (∫ g, total (price m) k v (advance x g) ∂plane v) ≤ _
    rw [← integral_add d j]
    apply integral_mono_ae (d.add j) i.integral_prod_left
    filter_upwards [i.prod_right_ae] with g hg
    have u : Integrable (truncateAt m k (advance x g)) (weather v) := by
      refine Integrable.of_bound ((measurable_of_countable (fun j : ℕ =>
        (↑(min j (k*m)) : ℝ))).comp (elapsedM k (advance x g))).aestronglyMeasurable
          ((k*m : ℕ) : ℝ) (Eventually.of_forall fun w => ?_)
      rw [Real.norm_eq_abs,abs_of_nonneg (by unfold truncateAt;positivity)]
      exact Nat.cast_le.mpr (min_le_right _ _)
    refine (add_le_add_right (ih (advance x g)) (firstClip m x g)).trans ?_
    have l := integrable_const (μ := weather v) (firstClip m x g)
    have q := integral_add l u
    rw [integral_const,probReal_univ,one_smul] at q
    rw [← q]
    apply integral_mono (l.add u) hg
    intro w
    simp only [Pi.add_apply,firstClip,truncateAt,F,← Nat.cast_add,Nat.cast_le,Nat.succ_mul]
    omega

theorem cheapPrice (hn : 0 < n) (v x) (cheapRun : (∫ w, capped n x w ∂weather v) < 4*A*n)
    {m : ℕ} (hm : m ≤ n) : avgCost (price m) n v x ≤ 4*A := by
  apply (div_le_iff₀ (by positivity : (0:ℝ) < n)).mpr
  refine (clippedTotal m n v x).trans (le_trans ?_ cheapRun.le)
  have i : Integrable (truncateAt m n x) (weather v) := by
    refine Integrable.of_bound ((measurable_of_countable (fun j : ℕ =>
      (↑(min j (n*m)) : ℝ))).comp (elapsedM n x)).aestronglyMeasurable
        ((n*m : ℕ) : ℝ) (Eventually.of_forall fun w => ?_)
    rw [Real.norm_eq_abs,abs_of_nonneg (by unfold truncateAt;positivity)]
    exact Nat.cast_le.mpr (min_le_right _ _)
  apply integral_mono i (capI v n x)
  intro w
  unfold truncateAt capped
  rw [pow_two]
  exact Nat.cast_le.mpr (min_le_min le_rfl (Nat.mul_le_mul_left n hm))

end
end TurmiteLean.Redraw.Probability.Rate

