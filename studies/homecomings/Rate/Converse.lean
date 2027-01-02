import Rate.Stationary
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped ENNReal Topology BigOperators symmDiff
namespace TurmiteLean.Redraw.Probability.Rate
noncomputable section
open Classical
open TurmiteLean.EvenDilation TurmiteLean.Highways TurmiteLean.Redraw.Percolation Ports Home Escape HalfLap Locks Paired Bias Phase
set_option maxHeartbeats 1200000
variable {v : Word} {x : Mask} {s A : ℝ} {n k : ℕ}

def stopAt (m k : ℕ) (x : Mask) (w : Weather) : ℝ :=
  ↑(min (elapsed k x w) m : ℕ)

/-- Conversely, clipping each lap at a common ceiling m costs at least
as much as clipping the whole clock once at m. -/
theorem reverseClip (m k : ℕ) (v x) :
    (∫ w, stopAt m k x w ∂weather v) ≤ total (price m) k v x := by
  induction k generalizing x with
  | zero => simp [total,stopAt,elapsed]
  | succ k ih =>
    let F := fun z : Tiles × Weather =>
      (↑(min (2*spanOf (board x z.1) + elapsed k (advance x z.1) z.2) m : ℕ) : ℝ)
    have a : Measurable (fun z : Mask × Weather => elapsed k z.1 z.2) :=
      measurable_from_prod_countable_right (elapsedM k)
    have mf : Measurable F := (measurable_of_countable
      (fun j : ℕ => (↑(min j m) : ℝ))).comp
      ((measurable_const.mul (spanMeas.comp ((boardM x).comp measurable_fst))).add
        (a.comp (((advanceM x).comp measurable_fst).prodMk measurable_snd)))
    have i : Integrable F ((plane v).prod (weather v)) := by
      refine Integrable.of_bound mf.aestronglyMeasurable (m : ℝ)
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
    change (∫ w : Weather, F (w 0,rest w) ∂weather v) ≤ total (price m) (k+1) v x
    have j := predI (totalB (priceB m) k) v x
    rw [← e,total]
    change _ ≤ (∫ g, firstClip m x g ∂plane v) + (∫ g, total (price m) k v (advance x g) ∂plane v)
    rw [← integral_add d j]
    apply integral_mono_ae i.integral_prod_left (d.add j)
    filter_upwards [i.prod_right_ae] with g hg
    have u : Integrable (stopAt m k (advance x g)) (weather v) := by
      refine Integrable.of_bound ((measurable_of_countable (fun j : ℕ =>
        (↑(min j m) : ℝ))).comp (elapsedM k (advance x g))).aestronglyMeasurable
          (m : ℝ) (Eventually.of_forall fun w => ?_)
      rw [Real.norm_eq_abs,abs_of_nonneg (by unfold stopAt;positivity)]
      exact Nat.cast_le.mpr (min_le_right _ _)
    refine le_trans ?_ (add_le_add_right (ih (advance x g)) (firstClip m x g))
    have l := integrable_const (μ := weather v) (firstClip m x g)
    have q := integral_add l u
    rw [integral_const,probReal_univ,one_smul] at q
    rw [← q]
    apply integral_mono hg (l.add u)
    intro w
    simp only [Pi.add_apply,firstClip,stopAt,F,← Nat.cast_add,Nat.cast_le]
    omega

theorem invariantTotal {M : TestFn → ℝ} (h : obstruction A M)
    {f : TestFn} {B : ℝ} (b : limited f B) (k : ℕ) : M (total f k) = k * M f := by
  induction k with
  | zero =>
    rw [show total f 0 = fun _ _ => 0 from rfl,h.1];simp
  | succ k ih =>
    rw [show total f (k+1) = fun v x => f v x + predict (total f k) v x from rfl,
      h.2.1 _ _ _ _ b (predB (totalB b k)),h.2.2.2.2.1 _ _ (totalB b k),ih]
    push_cast;ring

theorem incompatible {M : TestFn → ℝ} (h : obstruction A M) {B : ℝ} (ab : A < B)
    (b : neighbourhoodBlock B) : False := by
  obtain ⟨n,hn,δ,d,u⟩ := b
  let f := total (price (n^2)) n
  let a := -(4*B*n)
  have hf := totalB (priceB (n^2)) n
  have ha : limited (fun _ _ => a) |a| := fun _ _ => le_rfl
  have r : limited (fun v y => f v y + a) (↑n*↑(n^2 : ℕ)+|a|) :=
    fun v y => (abs_add_le _ _).trans (add_le_add (hf v y) le_rfl)
  have m := h.2.2.2.1 _ _ δ r d (by
    intro v V g y hy
    have k : 4*B*n ≤ f v y := (u v V g y hy).trans (reverseClip (n^2) n v y)
    unfold a;linarith)
  rw [h.2.1 _ _ _ _ hf ha,h.1,invariantTotal h (priceB _)] at m
  have q := mul_le_mul_of_nonneg_left (h.2.2.2.2.2 (n^2)) (Nat.cast_nonneg (α := ℝ) n)
  unfold a at m
  nlinarith [mul_lt_mul_of_pos_left ab (show (0:ℝ) < n by positivity)]

theorem blockCriterion :
    (∀ A : ℝ, 0 < A → neighbourhoodBlock A) ↔
      (∀ A : ℝ, 0 < A → ∀ M, ¬obstruction A M) := by
  constructor
  · intro all A ha M h
    exact incompatible h (show A < A+1 by linarith) (all _ (by linarith))
  · intro no A ha
    by_contra bad
    obtain ⟨M,h⟩ := extractMean bad
    exact no A ha M h

end
end TurmiteLean.Redraw.Probability.Rate

