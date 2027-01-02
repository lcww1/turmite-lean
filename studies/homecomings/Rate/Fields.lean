import Phase.Duration
import Rate.Returns
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped ENNReal Topology BigOperators symmDiff
namespace TurmiteLean.Redraw.Probability.Rate
noncomputable section
open Classical
open TurmiteLean.EvenDilation TurmiteLean.Highways TurmiteLean.Redraw.Percolation Ports Home Escape HalfLap Locks Paired Bias Phase
set_option maxHeartbeats 1200000
variable {v : Word} {x : Mask} {s A : ℝ} {n k : ℕ}

/-- Finite accessibility, expressed by closure under positive transitions. -/
def accessible (v : Word) (x : Mask) :=
  ∀ S : Mask → Prop, S ∅ → (∀ a b, S a → kernel v a b ≠ 0 → S b) → S x

theorem initial (v : Word) : accessible v ∅ := fun _ h _ => h

theorem move (V : Both v) (h : accessible v x) :
    ∀ᵐ g ∂plane v, board x g ∈ event x (advance x g) ∧ accessible v (advance x g) := by
  have k := h (AnyKey v) ⟨(home_good v).1,_,blank⟩ (fun _ _ => nextKey)
  obtain ⟨a,b⟩ := actualLap V k
  filter_upwards [b,a.quasiMeasurePreserving.ae (on_step V x)] with g u t
  exact ⟨u.1,fun S e c => c x _ (h S e c) t⟩

def discount (s : ℝ) (k : ℕ) (x : Mask) (w : Weather) :=
  exp (-(s * elapsed k x w))

theorem discM (s k x) : Measurable (discount s k x) :=
  (measurable_of_countable (fun j : ℕ => exp (-(s * j)))).comp (elapsedM k x)

theorem discB (hs : 0 ≤ s) (k x w) : discount s k x w ≤ 1 :=
  exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))

theorem discI (v : Word) (hs : 0 ≤ s) (k x) : Integrable (discount s k x) (weather v) := by
  apply Integrable.of_bound (discM s k x).aestronglyMeasurable 1
  exact Eventually.of_forall fun w => by
    rw [Real.norm_eq_abs,abs_of_pos (show 0 < discount s k x w from exp_pos _)]
    exact discB hs k x w

def transform (v : Word) (s : ℝ) (k : ℕ) (x : Mask) :=
  ∫ w, discount s k x w ∂weather v

theorem transformB (v : Word) (hs : 0 ≤ s) (k x) : transform v s k x ≤ 1 := by
  simpa [transform] using integral_mono (discI v hs k x) (integrable_const (1:ℝ))
    (discB hs k x)

def stepPay (v : Word) (s : ℝ) (k : ℕ) (x : Mask) (g : Tiles) :=
  exp (-(s * ((2 * spanOf (board x g) : ℕ) : ℝ))) * transform v s k (advance x g)

theorem splitTransform (v : Word) (hs : 0 ≤ s) (k x) :
    Integrable (stepPay v s k x) (plane v) ∧
    transform v s (k+1) x = ∫ g, stepPay v s k x g ∂plane v := by
  let F := fun z : Tiles × Weather =>
    exp (-(s * ((2 * spanOf (board x z.1) : ℕ) : ℝ))) * discount s k (advance x z.1) z.2
  have m : Measurable (fun p : Mask × Weather => discount s k p.1 p.2) :=
    measurable_from_prod_countable_right (discM s k)
  have mf : Measurable F :=
    ((measurable_of_countable (fun j : ℕ => exp (-(s * ((2 * j : ℕ) : ℝ))))).comp
      (spanMeas.comp ((boardM x).comp measurable_fst))).mul
        (m.comp (((advanceM x).comp measurable_fst).prodMk measurable_snd))
  have d : discount s (k+1) x = F ∘ fun w : Weather => (w 0,rest w) := by
    ext w
    simp only [F,Function.comp_apply,discount,elapsed,Nat.cast_add,mul_add,neg_add,exp_add]
  have r := weatherSplit v
  have i : Integrable F ((plane v).prod (weather v)) :=
    (r.integrable_comp mf.aestronglyMeasurable).mp (d ▸ discI v hs (k+1) x)
  have e := integral_map r.measurable.aemeasurable
    (mf.aestronglyMeasurable (μ := (weather v).map (fun w : Weather => (w 0,rest w))))
  rw [r.map_eq,integral_prod _ i] at e
  have u : stepPay v s k x = fun g => ∫ w, F (g,w) ∂weather v := by
    ext g
    simp only [F,integral_const_mul,stepPay,transform]
  rw [u,transform,d]
  exact ⟨i.integral_prod_left,e.symm⟩

end
end TurmiteLean.Redraw.Probability.Rate

