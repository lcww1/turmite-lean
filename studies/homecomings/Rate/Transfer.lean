import Rate.Record
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped ENNReal Topology BigOperators symmDiff
namespace TurmiteLean.Redraw.Probability.Rate
noncomputable section
open Classical
open TurmiteLean.EvenDilation TurmiteLean.Highways TurmiteLean.Redraw.Percolation Ports Home Escape HalfLap Locks Paired Bias Phase
set_option maxHeartbeats 1200000
variable {v : Word} {x : Mask} {s A : ℝ} {n k : ℕ}

variable {M : TestFn → ℝ}

theorem localLower (h : obstruction A M) {f : TestFn} {B δ a : ℝ}
    (b : limited f B) (p : 0 < δ)
    (l : ∀ v, Both v → |chance v .right - 1/2| ≤ δ → ∀ x, accessible v x → a ≤ f v x) :
    a ≤ M f := by
  have c : limited (fun _ _ => -a) |-a| := fun _ _ => le_rfl
  have u : limited (fun v y => f v y + -a) (B+|-a|) :=
    fun v y => (abs_add_le _ _).trans (add_le_add (b v y) le_rfl)
  have t := h.2.2.2.1 _ _ δ u p (fun v V g y e => by linarith [l v V g y e])
  rw [h.2.1 _ _ _ _ b c,h.1] at t
  linarith

/-- Uniform conditional identities near balance become exact identities
in the limiting probability law. -/
def vanishes (F : TestFn) :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ v, Both v → |chance v .right - 1/2| ≤ δ →
      ∀ y, accessible v y → |F v y| ≤ ε

theorem transferZero (h : obstruction A M) {f : TestFn} {B : ℝ}
    (b : limited f B) (q : vanishes f) : M f = 0 := by
  have c : limited (fun v y => (-1:ℝ) * f v y) B := fun v y => by simpa using b v y
  by_contra e
  obtain ⟨δ,d,u⟩ := q (|M f|/2) (by exact half_pos (abs_pos.mpr e))
  have l := localLower h b d (a := -(|M f|/2))
    (fun v V t y a => (abs_le.mp (u v V t y a)).1)
  have r := localLower h c d (a := -(|M f|/2))
    (fun v V t y a => by linarith [(abs_le.mp (u v V t y a)).2])
  rw [h.2.2.1 _ _ _ b] at r
  rcases lt_or_gt_of_ne e with g|g
  · rw [abs_of_neg g] at l;linarith
  · rw [abs_of_pos g] at r;linarith

def framed (code : Mask → Bits) (A : ℝ) (μ : Measure Frame) :=
  IsProbabilityMeasure μ ∧
  (∀ f : Bits → ℝ, Continuous f →
    (∫ z, f z.1 ∂μ) = ∫ z, f z.2.1 ∂μ) ∧
  (∑' j, μ (stillGoing j)) ≤ ENNReal.ofReal (4*A) ∧
  (∀ᵐ z ∂μ, ∀ᶠ j in atTop, z ∉ stillGoing j) ∧
  (∀ f : Frame → ℝ, Continuous f → vanishes (observe (recordLap code) f) →
    (∫ z, f z ∂μ) = 0)

theorem stationaryLaw (h : obstruction A M) (code : Mask → Bits) :
    ∃ μ, framed code A μ := by
  obtain ⟨μ,p,r⟩ := compactLaw h (recordM code)
  have q : (∑' j, μ (stillGoing j)) ≤ ENNReal.ofReal (4*A) := by
    apply finiteTime
    intro m
    have eq : observe (recordLap code) (timeTest m) = price m := by
      funext v y
      simp only [observe,timeEq,price]
    rw [r _ (timeCont m),eq]
    exact h.2.2.2.2.2 m
  refine ⟨μ,p,?_,q,ae_eventually_notMem (ne_top_of_le_ne_top ENNReal.ofReal_ne_top q),?_⟩
  · intro f hf
    obtain ⟨B,b⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
    let F : TestFn := fun _ y => f (code y)
    have c : limited F B := fun v y => by
      rw [← Real.norm_eq_abs];exact b _ (mem_univ _)
    have e : observe (recordLap code) (fun z => f z.1) = F := by
      funext v y
      simp [observe,recordLap,F]
    rw [r (fun z => f z.1) (hf.comp continuous_fst),r (fun z => f z.2.1) (hf.comp continuous_snd.fst),e]
    exact (h.2.2.2.2.1 _ B c).symm
  · intro f hf z
    obtain ⟨_,b,_⟩ := observedBound hf (recordM code)
    rw [r _ hf]
    exact transferZero h b z

theorem failureLaw (bad : ¬fastTail) :
    ∃ A : ℝ, 0 < A ∧ ∀ code : Mask → Bits, ∃ μ, framed code A μ := by
  rw [stationaryCriterion] at bad
  push Not at bad
  obtain ⟨A,a,M,h⟩ := bad
  exact ⟨A,a,stationaryLaw h⟩

end
end TurmiteLean.Redraw.Probability.Rate

