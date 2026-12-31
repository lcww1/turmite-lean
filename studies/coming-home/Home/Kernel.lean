import Home.Arc

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal symmDiff
namespace TurmiteLean.Redraw.Probability.Home
open TurmiteLean.EvenDilation TurmiteLean.Highways TurmiteLean.Redraw.Percolation Ports
noncomputable section
open Classical

/-- Joint events on one fresh product field. A double read cancels. -/
def event (x y : Mask) : Set Tiles := fits x ∩ {f | Walk f home (x ∆ y)}

theorem change (x z : Mask) : x ∆ (x ∆ z) = z := by
  ext a
  simp only [Finset.mem_symmDiff]
  tauto

theorem matching {x y : Mask} {f : Tiles} (h : f ∈ event x y) : f ∈ fits y := by
  intro d hd
  by_cases hx : d ∈ x
  · exact h.1 d hx
  · exact Walk.agree h.2 d (Finset.mem_symmDiff.mpr (.inr ⟨hd,hx⟩))

theorem reverse_event (x y : Mask) : event x y = event y x := by
  ext f
  constructor
  · intro h
    exact ⟨matching h,by rw [symmDiff_comm];exact h.2⟩
  · intro h
    exact ⟨matching h,by rw [symmDiff_comm];exact h.2⟩

theorem disjoint_events (x : Mask) :
    Pairwise (Function.onFun Disjoint (event x)) := by
  intro y z h
  apply Set.disjoint_left.mpr
  intro f a b
  have e := Walk.unique a.2 b.2
  exact h ((change x y).symm.trans ((congrArg (fun t => x ∆ t) e).trans (change x z)))

theorem joint_total {v : Word} (V : Both v) (x : Mask) :
    ∑' y, plane v (event x y) = weight v x := by
  rw [← measure_iUnion (disjoint_events x) (fun y => (mfit x).inter (mWalk _))]
  apply measure_congr
  filter_upwards [closed_ae V] with f hf
  apply propext
  change f ∈ ⋃ y, event x y ↔ _
  rw [Set.mem_iUnion]
  constructor
  · rintro ⟨_,h⟩
    exact h.1
  · intro h
    obtain ⟨z,hz⟩ := hf
    exact ⟨x ∆ z,h,by rw [change]; exact hz⟩

/-- On zero-weight masks use an absorbing row. Such masks cannot be
reached from a positive-weight starting state. -/
def kernel (v : Word) (x y : Mask) : ℝ≥0∞ :=
  if weight v x = 0 then if x = y then 1 else 0
  else plane v (event x y) / weight v x

theorem rows {v : Word} (V : Both v) (x : Mask) : ∑' y, kernel v x y = 1 := by
  by_cases h : weight v x = 0
  · simp [kernel,h]
  simp only [kernel,ite_eq_right h,div_eq_mul_inv]
  rw [ENNReal.tsum_mul_right,joint_total V,ENNReal.mul_inv_cancel h (measure_ne_top _ _)]

theorem flux (v : Word) (x y : Mask) :
    weight v x * kernel v x y = plane v (event x y) := by
  unfold kernel
  split
  next h =>
    rw [h,zero_mul]
    have e : plane v (event x y) ≤ weight v x := measure_mono (fun _ a => a.1)
    exact (le_antisymm (e.trans h.le) bot_le).symm
  next h => exact ENNReal.mul_div_cancel h (measure_ne_top _ _)

theorem balance (v : Word) (x y : Mask) :
    weight v x * kernel v x y = weight v y * kernel v y x := by
  rw [flux,flux,reverse_event]

theorem invariant {v : Word} (V : Both v) (y : Mask) :
    ∑' x, weight v x * kernel v x y = weight v y := by
  simp_rw [balance v _ y]
  rw [ENNReal.tsum_mul_left,rows V,mul_one]

theorem possible {v : Word} (V : Both v) {f : Tiles} {x y : Mask}
    (a : f ∈ fits x) (w : Walk f home (x ∆ y)) : kernel v x y ≠ 0 := by
  obtain ⟨d,u,h⟩ := w.locality
  have i : fits (x ∪ d) ⊆ event x y := by
    intro g hg
    exact ⟨fun c hc => hg c (Finset.mem_union_left _ hc),
      h g (fun c hc => hg c (Finset.mem_union_right _ hc))⟩
  have b : f ∈ fits (x ∪ d) := by
    intro c hc
    rcases Finset.mem_union.mp hc with m|m
    · exact a c m
    · exact u c m
  have p : 0 < weight v x * kernel v x y := by
    rw [flux]; exact lt_of_lt_of_le (weight_pos V b) (measure_mono i)
  intro e
  rw [e,mul_zero] at p
  exact lt_irrefl _ p

end
end TurmiteLean.Redraw.Probability.Home
