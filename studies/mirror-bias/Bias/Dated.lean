import Bias.Bridge
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology BigOperators
namespace TurmiteLean.Redraw.Probability.Bias
noncomputable section
open Classical
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
open TurmiteLean.EvenDilation TurmiteLean.Highways TurmiteLean.Redraw.Percolation Ports Home Escape HalfLap Locks
variable {v : Word}
open Paired
open scoped symmDiff

theorem decay (V : Both v) :
    Tendsto (fun n : ℕ => n * returns V n) atTop (𝓝 0) := by
  have s : Summable (fun i => (Home.law V (hereAt i ∅ ∅)).toReal) :=
    ENNReal.summable_toReal (show spent V ∅ ≠ ∞ from ((rootBudget V).trans_lt
      (ENNReal.inv_lt_top.mpr (positive_escape V))).ne)
  have f : Summable (returns V) := s.comp_injective
    (show Function.Injective (fun i : ℕ => i+i) from by intro i j h;dsimp at h;omega)
  have t := f.hasSum.tendsto_sum_nat
  have e := (t.sub (t.comp (Nat.tendsto_div_const_atTop (by decide : 2 ≠ (0:ℕ))))).const_mul 2
  rw [sub_self,mul_zero] at e
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds e
    (fun i => mul_nonneg (Nat.cast_nonneg i) ENNReal.toReal_nonneg) ?_
  intro n
  simp only [Function.comp_apply]
  rw [← Finset.sum_Ico_eq_sub _ (by omega : n/2 ≤ n)]
  have b := Finset.sum_le_sum (s:=Finset.Ico (n/2) n) (f:=fun _ => returns V n)
    (g:=returns V) (fun i hi => decreasing V (Finset.mem_Ico.mp hi).2.le)
  rw [Finset.sum_const,Nat.card_Ico,nsmul_eq_mul] at b
  have g : (n:ℝ) ≤ 2 * (↑(n-n/2 : ℕ) : ℝ) := by exact_mod_cast (show n ≤ 2*(n-n/2) by omega)
  linarith [mul_le_mul_of_nonneg_right g (show 0 ≤ returns V n from ENNReal.toReal_nonneg)]

theorem dateCS (V : Both v) (n h : ℕ) (D : Finset Cell) (s : Finset Mask)
    (hs : ∀ x ∈ s, x.image Prod.fst ⊆ D ∧ x.card ≤ h) :
    (∑ x ∈ s, (Home.law V (hereAt n ∅ x)).toReal)^2 ≤
      (bin D.card h : ℝ) * returns V n := by
  let a (x : Mask) := Real.sqrt (weight v x).toReal
  have r (x) : a x ^ 2 = (weight v x).toReal := Real.sq_sqrt ENNReal.toReal_nonneg
  have c := Finset.sum_mul_sq_le_sq_mul_sq s a (fun x => a x * back V n x)
  simp_rw [mul_pow,r,← mul_assoc,← _root_.sq,r] at c
  simp_rw [forward]
  refine c.trans (mul_le_mul ?_ ?_ (by positivity) (by positivity))
  · have t := ENNReal.toReal_mono (ENNReal.natCast_ne_top _) (sparseWeight v h D s hs)
    rwa [ENNReal.toReal_sum (fun i _ => (show weight v i ≠ ∞ from measure_ne_top _ _)),ENNReal.toReal_natCast] at t
  · simpa only [returns,_root_.sq,mul_assoc] using bridgeSum V n n s

theorem dateBound (V : Both v) (D : Finset Cell) (h n : ℕ) (bad : Set Home.Stream)
    (box : ∀ w ∉ bad, (Escape.state n ∅ w).image Prod.fst ⊆ D) :
    (Home.law V).real {w | (Escape.state n ∅ w).card ≤ h} ≤
      (Home.law V).real bad + Real.sqrt ((bin D.card h : ℝ) * returns V n) := by
  let s : Finset Mask := (D ×ˢ ({.left,.right} : Finset Rotor)).powerset.filter (fun x => x.card ≤ h)
  have hs : ∀ x ∈ s, x.image Prod.fst ⊆ D ∧ x.card ≤ h := by
    intro x hx
    obtain ⟨a,b⟩ := Finset.mem_filter.mp hx
    refine ⟨?_,b⟩
    intro i hi
    obtain ⟨y,u,rfl⟩ := Finset.mem_image.mp hi
    exact (Finset.mem_product.mp (Finset.mem_powerset.mp a u)).1
  have one : Home.law V {w | (Escape.state n ∅ w).card ≤ h} ≤
      Home.law V bad + ∑ x ∈ s, Home.law V (hereAt n ∅ x) := by
    refine le_trans (measure_mono ?_) ((measure_union_le bad _).trans
      (add_le_add le_rfl (measure_biUnion_finset_le s (fun x => hereAt n ∅ x))))
    intro w hw
    by_cases b : w ∈ bad
    · exact .inl b
    refine .inr (mem_iUnion₂.mpr ⟨Escape.state n ∅ w,Finset.mem_filter.mpr ⟨?_,hw⟩,rfl⟩)
    exact Finset.mem_powerset.mpr fun y hy => Finset.mem_product.mpr
      ⟨box w b (Finset.mem_image_of_mem _ hy),by cases y.2 <;> simp⟩
  have f : (∑ x ∈ s, Home.law V (hereAt n ∅ x)) ≠ ∞ :=
    ENNReal.sum_ne_top.mpr fun i _ => measure_ne_top _ _
  have t := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _,f⟩) one
  rw [ENNReal.toReal_add (measure_ne_top _ _) f,ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _)] at t
  exact t.trans (add_le_add le_rfl (Real.le_sqrt_of_sq_le (dateCS V n h D s hs)))

theorem dateLimit (V : Both v) (D : ℕ → Finset Cell) (h : ℕ → ℕ) (bad : ℕ → Set Home.Stream)
    (box : ∀ᶠ n in atTop, ∀ w ∉ bad n, (Escape.state n ∅ w).image Prod.fst ⊆ D n)
    (rare : Tendsto (fun n => (Home.law V).real (bad n)) atTop (𝓝 0))
    (small : ∀ᶠ n in atTop, bin (D n).card (h n) ≤ n) :
    Tendsto (fun n => (Home.law V).real {w | (Escape.state n ∅ w).card ≤ h n}) atTop (𝓝 0) := by
  have t := rare.add (decay V).sqrt
  rw [Real.sqrt_zero,add_zero] at t
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds t
    (Eventually.of_forall fun _ => measureReal_nonneg) ?_
  filter_upwards [box,small] with n b s
  exact (dateBound V _ _ n _ b).trans (add_le_add le_rfl (Real.sqrt_le_sqrt
    (mul_le_mul_of_nonneg_right (by exact_mod_cast s) ENNReal.toReal_nonneg)))

end
end TurmiteLean.Redraw.Probability.Bias
