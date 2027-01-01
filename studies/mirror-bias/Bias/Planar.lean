import Bias.Segments
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology BigOperators symmDiff
namespace TurmiteLean.Redraw.Probability.Bias
noncomputable section
open Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096
open TurmiteLean.EvenDilation TurmiteLean.Highways TurmiteLean.Redraw.Percolation Ports Home Escape HalfLap Locks Paired
variable {v : Word} {f : Tiles}


def beyond (r : Rotor) (i : ℕ) (f : Tiles) :=
  ∑ j ∈ Finset.range (spanOf f), externalTurn r i f j

theorem lapBound {z} (h : Walk f home z) (r : Rotor) (i : ℕ) :
    |beyond r i f| ≤ 4 * loadAt (rim i) f := by
  have a : (path f 0).1 ∈ rect i := by simp [path,home,follow,rect];omega
  have p := suffixBound (validArc h).1 i r 0 (Nat.zero_le _) (lastGate (p:=path f 0) (.inl a))
  have b : extraRead i (spanOf f) f 0 = 0 := by simp [extraRead,ind,a]
  rw [b,add_zero,Nat.Ico_zero_eq_range] at p
  exact p

theorem lapDiff (f : Tiles) (r : Rotor) (i : ℕ) :
    beyond r i f - beyond r (i+1) f = rotation r (rim (i+1)) f := by
  unfold beyond rotation
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have m : rect i ⊆ rect (i+1) := by
    intro c
    simp only [rect,Finset.mem_product,Finset.mem_Icc];omega
  by_cases a : (path f j).1 ∈ rect i
  · simp [externalTurn,rim,a,m a]
  by_cases b : (path f j).1 ∈ rect (i+1) <;> simp [externalTurn,rim,a,b]

theorem summedTurns (V : Both v) (r : Rotor) (i n : ℕ) (x : Mask) (k : AnyKey v x) :
    ∀ᵐ w ∂weather v,
      |cumulative (beyond r i) n x w| ≤ 4 * cumulative (loadAt (rim i)) n x w ∧
      cumulative (beyond r i) n x w - cumulative (beyond r (i+1)) n x w =
        cumulative (rotation r (rim (i+1))) n x w := by
  induction n generalizing x with
  | zero => simp [cumulative]
  | succ n ih =>
    have mp : MeasurePreserving (fun w : Weather => w 0) (weather v) (plane v) :=
      measurePreserving_eval_infinitePi (fun _ : ℕ => plane v) 0
    filter_upwards [mp.quasiMeasurePreserving.ae (actualLap V k).2,
      future v x ih] with w u t
    obtain ⟨p,q⟩ := t u.2
    simp only [cumulative]
    constructor
    · rw [mul_add]
      exact (abs_add_le _ _).trans (add_le_add (lapBound u.1.2 r i) p)
    · rw [add_sub_add_comm,lapDiff,q]

/-- The planar input is a theorem for the actual redraw, including balance. -/
theorem planarTurning (V : Both v) (r : Rotor) : Turning v r := by
  intro K
  have k : AnyKey v ∅ := ⟨(home_good v).1,_,blank⟩
  filter_upwards [signedTurnIdentity V r K, ae_all_iff.mpr (fun i => summedTurns V r i K ∅ k)]
    with w e u
  refine ⟨fun i => cumulative (beyond r i) K ∅ w,fun i => ?_⟩
  have b : 0 ≤ pending (rim i) (stopMask K ∅ w) := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  refine ⟨(u i).1.trans ?_, (u i).2.trans (e _).1⟩
  have nn : 0 ≤ cumulative (loadAt (rim i)) K ∅ w := by
    suffices ∀ n x w, 0 ≤ cumulative (loadAt (rim i)) n x w from this K ∅ w
    intro n
    induction n with
    | zero => simp [cumulative]
    | succ m ih =>
      intro x w
      rw [cumulative]
      exact add_nonneg (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) (ih _ _)
  linarith only [nn,b,(e (rim i)).2]


/-- The ring estimate for biased words, without any geometric hypothesis. -/
theorem quietActual (V : Both v) {r l : Rotor} (ne : r ≠ l)
    (bias : chance v l < chance v r) :
    ∃ q h : ℕ, ∀ n : ℕ, 1 ≤ n →
      (weather v).real (crowded q h n) ≤ (2*q+1:ℝ)*(1/2:ℝ)^n :=
  quietRings ne bias (planarTurning V r)

/-- Only the exterior exploration estimate is still required. -/
theorem rangeFromExploration (V : Both v) {r l : Rotor} (ne : r ≠ l)
    (bias : chance v l < chance v r) (explore : Exploration v) :
    ∃ b a : ℕ, 0 < b ∧ 0 < a ∧ ∀ᵐ w ∂weather v, ∀ᶠ K : ℕ in atTop, ∀ x y,
      (inside (K.log2/(8*b)) x y → K.log2/(8*b)+1 ≤ countAt w K x y) ∧
      (0 < countAt w K x y → inside (a*(K.log2+1)) x y) :=
  rangeRedraw V ne bias (planarTurning V r) explore

end
end TurmiteLean.Redraw.Probability.Bias
