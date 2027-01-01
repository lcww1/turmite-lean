import Bias.Draw
import Bias.Cut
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

theorem apart (z : Rotor) : nbr z ≠ (0,0) := by cases z <;>simp [nbr,neighborX]

def across (g : Tiles) := invert (nbr (other (g (0,0)))) g

theorem acrossMP (B : Balanced v) : MeasurePreserving across (plane v) (plane v) := by
  let A := {g : Tiles | g (0,0) = .right}
  let l := invert (nbr .left)
  let r := invert (nbr .right)
  have a : MeasurableSet A := (measurable_pi_apply _) (measurableSet_singleton _)
  have el := invertMP B (nbr .left)
  have er := invertMP B (nbr .right)
  have eq : across = A.piecewise l r := by
    funext g
    unfold across
    cases e : g (0,0) <;> simp [Set.piecewise,A,e,l,r,other]
  rw [eq]
  have m : Measurable (A.piecewise l r) := el.measurable.piecewise a er.measurable
  refine ⟨m,Measure.ext fun s ms => ?_⟩
  have split : A.piecewise l r ⁻¹' s = l ⁻¹' (s ∩ A) ∪ r ⁻¹' (s ∩ Aᶜ) := by
    ext g
    have x : l g ∈ A ↔ g ∈ A := by simp [A,l,invert,Ne.symm (apart .left)]
    have y : r g ∈ A ↔ g ∈ A := by simp [A,r,invert,Ne.symm (apart .right)]
    simp only [Set.mem_preimage,Set.mem_union,Set.mem_inter_iff,Set.mem_compl_iff,x,y]
    by_cases b : g ∈ A <;> simp [Set.piecewise,b]
  have dj : Disjoint (l ⁻¹' (s ∩ A)) (r ⁻¹' (s ∩ Aᶜ)) := by
    apply disjoint_left.mpr
    intro g h i
    have u : l g ∈ A := h.2
    have z : r g ∉ A := i.2
    simp [A,l,r,invert,Ne.symm (apart .left),Ne.symm (apart .right)] at u z
    exact z u
  rw [Measure.map_apply m ms,split,measure_union dj (er.measurable (ms.inter a.compl)),
    show plane v (l ⁻¹' (s ∩ A)) = _ from el.measure_preimage (ms.inter a).nullMeasurableSet,
    show plane v (r ⁻¹' (s ∩ Aᶜ)) = _ from er.measure_preimage (ms.inter a.compl).nullMeasurableSet,
    ← Set.sdiff_eq,measure_inter_add_sdiff _ a]

theorem pairIntegral {x} {f} (V : Both v) (a : f ∈ fits x)
    {T : Tiles → Tiles} (mp : MeasurePreserving T (plane v) (plane v))
    (u w : Mask → ℝ) (i : UnitF u) (j : UnitF w)
    (ineq : ∀ g, force x f g ∈ event x (draw x f g) →
      force x f (T g) ∈ event x (draw x f (T g)) →
      u (draw x f g) + u (draw x f (T g)) ≤ w (draw x f g) + w (draw x f (T g))) :
    P V u x ≤ P V w x := by
  obtain ⟨d,h⟩ := drawMP V a
  have e := d.comp mp
  have eq (g : Mask → ℝ) (b : UnitF g) :
      (∫ t, g (draw x f t) + g (draw x f (T t)) ∂plane v) = P V g x + P V g x := by
    have o (q : Tiles → Mask) (p : MeasurePreserving q (plane v) (trans V x)) :
        (∫ t, g (q t) ∂plane v) = P V g x := by
      rw [← integral_map p.measurable.aemeasurable (measurable_of_countable g).aestronglyMeasurable,
        p.map_eq]; rfl
    have l := d.integrable_comp_of_integrable (integr b)
    have r := e.integrable_comp_of_integrable (integr b)
    rw [integral_add (show Integrable (fun t => g (draw x f t)) (plane v) from l)
      (show Integrable (fun t => g (draw x f (T t))) (plane v) from r),
      o _ d, o (fun t => draw x f (T t)) e]
  have both (g : Mask → ℝ) (b : UnitF g) :
      Integrable (fun t => g (draw x f t) + g (draw x f (T t))) (plane v) :=
    (d.integrable_comp_of_integrable (integr b)).add (e.integrable_comp_of_integrable (integr b))
  have c := integral_mono_ae (both u i) (both w j) (by
    filter_upwards [h,mp.quasiMeasurePreserving.ae h] with g p q
    exact ineq _ p q)
  rw [eq u i,eq w j] at c
  linarith

end
end TurmiteLean.Redraw.Probability.Bias
