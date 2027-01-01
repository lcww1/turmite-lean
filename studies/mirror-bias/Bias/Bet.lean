import Bias.Gamble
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


theorem factorInt {A : ℝ} (ha : 1 ≤ A) (c d : Cell) (x : Mask) :
    Integrable (factor A c d x) (plane v) :=
  real_int (factorM A c d x) fun g =>
    (abs_of_nonneg (factorB ha c d x g).1).trans_le (factorB ha c d x g).2

theorem oneTile {A : ℝ} (ha : 1 ≤ A) (rate : ∀ z, A^2*(1-chance v z/2) ≤ 1)
    {c d : Cell} (a : Adj c d) (x : Mask) (f : Tiles) :
    (∫ g, factor A c d x (weave {c} (f,g)) ∂plane v) ≤ 1 := by
  let F := fun g => weave {c} (f,g)
  have m : Measurable F := (weave_mp v {c}).measurable.comp
    ((measurable_const (a:=f)).prodMk measurable_id)
  have i : Integrable (fun g => factor A c d x (F g)) (plane v) :=
    real_int ((factorM A c d x).comp m) fun g =>
      (abs_of_nonneg (factorB ha c d x (F g)).1).trans_le (factorB ha c d x (F g)).2
  have same (g t : Tiles) (b) (ne : b ≠ c) : board x (F g) b = board x (F t) b := by
    simp [board,F,force,weave,ne]
  by_cases p : ∃ g, Hit (board x (F g)) c ∧ ¬pinned c x
  swap
  · have eq (g : Tiles) : factor A c d x (weave {c} (f,g)) = 1 :=
      ite_eq_right (fun h => p ⟨g,h⟩)
    simp_rw [eq];simp
  obtain ⟨t,h,b⟩ := p
  obtain ⟨z,j⟩ := target h a
  let S := {g : Tiles | g c = z}
  have ms : MeasurableSet S := (measurable_pi_apply (X:=fun _ : Cell => Rotor) c) (measurableSet_singleton z)
  have pr : (plane v).real S = chance v z := by
    have q := measurePreserving_eval_infinitePi (fun _ : Cell => mass v) c
    exact congrArg ENNReal.toReal (q.measure_preimage (measurableSet_singleton z).nullMeasurableSet)
  have l := (integrable_const (μ:=plane v) (A^2/2)).indicator ms
  have y := integral_mono i ((integrable_const (A^2)).sub l) (by
    intro g
    obtain ⟨hit,good⟩ := j _ (same g t)
    change factor A c d x (F g) ≤ A^2 - S.indicator (fun _ => A^2/2) g
    by_cases gh : g ∈ S
    · have eq : board x (F g) c = z := by
        unfold pinned at b
        simpa [board,F,force,weave,b] using (show g c = z from gh)
      rw [indicator_of_mem gh,factor,ite_eq_left ⟨hit,b⟩,ite_eq_left (good eq)]
      linarith
    · rw [indicator_of_notMem gh,sub_zero]
      exact (factorB ha c d x (F g)).2)
  rw [integral_sub' (integrable_const _) l,integral_indicator_const _ ms,smul_eq_mul,pr] at y
  simp only [integral_const,probReal_univ,one_smul] at y
  exact y.trans (by linarith [rate z])

theorem fairBet {A : ℝ} (ha : 1 ≤ A) (rate : ∀ z, A^2*(1-chance v z/2) ≤ 1)
    {c d : Cell} (a : Adj c d) (x : Mask) :
    (∫ g, factor A c d x g ∂plane v) ≤ 1 := by
  have p := weave_mp v {c}
  have i := p.integrable_comp_of_integrable (factorInt ha c d x)
  have e := integral_map p.measurable.aemeasurable
    ((factorM A c d x).aestronglyMeasurable (μ := ((plane v).prod (plane v)).map (weave {c})))
  rw [p.map_eq] at e
  change Integrable (fun z => factor A c d x (weave {c} z)) ((plane v).prod (plane v)) at i
  rw [e,integral_prod _ i]
  exact (integral_mono i.integral_prod_left (integrable_const (1:ℝ))
    (oneTile ha rate a x)).trans (by simp)

end
end TurmiteLean.Redraw.Probability.Bias
