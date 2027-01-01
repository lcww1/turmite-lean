import Bias.Laps
import Bias.Bet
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


theorem capitalMean {A : ℝ} (ha : 1 ≤ A) (rate : ∀ z, A^2*(1-chance v z/2) ≤ 1)
    {c d : Cell} (a : Adj c d) (n : ℕ) (x : Mask) :
    (∫ w, capital A c d n x w ∂weather v) ≤ 1 := by
  induction n generalizing x with
  | zero => simp [capital]
  | succ n ih =>
    let F := fun p : Tiles × Weather =>
      factor A c d x p.1 * capital A c d n (advance x p.1) p.2
    have m : Measurable (fun p : Mask × Weather => capital A c d n p.1 p.2) :=
      measurable_from_prod_countable_right (capitalM A c d n)
    have mf : Measurable F := ((factorM A c d x).comp measurable_fst).mul
      (m.comp (((advanceM x).comp measurable_fst).prodMk measurable_snd))
    have r := weatherSplit v
    have i : Integrable F ((plane v).prod (weather v)) :=
      (r.integrable_comp mf.aestronglyMeasurable).mp (capitalI ha c d (n+1) x)
    have e := integral_map r.measurable.aemeasurable
      (mf.aestronglyMeasurable (μ := (weather v).map (fun w : Weather => (w 0,rest w))))
    rw [r.map_eq,integral_prod _ i] at e
    change (∫ w : Weather, F (w 0,rest w) ∂weather v) ≤ 1
    rw [← e]
    refine (integral_mono i.integral_prod_left (factorInt ha c d x) ?_).trans (fairBet ha rate a x)
    intro g
    unfold F
    simp only [integral_const_mul]
    exact (mul_le_mul_of_nonneg_left (ih _) (factorB ha c d x g).1).trans (by simp)

theorem future {P : Mask → Weather → Prop} (v : Word) (x : Mask)
    (h : ∀ y, AnyKey v y → ∀ᵐ w ∂weather v, P y w) :
    ∀ᵐ w ∂weather v, AnyKey v (advance x (w 0)) → P (advance x (w 0)) (rest w) := by
  have m : MeasurePreserving rest (weather v) (weather v) :=
    ⟨Measurable.of_eval fun i => measurable_pi_apply (i+1),
      Measure.map_infinitePi_infinitePi_of_inj (P:=fun _ : ℕ => plane v)
        (f:=fun i => i+1) (by intro i j e;dsimp at e;omega)⟩
  have q (y) : ∀ᵐ w ∂weather v, AnyKey v y → P y (rest w) := by
    by_cases k : AnyKey v y
    · exact (m.quasiMeasurePreserving.ae (h y k)).mono fun _ e _ => e
    · exact Eventually.of_forall fun _ g => (k g).elim
  filter_upwards [ae_all_iff.mpr q] with w hw
  exact hw _

end
end TurmiteLean.Redraw.Probability.Bias
