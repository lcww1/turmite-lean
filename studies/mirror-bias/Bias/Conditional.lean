import Bias.Footprint
import Bias.Cluster
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology BigOperators symmDiff
namespace TurmiteLean.Redraw.Probability.Bias
noncomputable section
open Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096
open TurmiteLean.EvenDilation TurmiteLean.Highways TurmiteLean.Redraw.Percolation Ports Home Escape HalfLap Locks Paired
variable {v : Word} {f : Tiles}

variable {s : Rotor} {i : ℕ} {x : Mask} {A : Finset Cell} {L M : ℝ}

def afterOne (s : Rotor) (i : ℕ) (L M : ℝ) (x : Mask) (A : Finset Cell) (g : Tiles) :=
  ENNReal.ofReal (worth L (addArc s A (board x g)) / M ^ ind (leaves i (board x g)))

theorem afterOneM (s i L M x A) : Measurable (afterOne s i L M x A) :=
  (((measurable_of_countable (worth L)).comp (updateM s A x)).div
    ((measurable_of_countable (fun j : ℕ => M ^ j)).comp (departM i x))).ennreal_ofReal

theorem fixedInterior (h : Stored s i x A) (l : 1 < L) (m : 1 ≤ M)
    (c : Susceptible v s L M) (u : Tiles)
    (p : ∀ᵐ g ∂plane v, ∃ y, graft i x u g ∈ event x y) :
    (∫⁻ g, afterOne s i L M x A (weave (rect i) (g,u)) ∂plane v) ≤
      ENNReal.ofReal (worth L A) := by
  by_cases t : leaves i (board x u)
  · let B := fun g => addArc s A (graft i x u g)
    have b := freshMean l m c A B (p.mono fun g e => freshCover h u g e.choose_spec.1)
    have a : 0 < M := by linarith
    have eq (g : Tiles) : afterOne s i L M x A (weave (rect i) (g,u)) =
        ENNReal.ofReal M⁻¹ * ENNReal.ofReal (worth L (B g)) := by
      change ENNReal.ofReal (worth L (B g) / M ^ ind (leaves i (graft i x u g))) = _
      rw [ind_true ((graftInside _ _ _ _).mpr t),pow_one,div_eq_inv_mul,
        ENNReal.ofReal_mul (inv_nonneg.mpr a.le)]
    simp_rw [eq]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (mul_le_mul_right b _).trans ?_
    rw [← ENNReal.ofReal_mul (inv_nonneg.mpr a.le),inv_mul_cancel_left₀ a.ne']
  · have eq : ∀ᵐ g ∂plane v, afterOne s i L M x A (weave (rect i) (g,u)) =
        ENNReal.ofReal (worth L A) := by
      filter_upwards [p] with g d
      have n : ¬leaves i (graft i x u g) := mt (graftInside _ _ _ _).mp t
      change ENNReal.ofReal (worth L (addArc s A (graft i x u g)) /
        M ^ ind (leaves i (graft i x u g))) = _
      rw [stayHome h d.choose_spec.2 n,ind_false n,pow_zero,div_one]
    rw [lintegral_congr_ae eq]
    simp

theorem oneLapCost (V : Both v) (k : AnyKey v x) (h : Stored s i x A)
    (l : 1 < L) (m : 1 ≤ M) (c : Susceptible v s L M) :
    (∫⁻ g, afterOne s i L M x A g ∂plane v) ≤ ENNReal.ofReal (worth L A) := by
  let U : Tiles × Tiles → Tiles := weave (rect i) ∘ Prod.swap
  have w : MeasurePreserving U ((plane v).prod (plane v)) (plane v) :=
    (weave_mp v (rect i)).comp Measure.measurePreserving_swap
  have p : ∀ᵐ z ∂(plane v).prod (plane v), ∃ y, board x (U z) ∈ event x y :=
    (w.quasiMeasurePreserving.ae (actualLap V k).2).mono fun z e => ⟨_,e.1⟩
  have a := afterOneM s i L M x A
  rw [← w.lintegral_comp a,lintegral_prod (fun z => afterOne s i L M x A (U z)) (a.comp w.measurable).aemeasurable]
  have b := Measure.ae_ae_of_ae_prod p
  refine le_trans (lintegral_mono_ae (g:=fun _ => ENNReal.ofReal (worth L A)) ?_) (by simp)
  filter_upwards [b] with u d
  exact fixedInterior h l m c u d

end
end TurmiteLean.Redraw.Probability.Bias
