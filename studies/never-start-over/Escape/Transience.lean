import Escape.EscapeBound
import Escape.Renewal
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal symmDiff
namespace TurmiteLean.Redraw.Probability.Escape
open TurmiteLean.EvenDilation TurmiteLean.Highways TurmiteLean.Redraw.Percolation Ports Home
noncomputable section
open Classical
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

variable {v : Word}

/-- A uniform-in-time lower bound survives passage to infinite time. -/
theorem escape (V : Both v) {B : ℕ} (big : 4 ≤ (B:ℝ)*q v ^ 12) :
    q v ^ (8*B+6)/128 ≤ (Home.law V never).toReal := by
  have h : Antitone fun n => {w | Home.visits n ∅ w = 0} := by
    intro n m nm w a
    exact Nat.eq_zero_of_le_zero ((visits_mono ∅ w nm).trans (le_of_eq a))
  rw [show never = ⋂ n, {w | Home.visits n ∅ w = 0} by ext; simp [never],
    h.measure_iInter (fun n => (count_meas n ∅ (fun i => i=0)).nullMeasurableSet)
      ⟨0,measure_ne_top _ _⟩,ENNReal.toReal_iInf (fun _ => measure_ne_top _ _)]
  exact le_ciInf fun n => by rw [survival V];exact escape_bound V big n

theorem positive_escape (V : Both v) : 0 < Home.law V never := by
  obtain ⟨B,b⟩ := branching V
  have l := q_pos V
  by_contra! a
  have e := escape V b
  rw [nonpos_iff_eq_zero.mp a, ENNReal.toReal_zero] at e
  exact (not_lt_of_ge e) (by positivity)

theorem return_lt (V : Both v) : Home.law V (reaches ∅ 1) < 1 := by
  by_contra! a
  have H := split_law V
  have h := le_antisymm prob_le_one a
  rw [← h] at H
  exact (positive_escape V).ne' ((ENNReal.add_right_inj (measure_ne_top _ _)).mp
    (H.trans (add_zero _).symm))

theorem return_lower (V : Both v) :
    (mass v {Rotor.right})^2 + (mass v {Rotor.left})^2 ≤ Home.law V (reaches ∅ 1) := by
  refine (first_reset_lower V).trans (measure_mono ?_)
  intro w h
  exact mem_iUnion.mpr ⟨2,le_of_eq h.2.symm⟩

theorem green (V : Both v) :
    ∑' k, Home.law V (reaches ∅ k) = (Home.law V never)⁻¹ := by
  have e : 1 - Home.law V (reaches ∅ 1) = Home.law V never := by
    conv_lhs => lhs;rw [← split_law V]
    exact ENNReal.add_sub_cancel_left (measure_ne_top _ _)
  rw [tsum_congr (reset_count V),ENNReal.tsum_geometric,e]

theorem finite_resets (V : Both v) :
    ∀ᵐ w ∂Home.law V, ∃ k, ∀ n, Home.visits n ∅ w ≤ k := by
  have s : ∑' k, Home.law V (reaches ∅ k) ≠ ∞ := by
    rw [green]
    exact ENNReal.inv_ne_top.mpr (positive_escape V).ne'
  filter_upwards [ae_eventually_notMem s] with w h
  obtain ⟨k,hk⟩ := h.exists
  exact ⟨k,fun n => le_of_lt (lt_of_not_ge fun t => hk (mem_iUnion.mpr ⟨n,t⟩))⟩

end
end TurmiteLean.Redraw.Probability.Escape
