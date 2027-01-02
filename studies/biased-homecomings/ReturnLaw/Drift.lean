import ReturnLaw.Screening
import ReturnLaw.Balance
import Mathlib.Analysis.SpecialFunctions.Pow.Real
open Real Filter
open scoped Topology
namespace Biased
noncomputable section


/-- At time t, K is the number of finished laps, T their total
duration, M the fresh draws used in those laps and N the pending count.
Z is the sum of the M fresh signs. P is the signed pending sum. -/
theorem driftFromDraws {d : ℝ} (K : ℕ → ℕ) (D T M N Z P : ℕ → ℝ)
    (count : ∀ t, 4*M t = T t+2*N t)
    (turns : ∀ t, 2*D (K t) = 2*Z t - P t) (locks : ∀ t, |P t| ≤ N t)
    (small : Tendsto (fun t => N t/t) atTop (𝓝 0))
    (rest : Tendsto (fun t : ℕ => ((t:ℝ)-T t)/t) atTop (𝓝 0))
    (fresh : Tendsto (fun t => Z t/M t) atTop (𝓝 d)) :
    Tendsto (fun t : ℕ => D (K t)/t) atTop (𝓝 (d/4)) := by
  have draws : Tendsto (fun t => M t/t) atTop (𝓝 (1/4)) := by
    have h := ((tendsto_const_nhds (x:=(1:ℝ))).sub rest).add (small.const_mul 2)
    have v := h.div_const 4
    simp only [mul_zero, sub_zero, add_zero] at v
    refine v.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    have tp : (0:ℝ)<t := by exact_mod_cast ht
    change (1-((t:ℝ)-T t)/t+2*(N t/t))/4 = M t/t
    field_simp
    linarith [count t]
  have pend : Tendsto (fun t => P t/t) atTop (𝓝 0) := by
    have neg := small.neg
    rw [neg_zero] at neg
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' neg small
    · exact Eventually.of_forall fun t => by
        simp only [← neg_div]
        exact div_le_div_of_nonneg_right (abs_le.mp (locks t)).1 (by positivity)
    · exact Eventually.of_forall fun t =>
        div_le_div_of_nonneg_right (abs_le.mp (locks t)).2 (by positivity)
  have h := (fresh.mul draws).sub (pend.div_const 2)
  rw [show d*(1/4)-0/2=d/4 by ring] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0,draws.eventually
    (lt_mem_nhds (show (0:ℝ)<1/4 by norm_num))] with t ht pos
  have tp : (0:ℝ)<t := by exact_mod_cast ht
  have mp : 0<M t := by simpa using (lt_div_iff₀ tp).mp pos
  change Z t/M t*(M t/t)-P t/t/2 = D (K t)/t
  field_simp
  linarith [turns t]

/-- Fraction of physical moves spent in four-move laps, including
at most four moves in an unfinished lap. -/
theorem fourShare {K : ℕ → ℕ} {F B : ℕ → ℝ} {f r : ℝ}
    (freq : Tendsto (fun k => F k/k) atTop (𝓝 f))
    (grow : Tendsto K atTop atTop)
    (rate : Tendsto (fun t : ℕ => (K t:ℝ)/t) atTop (𝓝 r))
    (partialLap : ∀ t, 4*F (K t) ≤ B t ∧ B t ≤ 4*F (K t)+4) :
    Tendsto (fun t => B t/t) atTop (𝓝 (4*r*f)) := by
  have lo : Tendsto (fun t : ℕ => 4*F (K t)/t) atTop (𝓝 (4*r*f)) := by
    refine ((rate.const_mul 4).mul (freq.comp grow)).congr' ?_
    filter_upwards [grow.eventually (eventually_gt_atTop 0)] with t h
    have kp : (0:ℝ)<K t := by exact_mod_cast h
    change 4*((K t:ℝ)/t)*(F (K t)/K t) = 4*F (K t)/t
    field_simp
  have up := lo.add (tendsto_const_nhds (x:=(4:ℝ)) |>.div_atTop tendsto_natCast_atTop_atTop)
  rw [add_zero] at up
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lo up
  · exact Eventually.of_forall fun t =>
      div_le_div_of_nonneg_right (partialLap t).1 (by positivity)
  · exact Eventually.of_forall fun t => by
      rw [← add_div]
      exact div_le_div_of_nonneg_right (partialLap t).2 (by positivity)

theorem oneArmPower {d m C ε : ℝ} (hd : 0<d) (hm : 0<m) (hc : 0<C)
    (input : m ≤ C*d^((1:ℝ)/8-ε)) :
    (1/(4*C))*d^((7:ℝ)/8+ε) ≤ d/(4*m) := by
  apply powerTransfer hm input (by positivity)
  rw [show (1/(4*C))*d^((7:ℝ)/8+ε)*(4*(C*d^((1:ℝ)/8-ε))) =
    d^((7:ℝ)/8+ε)*d^((1:ℝ)/8-ε) by field_simp,
    ← Real.rpow_add hd, show (7:ℝ)/8+ε+(1/8-ε) = 1 by ring, Real.rpow_one]
end
end Biased
