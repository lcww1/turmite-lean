import Rate.Bound
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped ENNReal Topology BigOperators symmDiff
namespace TurmiteLean.Redraw.Probability.Rate
noncomputable section
open Classical
open TurmiteLean.EvenDilation TurmiteLean.Highways TurmiteLean.Redraw.Percolation Ports Home Escape HalfLap Locks Paired Bias Phase
set_option maxHeartbeats 1200000
variable {v : Word} {x : Mask} {s A : ℝ} {n k : ℕ}

theorem advances (V : Both v) (k : ℕ) (hx : AnyKey v x) :
    ∀ᵐ w ∂weather v, elapsed k x w < elapsed (k+1) x w := by
  have p : MeasurePreserving (fun w : Weather => w 0) (weather v) (plane v) :=
    measurePreserving_eval_infinitePi (fun _ : ℕ => plane v) 0
  induction k generalizing x with
  | zero =>
    filter_upwards [p.quasiMeasurePreserving.ae (actualLap V hx).2] with w hw
    obtain ⟨j,u,_⟩ := Bias.finish hw.1.2
    have a : 0 < j := by
      by_contra! t
      have g := u.stop
      rw [Nat.eq_zero_of_le_zero t] at g
      exact (lt_irrefl (0:ℤ)) g
    simp only [elapsed,spanEq u,add_zero]
    omega
  | succ k ih =>
    have q := Bias.future (P := fun y w => elapsed k y w < elapsed (k+1) y w)
      v x (fun y hy => ih hy)
    filter_upwards [p.quasiMeasurePreserving.ae (actualLap V hx).2,q] with w hw e
    exact Nat.add_lt_add_left (e hw.2) _

theorem inverseClock {w : Weather} (h : StrictMono (fun k => elapsed k x w)) (k : ℕ) :
    homeCount x (elapsed k x w) w = k := by
  apply le_antisymm
  · exact h.le_iff_le.mp (Nat.findGreatest_spec (Nat.zero_le (elapsed k x w))
      (P := fun j => elapsed j x w ≤ elapsed k x w) (Nat.zero_le _))
  · exact Nat.le_findGreatest (h.id_le k) (le_refl _)

/-- Count all moves of completed short laps, plus only the used part
of the next lap when its full duration is short. -/
def shortMoves (B : ℕ) (x : Mask) (w : Weather) (t : ℕ) :=
  ∑ i ∈ Finset.range (homeCount x t w + 1),
    if elapsed (i+1) x w - elapsed i x w ≤ B then
      min t (elapsed (i+1) x w) - elapsed i x w else 0

theorem shortBudget (B x w t) :
    shortMoves B x w t ≤ B * (homeCount x t w + 1) := by
  unfold shortMoves
  refine (Finset.sum_le_card_nsmul _ _ B (fun i _ => ?_)).trans ?_
  · split <;> omega
  · simp [mul_comm]

theorem actualClock (V : Both v) (hx : accessible v x)
    (b : ∀ A : ℝ, 0 < A → ∃ n : ℕ, 0 < n ∧ block v A n) :
    ∀ᵐ w ∂weather v,
      Tendsto (fun t : ℕ => (homeCount x t w : ℝ)/t) atTop (𝓝 0) ∧
      Tendsto (fun k : ℕ => (elapsed k x w : ℝ)/k) atTop atTop ∧
      ∀ B, Tendsto (fun t : ℕ => (shortMoves B x w t : ℝ)/t) atTop (𝓝 0) := by
  have z := zeroRate (weather v) (homeCount x) (by
    intro r hr
    obtain ⟨n,hn,a⟩ := b _ (inv_pos.mpr hr)
    exact ⟨_,_,by positivity,fun t _ => clockTail V hn hr a hx t⟩)
  have m := hx (AnyKey v) ⟨(home_good v).1,_,blank⟩ (fun _ _ => nextKey)
  filter_upwards [z,ae_all_iff.mpr (fun k => advances V k m)] with w a h
  have u : StrictMono (fun k => elapsed k x w) := strictMono_nat_of_lt_succ h
  exact ⟨a,lapMean _ _ (inverseClock u) u.id_le a,fun B => shortShare _ _ B
    (shortBudget B x w) a⟩

end
end TurmiteLean.Redraw.Probability.Rate

