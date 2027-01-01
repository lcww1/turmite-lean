import Bias.Ledger
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology BigOperators symmDiff
namespace TurmiteLean.Redraw.Probability.Bias
noncomputable section
open Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096
open TurmiteLean.EvenDilation TurmiteLean.Highways TurmiteLean.Redraw.Percolation Ports Home Escape HalfLap Locks Paired
variable {v : Word} {f : Tiles}

def cumulative (F : Tiles → ℝ) : ℕ → Mask → Weather → ℝ
  | 0,_,_ => 0
  | n+1,x,w => F (board x (w 0)) + cumulative F n (advance x (w 0)) (rest w)

def pending (S : Finset Cell) (x : Mask) := ∑ c ∈ S, (ind (pinned c x) : ℝ)

theorem telescoping (V : Both v) (r : Rotor) (S : Finset Cell) (n : ℕ)
    (x : Mask) (k : AnyKey v x) :
    ∀ᵐ w ∂weather v,
      cumulative (rotation r S) n x w + leftOver r S (stopMask n x w) =
        paidTurns r S n x w + leftOver r S x ∧
      cumulative (loadAt S) n x w + pending S (stopMask n x w) =
        volume S n x w + pending S x := by
  induction n generalizing x with
  | zero => simp [cumulative,stopMask,paidTurns,volume]
  | succ n ih =>
    have mp : MeasurePreserving (fun w : Weather => w 0) (weather v) (plane v) :=
      measurePreserving_eval_infinitePi (fun _ : ℕ => plane v) 0
    filter_upwards [mp.quasiMeasurePreserving.ae (actualLap V k).2,
      future v x ih] with w u t
    obtain ⟨p,q⟩ := t u.2
    obtain ⟨a,b⟩ := arcLedger k u.1 r S
    simp only [cumulative,stopMask,paidTurns,volume]
    unfold pending at q ⊢
    constructor
    · linarith only [p,a]
    · linarith only [q,b]

/-- Actual signed and unsigned reads through K laps, including second reads. -/
theorem signedTurnIdentity (V : Both v) (r : Rotor) (K : ℕ) :
    ∀ᵐ w ∂weather v, ∀ S : Finset Cell,
      cumulative (rotation r S) K ∅ w = ringTurn r S K w ∧
      cumulative (loadAt S) K ∅ w + pending S (stopMask K ∅ w) = volume S K ∅ w := by
  apply ae_all_iff.mpr
  intro S
  have k : AnyKey v ∅ := ⟨(home_good v).1,_,blank⟩
  filter_upwards [telescoping V r S K ∅ k] with w t
  have a : leftOver r S ∅ = 0 := by simp [leftOver,pinned]
  have b : pending S ∅ = 0 := by simp [pending,pinned,ind]
  rw [a,b,add_zero,add_zero] at t
  exact ⟨eq_sub_of_add_eq t.1,t.2⟩

end
end TurmiteLean.Redraw.Probability.Bias
