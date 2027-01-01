import Bias.Swap
import Bias.Bonus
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

theorem rescue (V : Both v) (B : Balanced v) {x y t} {r s : Tiles} {z}
    (k : Locks.Good v x) (h : (0,0) ∉ x.image Prod.fst) (a : r ∈ event x y) (b : s ∈ event x t)
    (i : r (0,0) = other z) (j : s (0,0) = other z)
    (agree : ∀ c, c ≠ nbr z → r c = s c)
    (flipAt : (nbr z) ∉ x.image Prod.fst → s (nbr z) = other (r (nbr z)))
    (low : bonus V y < free y / 4) : 1/2 ≤ bonus V t := by
  have hy : (0,0) ∉ y.image Prod.fst := by
    intro e
    rw [free,ite_eq_left e] at low
    linarith [(bonus01 V y).1]
  have bad : r (nbr z) = other z := by
    by_contra ne
    have eq : r (nbr z) = z := by
      generalize r (nbr z) = w at *
      cases w <;> cases z <;> first | rfl | exact (ne rfl).elim
    rw [free,ite_eq_right hy] at low
    have q := downCost V B (matching a) eq hy
    split at q <;> linarith
  have g : s (nbr z) = z := by
    rw [flipAt, bad]
    · cases z <;> rfl
    intro m
    obtain ⟨d,hd,e⟩ := Finset.mem_image.mp m
    have c := chooseExit k (z:=z) (fun _ a => (h (Finset.mem_image_of_mem _ a)).elim)
      a.1 d hd (.inr e)
    have l := a.1 d hd
    rw [e,bad,c] at l
    cases z <;> contradiction
  obtain ⟨d,u⟩ := adverse k h a b i j bad g agree hy
  simpa only [ite_eq_left u] using downCost V B (matching b) g d

theorem extra (V : Both v) (B : Balanced v) {x} (k : Locks.Good v x)
    (h : (0,0) ∉ x.image Prod.fst) :
    P V free x / 4 ≤ P V (bonus V) x := by
  obtain ⟨f,a⟩ := nonempty_of_measure_ne_zero k.1
  have i : UnitF (fun y => free y / 4) := fun y =>
    ⟨div_nonneg (free01 y).1 (by norm_num),by linarith [(free01 y).2]⟩
  rw [P,← integral_div]
  refine pairIntegral V a (acrossMP B) _ _ i (bonus01 V) ?_
  intro g A D
  let z := other (g (0,0))
  have e : g (0,0) = other z := by unfold z;cases g (0,0) <;>rfl
  have r : force x f g (0,0) = other z := by simpa [force,weave,h] using e
  have s : force x f (across g) (0,0) = other z := by
    rw [show across g = invert (nbr z) g from rfl]
    simpa [force,weave,h,invert,Ne.symm (apart z)] using e
  have m (c) (hc : c ≠ nbr z) : force x f g c = force x f (across g) c := by
    rw [show across g = invert (nbr z) g from rfl]
    simp [force,weave,invert,hc]
  have u (hc : nbr z ∉ x.image Prod.fst) :
      force x f (across g) (nbr z) = other (force x f g (nbr z)) := by
    rw [show across g = invert (nbr z) g from rfl]
    simp [force,weave,invert,hc]
  have l := rescue V B k h A D r s m u
  have q := rescue V B k h D A s r (fun c p => (m c p).symm) (by
    intro hc;rw [u hc];cases force x f g (nbr z) <;>rfl)
  have t (y w : Mask) (a : bonus V y < free y/4 → 1/2 ≤ bonus V w)
      (b : bonus V w < free w/4 → 1/2 ≤ bonus V y) :
      free y/4 + free w/4 ≤ bonus V y + bonus V w := by
    by_cases d : bonus V y < free y/4
    · linarith [a d,(free01 y).2,(free01 w).2,(bonus01 V y).1]
    by_cases c : bonus V w < free w/4
    · linarith [b c,(free01 y).2,(free01 w).2,(bonus01 V w).1]
    linarith
  exact t _ _ l q

end
end TurmiteLean.Redraw.Probability.Bias
