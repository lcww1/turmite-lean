import Bias.Joint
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

def sideIn (z : Rotor) : Position := (nbr z, Parity.turn z .north)

theorem turnOut {z : Rotor} {f : Tiles} (a : f (0,0) = other z) :
    next f (flip home) = sideIn z := by
  cases z <;> simp [next,home,EvenDilation.flip,a,other,sideIn,nbr,neighborX,Side.opposite,
    Parity.turn,Parity.turnLeft,Parity.turnRight,neighbour]

theorem horizontal (z : Rotor) {p} (h : Proper p) (t : p.1 = nbr z) :
    p = sideIn z ∨ p = flip (sideIn z) := by
  obtain ⟨c,d⟩ := p
  change c = _ at t
  subst c
  cases z <;> cases d <;> simp_all [Proper,sideIn,nbr,neighborX,Parity.turn,
    Parity.turnLeft,Parity.turnRight,EvenDilation.flip,Side.opposite]

/-- The adverse turn at the other neighbour rules out an earlier read.
Compare only indices up to the return, never the final multiplicity. -/
theorem unread {r : Tiles} (C : Loop r) {z : Rotor} (h : r (0,0) = other z)
    (a : r (nbr z) = other z) {j : ℕ} (hj : j < period r / 2)
    (ret : follow r home j = flip home) (i : ℕ) (le : i ≤ j) :
    (follow r home i).1 ≠ nbr z := by
  intro t
  rcases horizontal z (proper_follow r _) t with left|right
  · have u : follow r home (j+1) = sideIn z := by rw [follow,ret,turnOut h]
    have := C.closed.distinct (by omega : i < period r) (by omega : j+1 < period r) (left.trans u.symm)
    omega
  · have low : (next r (flip (sideIn z))).1.2 < 0 := by
      simp only [next,EvenDilation.flip,sideIn,a]
      cases z <;> decide
    have lt : i < j := by
      by_contra! e
      rw [show i = j by omega,ret] at t
      cases z <;> simp [home,EvenDilation.flip,nbr,neighborX] at t
    have up := firstHalf C.closed C.sym (show i+1 < period r/2 by omega)
    rw [follow,right] at up
    omega

/-- Switching the unfavourable turn preserves the full prefix, makes
the opposite cell a single read, and keeps the home double. -/
theorem switchOther {r s : Tiles} (C : Loop r) (D : Loop s) {z}
    (h : r (0,0) = other z) (g : s (0,0) = other z)
    (a : r (nbr z) = other z) (b : s (nbr z) = z)
    (same : ∀ i : Cell, 0 ≤ i.2 → i ≠ nbr z → r i = s i)
    (twice : OnContour r (flip home)) :
    OnContour s (flip home) ∧ OnContour s (sideIn z) ∧ ¬ OnContour s (flip (sideIn z)) := by
  obtain ⟨j,t,e⟩ := C.closed.index twice
  have hj : j < period r/2 :=
    (upperIff C.closed C.sym t).mp (by rw [e];simp [home,EvenDilation.flip])
  have run (i) (hi : i ≤ j) : follow r home i = follow s home i := by
    induction i with
    | zero => rfl
    | succ i ih =>
      have d := same _ (firstHalf C.closed C.sym (show i < period r/2 by omega))
        (unread C h a hj e i (by omega))
      rw [follow,follow,← ih (by omega)]
      simp [next,d]
  have ret := (run j le_rfl).symm.trans e
  have f : follow s home (j+1) = sideIn z := by rw [follow,ret,turnOut g]
  refine ⟨⟨j,ret⟩,⟨_,f⟩,?_⟩
  have out : (follow s home (j+1+1)).1.2 < 0 := by
    rw [follow,f]
    simp only [next,sideIn,b]
    cases z <;> decide
  intro bad
  obtain ⟨i,u,v⟩ := D.closed.index bad
  have l := (upperIff D.closed D.sym u).mp (by rw [v];simp [EvenDilation.flip,sideIn,nbr])
  have w : period s/2 ≤ j+1+1 := by
    by_contra! n
    exact out.not_ge (firstHalf D.closed D.sym n)
  by_cases p : i = j+1
  · rw [p,f] at v
    cases z <;> cases v
  have m : i ≤ j := by omega
  exact unread C h a hj e i m (by rw [run i m,v];rfl)

end
end TurmiteLean.Redraw.Probability.Bias
