import Bias.Borders
import Bias.Balances
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology BigOperators symmDiff
namespace TurmiteLean.Redraw.Probability.Bias
noncomputable section
open Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096
open TurmiteLean.EvenDilation TurmiteLean.Highways TurmiteLean.Redraw.Percolation Ports Home Escape HalfLap Locks Paired
variable {v : Word} {f : Tiles}

/-- Midpoint of the incoming side in doubled corner coordinates. -/
def gate (p : Position) : Cell :=
  match p.2 with
  | .north => (2*p.1.1+1,2*p.1.2)
  | .east => (2*p.1.1,2*p.1.2+1)
  | .south => (2*p.1.1+1,2*p.1.2+2)
  | .west => (2*p.1.1+2,2*p.1.2+1)

abbrev points (f : Tiles) (j : ℕ) := gate (path f j)

theorem gateUnique {p q : Position} (h : Proper p) (k : Proper q) (e : gate p = gate q) :
    p = q := by
  obtain ⟨⟨x,y⟩,s⟩ := p
  obtain ⟨⟨a,b⟩,t⟩ := q
  cases s <;> cases t <;> simp [Proper,gate] at * <;> omega

theorem gateStep (p : Position) (f : Tiles) : diagonal (gate p) (gate (next f p)) := by
  obtain ⟨⟨x,y⟩,s⟩ := p
  cases s <;> cases e : f (x,y) <;>
    simp [gate,next,diagonal,e,neighbour,Parity.turn,Parity.turnLeft,Parity.turnRight] <;> omega

theorem gateOdd (p : Position) : ((gate p).1+(gate p).2)%2 = 1 := by
  cases p with
  | mk c s => cases s <;> simp [gate] <;> omega

theorem simplePath {n a b} (h : Ended f n) (t : b < n) : Simple (points f) a b where
  diff i j _ l u e := different h l (by omega : j ≤ n)
    (gateUnique (proper_follow f i) (proper_follow f j) e)
  step i _ _ := gateStep (path f i) f
  odd i _ _ := gateOdd _

def turnZ (z : Rotor) : ℤ := if z = .right then 1 else -1
def tickZ (f : Tiles) (i : ℕ) := turnZ (f (path f i).1)

theorem gateBend (p : Position) (f : Tiles) :
    bend (bearing (gate p) (gate (next f p))) (bearing (gate p) (gate (next f (next f p)))) +
    bend (bearing (gate p) (gate (next f (next f p))))
      (bearing (gate (next f p)) (gate (next f (next f p)))) =
    turnZ (f p.1) + turnZ (f (next f p).1) := by
  unfold next
  generalize f (neighbour p.1 (Parity.turn (f p.1) p.2)) = z
  generalize f p.1 = w
  obtain ⟨⟨x,y⟩,s⟩ := p
  cases s <;> cases w <;> cases z <;>
    simp [bearing,gate,neighbour,Parity.turn,Parity.turnLeft,Parity.turnRight] <;>
    ring_nf <;> decide

theorem turnsAlong (f : Tiles) {a b : ℕ} (u : a ≤ b) :
    2 * (∑ j ∈ Finset.Ico a (b+1), tickZ f j) =
      (∑ j ∈ Finset.Ico a b, (row (points f) j j + col (points f) j (j+1))) +
        tickZ f a + tickZ f b := by
  induction b, u using Nat.le_induction with
  | base => simp;ring
  | succ b h ih =>
    have e : row (points f) b b + col (points f) b (b+1) = tickZ f b + tickZ f (b+1) :=
      gateBend (path f b) f
    rw [Finset.sum_Ico_succ_top (show a ≤ b+1 by omega),
      Finset.sum_Ico_succ_top h (fun j => row (points f) j j + col (points f) j (j+1))]
    omega

end
end TurmiteLean.Redraw.Probability.Bias
