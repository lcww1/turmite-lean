import Bias.Confinement
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology BigOperators symmDiff
namespace TurmiteLean.Redraw.Probability.Bias
noncomputable section
open Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096
open TurmiteLean.EvenDilation TurmiteLean.Highways TurmiteLean.Redraw.Percolation Ports Home Escape HalfLap Locks Paired
variable {v : Word} {f : Tiles}

/-- Octants, clockwise from south. Valid only on nonzero chords. -/
def sector (x y : ℤ) : ℤ :=
  if x < 0 then (if y < 0 then 1 else if y = 0 then 2 else 3)
  else if x = 0 then (if y < 0 then 0 else 4)
  else if y > 0 then 5 else if y = 0 then 6 else 7

def bend (a b : ℤ) := (b-a+4)%8-4

theorem sectorBounds (x y : ℤ) : 0 ≤ sector x y ∧ sector x y ≤ 7 ∧
    (sector x y = 0 ↔ x = 0 ∧ y < 0) ∧
    (sector x y = 4 ↔ x = 0 ∧ 0 ≤ y) := by
  unfold sector
  split_ifs <;> omega

theorem closeSector {x y u w : ℤ} (p : x ≠ 0 ∨ y ≠ 0) (q : u ≠ 0 ∨ w ≠ 0)
    (k : (x+y)%2 = 0) (a : u=x+1 ∨ u=x-1) (b : w=y+1 ∨ w=y-1) :
    -1 ≤ bend (sector x y) (sector u w) ∧ bend (sector x y) (sector u w) ≤ 1 := by
  unfold bend sector
  split_ifs <;> omega

theorem flatSquare {a b c d : ℤ}
    (u : -1 ≤ bend a b ∧ bend a b ≤ 1)
    (v : -1 ≤ bend b d ∧ bend b d ≤ 1)
    (w : -1 ≤ bend a c ∧ bend a c ≤ 1)
    (x : -1 ≤ bend c d ∧ bend c d ≤ 1) :
    bend a b + bend b d = bend a c + bend c d := by
  unfold bend at *
  omega

def bearing (p q : Cell) := sector (q.1-p.1) (q.2-p.2)
def diagonal (p q : Cell) := (q.1=p.1+1 ∨ q.1=p.1-1) ∧ (q.2=p.2+1 ∨ q.2=p.2-1)
def aboveCut (p q : Cell) := q.1=p.1 → p.2 < q.2

theorem clearCut {p q} (u : aboveCut p q) : 1 ≤ bearing p q ∧ bearing p q ≤ 7 ∧
    1 ≤ (bearing q p+4)%8 ∧ (bearing q p+4)%8 ≤ 7 := by
  unfold aboveCut at u
  unfold bearing
  have a := sectorBounds (q.1-p.1) (q.2-p.2)
  have b := sectorBounds (p.1-q.1) (p.2-q.2)
  omega

end
end TurmiteLean.Redraw.Probability.Bias
