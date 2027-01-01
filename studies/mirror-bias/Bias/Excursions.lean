import Bias.Gates
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology BigOperators symmDiff
namespace TurmiteLean.Redraw.Probability.Bias
noncomputable section
open Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096
open TurmiteLean.EvenDilation TurmiteLean.Highways TurmiteLean.Redraw.Percolation Ports Home Escape HalfLap Locks Paired
variable {v : Word} {f : Tiles}


def lowGate (i : ℕ) (q : Cell) := q.2 ≤ 0 ∨
  (-2*(i:ℤ) ≤ q.1 ∧ q.1 ≤ 2*(i:ℤ)+4 ∧ q.2 ≤ 2*(i:ℤ)+2)

theorem belowRay {i : ℕ} {p q} (l : lowGate i p) (h : ¬lowGate i q) : aboveCut p q := by
  unfold lowGate at *
  unfold aboveCut
  omega

theorem lastGate {i : ℕ} {p : Position} (h : p.1 ∈ rect i ∨ p.1.2 < 0) :
    lowGate i (gate p) := by
  obtain ⟨⟨x,y⟩,s⟩ := p
  cases s <;> simp [rect,gate,lowGate] at * <;> omega

theorem outGate {i : ℕ} {p : Position} (f : Tiles) (h : p.1 ∈ rect i) :
    lowGate i (gate (next f p)) := by
  unfold next
  generalize Parity.turn (f p.1) p.2 = z
  cases z <;> simp [neighbour,gate,lowGate,rect] at * <;> omega

theorem highGate {i : ℕ} {p : Position} (f : Tiles) (a : 0 ≤ p.1.2) (h : p.1 ∉ rect i)
    (b : 0 ≤ (next f p).1.2) (k : (next f p).1 ∉ rect i) :
    ¬ lowGate i (gate (next f p)) := by
  unfold next at *
  generalize Parity.turn (f p.1) p.2 = z at *
  cases z <;> simp [neighbour,gate,lowGate,rect] at * <;> omega

end
end TurmiteLean.Redraw.Probability.Bias
