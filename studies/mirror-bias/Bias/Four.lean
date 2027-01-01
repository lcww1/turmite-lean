import Bias.Excursions
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology BigOperators symmDiff
namespace TurmiteLean.Redraw.Probability.Bias
noncomputable section
open Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096
open TurmiteLean.EvenDilation TurmiteLean.Highways TurmiteLean.Redraw.Percolation Ports Home Escape HalfLap Locks Paired
variable {v : Word} {f : Tiles}


theorem outwardBearing {i : ℕ} {p : Position} (f : Tiles) (top : 0 ≤ p.1.2)
    (out : p.1 ∉ rect i) (g : lowGate i (gate p)) :
    let d := bearing (gate p) (gate (next f p)) - turnZ (f p.1)
    2 ≤ d ∧ d ≤ 6 := by
  have m : p.2 ≠ .south := by
    intro h
    simp [rect] at out
    simp [lowGate,gate,h] at g
    omega
  obtain ⟨⟨x,y⟩,s⟩ := p
  unfold next
  generalize f ((x,y),s).1 = z
  cases s <;> cases z <;> simp [bearing,gate,neighbour,Parity.turn,Parity.turnLeft,Parity.turnRight] at m ⊢ <;>
    ring_nf <;> decide

theorem inwardBearing {i : ℕ} {p : Position} (f : Tiles) (top : 0 ≤ p.1.2)
    (out : p.1 ∉ rect i) (g : lowGate i (gate (next f p))) :
    let d := (bearing (gate p) (gate (next f p))+4)%8 + turnZ (f p.1)
    2 ≤ d ∧ d ≤ 6 := by
  have m : Parity.turn (f p.1) p.2 ≠ .north := by
    intro h
    simp [rect] at out
    simp [lowGate,gate,next,h,neighbour] at g
    omega
  unfold next
  generalize f p.1 = z at m ⊢
  obtain ⟨⟨x,y⟩,s⟩ := p
  cases s <;> cases z <;> simp [bearing,gate,neighbour,Parity.turn,Parity.turnLeft,Parity.turnRight] at m ⊢ <;>
    ring_nf <;> decide

/-- A maximal exterior segment, including one ending on the mirror. -/
theorem fourTurns {n a b : ℕ} (h : Ended f n) (i : ℕ) (u : a ≤ b) (l : b < n)
    (x : lowGate i (points f a)) (y : lowGate i (points f (b+1)))
    (e : ∀ j, a ≤ j → j ≤ b → (path f j).1 ∉ rect i) :
    |∑ j ∈ Finset.Ico a (b+1), tickZ f j| ≤ 4 := by
  have high (j : ℕ) (t : a < j) (p : j ≤ b) : ¬lowGate i (points f j) := by
    cases j with
    | zero => omega
    | succ j =>
      exact highGate (p:=path f j) f (h.top _ (by omega)) (e _ (by omega) (by omega))
        (h.top (j+1) (by omega)) (e (j+1) (by omega) p)
  have d := endCorrection (simplePath h l) u
    (fun j t p => belowRay x (high j t p)) (fun j t p => belowRay y (high j t p))
  have s : 2 ≤ bearing (points f a) (points f (a+1)) - tickZ f a ∧
      bearing (points f a) (points f (a+1)) - tickZ f a ≤ 6 :=
    outwardBearing (p:=path f a) f (h.top a (by omega)) (e a le_rfl u) x
  have t : 2 ≤ (bearing (points f b) (points f (b+1))+4)%8 + tickZ f b ∧
      (bearing (points f b) (points f (b+1))+4)%8 + tickZ f b ≤ 6 :=
    inwardBearing (p:=path f b) f (h.top b l) (e b u le_rfl) y
  have v := turnsAlong f u
  rw [abs_le] at d ⊢
  omega
theorem excursionReal {n a b : ℕ} (h : Ended f n) (i : ℕ) (r : Rotor)
    (u : a < b) (l : b ≤ n) (x : lowGate i (points f a)) (y : lowGate i (points f b))
    (e : ∀ j, a ≤ j → j < b → (path f j).1 ∉ rect i) :
    |∑ j ∈ Finset.Ico a b, signed r (f (path f j).1)| ≤ 4 := by
  cases b with
  | zero => omega
  | succ b =>
    have t : |∑ j ∈ Finset.Ico a (b+1), (tickZ f j : ℝ)| ≤ 4 := by
      exact_mod_cast fourTurns h i (show a ≤ b by omega) (by omega : b < n) x y (fun j p q => e j p (by omega))
    cases r with
    | right =>
      have eq (j) : signed .right (f (path f j).1) = (tickZ f j : ℝ) := by
        unfold tickZ turnZ signed;split <;> norm_num
      simp_rw [eq];exact t
    | left =>
      have eq (j) : signed .left (f (path f j).1) = -(tickZ f j : ℝ) := by
        unfold tickZ turnZ signed
        cases f (path f j).1 <;> norm_num
      simp_rw [eq,Finset.sum_neg_distrib,abs_neg];exact t

end
end TurmiteLean.Redraw.Probability.Bias
