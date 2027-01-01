import Phase.Scales
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology BigOperators symmDiff
namespace TurmiteLean.Redraw.Probability.Phase
noncomputable section
open Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096
open TurmiteLean.EvenDilation TurmiteLean.Highways TurmiteLean.Redraw.Percolation Ports Home Escape HalfLap Locks Paired Bias
variable {v : Word} {f : Tiles}
variable {p q r t a : ℝ} {E T A B S U Q : Patch} {s : Rotor} {x y z u w c e : Cell} {n k : ℕ}

/-- A depth-j tree with L leaves. Every branch still owes at least b
    levels with strictly more than m children. -/
def branching (m : ℕ) : ℕ → ℕ → ℕ → Prop
  | 0,b,L => b = 0 ∧ 1 ≤ L
  | j+1,b,L => ∃ d ≥ m, ∃ f : Fin d → ℕ,
      L = ∑ i, f i ∧ ∀ i, branching m j (if d = m then b else b-1) (f i)

theorem leafBound {m j b L : ℕ} (a : branching m j b L) :
    m^j * (m+1)^b ≤ L * m^b := by
  induction j generalizing b L with
  | zero =>
    simp only [branching] at a
    simpa [a.1] using a.2
  | succ j ih =>
    rw [branching] at a
    obtain ⟨d,h,f,rfl,g⟩ := a
    have agg (k : ℕ) (u : ∀ i, branching m j k (f i)) :
        d * (m^j * (m+1)^k) ≤ (∑ i, f i) * m^k := by
      simpa [Finset.sum_mul] using Finset.sum_le_sum
        (s:=Finset.univ) (fun i _ => ih (u i))
    by_cases e : d = m
    · subst d
      simpa [pow_succ,mul_assoc,mul_left_comm,mul_comm] using agg b (by simpa using g)
    cases b with
    | zero =>
      have r := agg 0 (by simpa [e] using g)
      simpa [pow_succ,mul_comm] using (Nat.mul_le_mul_right (m^j*(m+1)^0) h).trans r
    | succ b =>
      have r := agg b (by simpa [e] using g)
      have z := (Nat.mul_le_mul_right (m^j * (m+1)^b) (show m+1 ≤ d by omega)).trans r
      simpa only [pow_succ,mul_assoc,mul_left_comm,mul_comm] using Nat.mul_le_mul_right m z

end
end TurmiteLean.Redraw.Probability.Phase
