import Bias.Four
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology BigOperators symmDiff
namespace TurmiteLean.Redraw.Probability.Bias
noncomputable section
open Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096
open TurmiteLean.EvenDilation TurmiteLean.Highways TurmiteLean.Redraw.Percolation Ports Home Escape HalfLap Locks Paired
variable {v : Word} {f : Tiles}

/-- The four cells of a two-by-two square turn left. All others turn right. -/
def witnessBoard (c : Cell) : Rotor :=
  if (c.1 = 0 ∨ c.1 = 1) ∧ (c.2 = 0 ∨ c.2 = 1) then .left else .right

theorem witnessEnds : Ended witnessBoard 10 ∧ path witnessBoard 10 = ((1,-1),.south) := by
  refine ⟨⟨?_,by decide⟩,by decide⟩
  intro j h
  interval_cases j <;> decide

/-- The reads numbered 1 through 8 form one maximal exterior excursion.
Read 0 and read 9 are the two cells of the radius-zero box. -/
theorem fourAttained :
    Ended witnessBoard 10 ∧ (path witnessBoard 0).1 ∈ rect 0 ∧
    (path witnessBoard 9).1 ∈ rect 0 ∧
    (∀ j : ℕ, 1 ≤ j → j < 9 → (path witnessBoard j).1 ∉ rect 0) ∧
    (∑ j ∈ Finset.Ico 1 9, tickZ witnessBoard j) = 4 := by
  refine ⟨witnessEnds.1,?_,?_,?_,?_⟩
  · rw [inBox];unfold inside;decide
  · rw [inBox];unfold inside;decide
  · intro j l u
    rw [inBox];unfold inside
    interval_cases j <;> decide
  · have a : Finset.Ico 1 9 = ({1,2,3,4,5,6,7,8} : Finset ℕ) := by
      ext i
      simp
      omega
    rw [a]
    simp only [Finset.sum_insert (by decide : (1:ℕ) ∉ ({2,3,4,5,6,7,8} : Finset ℕ))]
    norm_num [Finset.sum_insert]
    decide

end
end TurmiteLean.Redraw.Probability.Bias
