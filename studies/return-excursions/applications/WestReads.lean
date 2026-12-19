import Conclusion
import Results
namespace TurmiteLean.Highways.Excursions
open Memory GrowingStrips.West

theorem LLRRLRLL_reads :
    DeepRead word blank ∧ ¬BoundedMemory word blank ∧ Branches word blank := by
  have mh : Mixed word := by unfold Mixed word; decide
  have bad : ¬Highway word blank := by
    rw [←translatedTail_iff]
    have path : pos word blank = fun t => (orbit word t).cell := by
      funext t; simp only [pos,walk_blank]
    rw [path]
    exact from_blank
  exact ⟨deep_read mh (valid_blank word) paint_blank bad,
    fun h => bad (Highway.of_memory mh (valid_blank word) h),
    branches mh (valid_blank word) bad⟩

#print axioms LLRRLRLL_reads
end TurmiteLean.Highways.Excursions
