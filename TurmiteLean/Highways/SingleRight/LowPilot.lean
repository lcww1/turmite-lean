import TurmiteLean.Highways.SingleRight.LowIndex
import TurmiteLean.Highways.SingleRight.Checked49
import TurmiteLean.Highways.SingleRight.Checked53
import TurmiteLean.Highways.SingleRight.Checked50
import TurmiteLean.Highways.SingleRight.Checked14
import TurmiteLean.Highways.SingleRight.Checked33

/-!
# The five low-length calibration cases

The equivalence starts at the existing outstanding list, so its proof can
be rebuilt without repeating the earlier large finite calculations. It
composes directly with the earlier Finite.finite_iff.
-/

namespace TurmiteLean.Highways.SingleRight.Blank.Finite.Low

open Compression

theorem pilot_proved (n : Nat) (h : n ∈ pilot) : HasPeriod (n-2) (56*n-52) := by
  simp only [pilot,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact ⟨_,_,Checked49.least⟩
  · exact ⟨_,_,Checked53.least⟩
  · exact ⟨_,_,Checked50.least⟩
  · exact ⟨_,_,Checked14.least⟩
  · exact ⟨_,_,Checked33.least⟩

theorem pilot_iff :
    (∀ n ∈ outstanding, HasPeriod (n-2) (56*n-52)) ↔
    (∀ n ∈ pendingPilot, HasPeriod (n-2) (56*n-52)) :=
  remove_iff pilot_proved

end TurmiteLean.Highways.SingleRight.Blank.Finite.Low
