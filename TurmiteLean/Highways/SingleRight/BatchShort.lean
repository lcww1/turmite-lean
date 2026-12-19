import TurmiteLean.Highways.SingleRight.BatchIndex
import TurmiteLean.Highways.SingleRight.Checked11
import TurmiteLean.Highways.SingleRight.Checked21
import TurmiteLean.Highways.SingleRight.Checked27
import TurmiteLean.Highways.SingleRight.Checked32
import TurmiteLean.Highways.SingleRight.Checked46
import TurmiteLean.Highways.SingleRight.Checked62
import TurmiteLean.Highways.SingleRight.Checked71
import TurmiteLean.Highways.SingleRight.Checked116
import TurmiteLean.Highways.SingleRight.Checked117
import TurmiteLean.Highways.SingleRight.Checked118
import TurmiteLean.Highways.SingleRight.Checked131
import TurmiteLean.Highways.SingleRight.Checked135
import TurmiteLean.Highways.SingleRight.Checked137
import TurmiteLean.Highways.SingleRight.Checked138
import TurmiteLean.Highways.SingleRight.Checked151
import TurmiteLean.Highways.SingleRight.Checked164
import TurmiteLean.Highways.SingleRight.Checked181
import TurmiteLean.Highways.SingleRight.Checked190
import TurmiteLean.Highways.SingleRight.Checked191
import TurmiteLean.Highways.SingleRight.Checked196
import TurmiteLean.Highways.SingleRight.Checked222

/-! The 21 shortest remaining ledger rows by completed right count.
Each theorem records a literal pose, a clock, and a least translation period. -/

namespace TurmiteLean.Highways.SingleRight.Blank.Finite

open Compression

theorem individual (n : Nat) (h : n ∈ singles) :
    HasPeriod (n-2) (56*n-52) := by
  simp only [singles,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_,_,Checked11.least⟩
  · exact ⟨_,_,Checked21.least⟩
  · exact ⟨_,_,Checked27.least⟩
  · exact ⟨_,_,Checked32.least⟩
  · exact ⟨_,_,Checked46.least⟩
  · exact ⟨_,_,Checked62.least⟩
  · exact ⟨_,_,Checked71.least⟩
  · exact ⟨_,_,Checked116.least⟩
  · exact ⟨_,_,Checked117.least⟩
  · exact ⟨_,_,Checked118.least⟩
  · exact ⟨_,_,Checked131.least⟩
  · exact ⟨_,_,Checked135.least⟩
  · exact ⟨_,_,Checked137.least⟩
  · exact ⟨_,_,Checked138.least⟩
  · exact ⟨_,_,Checked151.least⟩
  · exact ⟨_,_,Checked164.least⟩
  · exact ⟨_,_,Checked181.least⟩
  · exact ⟨_,_,Checked190.least⟩
  · exact ⟨_,_,Checked191.least⟩
  · exact ⟨_,_,Checked196.least⟩
  · exact ⟨_,_,Checked222.least⟩

end TurmiteLean.Highways.SingleRight.Blank.Finite
