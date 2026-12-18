import TurmiteLean.Highways.SingleRight.FiniteProgress
import TurmiteLean.Highways.SingleRight.ReuseIndex
import TurmiteLean.Highways.SingleRight.Checked12
import TurmiteLean.Highways.SingleRight.Checked14
import TurmiteLean.Highways.SingleRight.Checked30
import TurmiteLean.Highways.SingleRight.Checked33
import TurmiteLean.Highways.SingleRight.Checked49
import TurmiteLean.Highways.SingleRight.Checked50
import TurmiteLean.Highways.SingleRight.Checked53
import TurmiteLean.Highways.SingleRight.Checked98
import TurmiteLean.Highways.SingleRight.Checked103
import TurmiteLean.Highways.SingleRight.Checked129
import TurmiteLean.Highways.SingleRight.Checked150
import TurmiteLean.Highways.SingleRight.Checked158
import TurmiteLean.Highways.SingleRight.Checked175
import TurmiteLean.Highways.SingleRight.Checked177
import TurmiteLean.Highways.SingleRight.Checked185
import TurmiteLean.Highways.SingleRight.Checked204
import TurmiteLean.Highways.SingleRight.Checked208
import TurmiteLean.Highways.SingleRight.Checked225
import TurmiteLean.Highways.SingleRight.Checked242
import TurmiteLean.Highways.SingleRight.Checked248
import TurmiteLean.Highways.SingleRight.Checked275
import TurmiteLean.Highways.SingleRight.Checked285
import TurmiteLean.Highways.SingleRight.Checked290
import TurmiteLean.Highways.SingleRight.Checked311

/-! Updated reduction after the first fast replay batch. No external
measurements are used to prove the batch or the equivalence. -/

namespace TurmiteLean.Highways.SingleRight.Blank.Reuse

open Compression

theorem additional (n : Nat) (h : n ∈ batch) : HasPeriod (n-2) (56*n-52) := by
  simp only [batch,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_,_,Checked12.least⟩
  · exact ⟨_,_,Checked14.least⟩
  · exact ⟨_,_,Checked30.least⟩
  · exact ⟨_,_,Checked33.least⟩
  · exact ⟨_,_,Checked49.least⟩
  · exact ⟨_,_,Checked50.least⟩
  · exact ⟨_,_,Checked53.least⟩
  · exact ⟨_,_,Checked98.least⟩
  · exact ⟨_,_,Checked103.least⟩
  · exact ⟨_,_,Checked129.least⟩
  · exact ⟨_,_,Checked150.least⟩
  · exact ⟨_,_,Checked158.least⟩
  · exact ⟨_,_,Checked175.least⟩
  · exact ⟨_,_,Checked177.least⟩
  · exact ⟨_,_,Checked185.least⟩
  · exact ⟨_,_,Checked204.least⟩
  · exact ⟨_,_,Checked208.least⟩
  · exact ⟨_,_,Checked225.least⟩
  · exact ⟨_,_,Checked242.least⟩
  · exact ⟨_,_,Checked248.least⟩
  · exact ⟨_,_,Checked275.least⟩
  · exact ⟨_,_,Checked285.least⟩
  · exact ⟨_,_,Checked290.least⟩
  · exact ⟨_,_,Checked311.least⟩

theorem finite_iff :
    (∀ n, 7 ≤ n → HasPeriod (n-2) (predicted n)) ↔
    (∀ n ∈ outstanding, HasPeriod (n-2) (56*n-52)) := by
  rw [Finite.finite_iff]
  constructor
  · exact fun h n hn => h n (mem.mp hn).1
  · intro h n hn
    by_cases b : n ∈ batch
    · exact additional n b
    exact h n (mem.mpr ⟨hn,b⟩)

theorem failure_location (n : Nat) (lo : 7 ≤ n)
    (fail : ¬ HasPeriod (n-2) (predicted n)) : n ∈ outstanding := by
  have h := Finite.failure_location n lo fail
  have p := ((remaining_spec n).mp (Finite.mem.mp h).1).2
  refine mem.mpr ⟨h,?_⟩
  intro b
  have eq : predicted n = 56*n-52 := by
    simp [pending] at p
    unfold predicted
    split
    · rename_i e; simp [e] at p
    · rfl
  apply fail
  rw [eq]
  exact additional n b

theorem verified (n : Nat) (lo : 7 ≤ n) (done : n ∉ outstanding) :
    HasPeriod (n-2) (predicted n) := by
  apply Classical.byContradiction
  exact fun fail => done (failure_location n lo fail)

theorem classification (observed : observations) (n : Nat) (lo : 7 ≤ n) :
    HasPeriod (n-2) (predicted n) := by
  by_cases a : n ∈ outstanding
  · have small := ((remaining_spec n).mp (Finite.mem.mp (mem.mp a).1).1).1.2
    apply single_row Ledger.checked n lo small
    intro r hr eq
    exact observed r hr (by rwa [eq])
  exact verified n lo a

theorem iff_exception (observed : observations) (n : Nat) (lo : 7 ≤ n) :
    ¬ StandardPath n ↔ n = 65 ∨ n = 143 ∨ n = 283 := by
  rw [standard_iff lo (classification observed n lo)]
  omega

end TurmiteLean.Highways.SingleRight.Blank.Reuse
