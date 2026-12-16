import TurmiteLean.Highways.SingleRight.ReuseProgress
import TurmiteLean.Highways.SingleRight.CombinedIndex
import TurmiteLean.Highways.SingleRight.Checked15
import TurmiteLean.Highways.SingleRight.Checked29
import TurmiteLean.Highways.SingleRight.Checked35
import TurmiteLean.Highways.SingleRight.Checked36
import TurmiteLean.Highways.SingleRight.Checked44
import TurmiteLean.Highways.SingleRight.Checked47
import TurmiteLean.Highways.SingleRight.Checked56
import TurmiteLean.Highways.SingleRight.Checked60
import TurmiteLean.Highways.SingleRight.Checked63
import TurmiteLean.Highways.SingleRight.Checked64

/-!
# Combined reduction for a blank start

Reuse the fast proofs at the six lengths covered by both branches. Supply the
other ten checked rolling histories. The equivalences do not assume any
recorded observations. In particular, the first-exception question has its
own reduction and does not depend on the other 540 outstanding lengths.
-/
namespace TurmiteLean.Highways.SingleRight.Blank.Combined

open Compression

theorem additional (n : Nat) (h : n ∈ batch) : HasPeriod (n-2) (56*n-52) := by
  simp only [batch,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_,_,Checked15.least⟩
  · exact ⟨_,_,Checked29.least⟩
  · exact ⟨_,_,Checked35.least⟩
  · exact ⟨_,_,Checked36.least⟩
  · exact ⟨_,_,Checked44.least⟩
  · exact ⟨_,_,Checked47.least⟩
  · exact ⟨_,_,Checked56.least⟩
  · exact ⟨_,_,Checked60.least⟩
  · exact ⟨_,_,Checked63.least⟩
  · exact ⟨_,_,Checked64.least⟩

theorem finite_iff :
    (∀ n, 7 ≤ n → HasPeriod (n-2) (predicted n)) ↔
    (∀ n ∈ outstanding, HasPeriod (n-2) (56*n-52)) := by
  rw [Reuse.finite_iff]
  constructor
  · exact fun h n hn => h n (mem.mp hn).1
  · intro h n hn
    by_cases b : n ∈ batch
    · exact additional n b
    exact h n (mem.mpr ⟨hn,b⟩)

theorem remaining_of_mem {n : Nat} (h : n ∈ outstanding) : n ∈ remaining :=
  (Finite.mem.mp (Reuse.mem.mp (mem.mp h).1).1).1

theorem failure_location (n : Nat) (lo : 7 ≤ n)
    (fail : ¬ HasPeriod (n-2) (predicted n)) : n ∈ outstanding := by
  have h := Reuse.failure_location n lo fail
  have p := ((remaining_spec n).mp (Finite.mem.mp (Reuse.mem.mp h).1).1).2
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
  · have small := ((remaining_spec n).mp (remaining_of_mem a)).1.2
    apply single_row Ledger.checked n lo small
    intro r hr eq
    exact observed r hr (by rwa [eq])
  exact verified n lo a

theorem iff_exception (observed : observations) (n : Nat) (lo : 7 ≤ n) :
    ¬ StandardPath n ↔ n = 65 ∨ n = 143 ∨ n = 283 := by
  rw [standard_iff lo (classification observed n lo)]
  omega

theorem not_standard65 : ¬ StandardPath 65 := by
  have done : 65 ∉ outstanding := by
    intro h
    have p := ((remaining_spec 65).mp (remaining_of_mem h)).2
    exact (by decide : pending 65 ≠ true) p
  rw [standard_iff (by decide) (verified 65 (by decide) done)]
  omega

theorem low_bounds {n : Nat} (h : n ∈ low) : 7 ≤ n ∧ n < 65 := by
  have a := low_mem.mp h
  exact ⟨((remaining_spec n).mp (remaining_of_mem a.1)).1.1,a.2⟩

theorem ordinary_of_lt {n : Nat} (hi : n < 65) : predicted n = 56*n-52 := by
  have ne : exceptional n = false := by simp [exceptional]; omega
  simp [predicted,ne]

theorem verified_low (n : Nat) (lo : 7 ≤ n) (hi : n < 65) (done : n ∉ low) :
    HasPeriod (n-2) (56*n-52) := by
  rw [← ordinary_of_lt hi]
  exact verified n lo fun h => done (low_mem.mpr ⟨h,hi⟩)

/-- The claim about translated paths alone does not assert minimality. -/
theorem first_iff :
    (¬ StandardPath 65 ∧ ∀ n, 7 ≤ n → n < 65 → StandardPath n) ↔
    (∀ n ∈ low, StandardPath n) := by
  constructor
  · exact fun h n hn => h.2 n (low_bounds hn).1 (low_bounds hn).2
  · intro h
    refine ⟨not_standard65,?_⟩
    intro n lo hi
    by_cases b : n ∈ low
    · exact h n b
    exact translates (verified_low n lo hi b)

/-- The stronger question asks for least periods throughout the initial interval. -/
theorem least_first_iff :
    (¬ StandardPath 65 ∧ ∀ n, 7 ≤ n → n < 65 → HasPeriod (n-2) (56*n-52)) ↔
    (∀ n ∈ low, HasPeriod (n-2) (56*n-52)) := by
  constructor
  · exact fun h n hn => h.2 n (low_bounds hn).1 (low_bounds hn).2
  · intro h
    refine ⟨not_standard65,?_⟩
    intro n lo hi
    by_cases b : n ∈ low
    · exact h n b
    exact verified_low n lo hi b

/-- Ledger observations restricted to this shorter list suffice. -/
theorem least_first (observed : lowObservations) :
    ¬ StandardPath 65 ∧ ∀ n, 7 ≤ n → n < 65 → HasPeriod (n-2) (56*n-52) := by
  apply least_first_iff.mpr
  intro n hn
  obtain ⟨lo,hi⟩ := low_bounds hn
  rw [← ordinary_of_lt hi]
  apply single_row Ledger.checked n lo (by omega)
  intro r hr eq
  exact observed r hr (by rwa [eq])

end TurmiteLean.Highways.SingleRight.Blank.Combined
