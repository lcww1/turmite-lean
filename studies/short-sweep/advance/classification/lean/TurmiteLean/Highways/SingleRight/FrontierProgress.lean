import TurmiteLean.Highways.SingleRight.CombinedProgress
import TurmiteLean.Highways.SingleRight.FrontierIndex
import TurmiteLean.Highways.SingleRight.Checked41
import TurmiteLean.Highways.SingleRight.Checked45

/-!
# The first-exception question after the 41 and 45 replays

Apply the same list restriction separately to the full two-formula law,
the first failure of the usual translated path, and the stronger initial
least-period claim. Only the last two need to look exclusively below 65.
-/
namespace TurmiteLean.Highways.SingleRight.Blank.Frontier

open Compression

theorem additional (n : Nat) (h : n ∈ batch) : HasPeriod (n-2) (56*n-52) := by
  simp only [batch,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl
  · exact ⟨_,_,Checked41.least⟩
  · exact ⟨_,_,Checked45.least⟩

theorem finite_iff :
    (∀ n, 7 ≤ n → HasPeriod (n-2) (predicted n)) ↔
    (∀ n ∈ outstanding, HasPeriod (n-2) (56*n-52)) :=
  Combined.finite_iff.trans (restrict (all := Combined.outstanding) additional)

theorem first_iff :
    (¬ StandardPath 65 ∧ ∀ n, 7 ≤ n → n < 65 → StandardPath n) ↔
    (∀ n ∈ low, StandardPath n) :=
  Combined.first_iff.trans (restrict (all := Combined.low) (done := batch)
    (P := StandardPath) fun n h => translates (additional n h))

theorem least_first_iff :
    (¬ StandardPath 65 ∧ ∀ n, 7 ≤ n → n < 65 → HasPeriod (n-2) (56*n-52)) ↔
    (∀ n ∈ low, HasPeriod (n-2) (56*n-52)) :=
  Combined.least_first_iff.trans (restrict (all := Combined.low) additional)

theorem failure_location (n : Nat) (lo : 7 ≤ n)
    (fail : ¬ HasPeriod (n-2) (predicted n)) : n ∈ outstanding := by
  refine mem.mpr ⟨Combined.failure_location n lo fail,?_⟩
  intro b
  have small : n ∈ Combined.low := by
    rw [batch_spec] at b
    exact (List.mem_filter.mp b).1
  rw [Combined.ordinary_of_lt (Combined.low_bounds small).2] at fail
  exact fail (additional n b)

theorem verified (n : Nat) (lo : 7 ≤ n) (done : n ∉ outstanding) :
    HasPeriod (n-2) (predicted n) := by
  apply Classical.byContradiction
  exact fun fail => done (failure_location n lo fail)

theorem classification (observed : observations) (n : Nat) (lo : 7 ≤ n) :
    HasPeriod (n-2) (predicted n) := by
  by_cases a : n ∈ outstanding
  · have small := ((remaining_spec n).mp (Combined.remaining_of_mem (mem.mp a).1)).1.2
    apply single_row Ledger.checked n lo small
    intro r hr eq
    exact observed r hr (by rwa [eq])
  exact verified n lo a

theorem iff_exception (observed : observations) (n : Nat) (lo : 7 ≤ n) :
    ¬ StandardPath n ↔ n = 65 ∨ n = 143 ∨ n = 283 := by
  rw [standard_iff lo (classification observed n lo)]
  omega

theorem least_first (observed : lowObservations) :
    ¬ StandardPath 65 ∧ ∀ n, 7 ≤ n → n < 65 → HasPeriod (n-2) (56*n-52) := by
  apply least_first_iff.mpr
  intro n hn
  obtain ⟨lo,hi⟩ := Combined.low_bounds (List.mem_filter.mp hn).1
  rw [← Combined.ordinary_of_lt hi]
  apply single_row Ledger.checked n lo (by omega)
  intro r hr eq
  exact observed r hr (by rwa [eq])

end TurmiteLean.Highways.SingleRight.Blank.Frontier
