import TurmiteLean.Highways.SingleRight.BatchShort
import TurmiteLean.Highways.SingleRight.Three
import TurmiteLean.Highways.SingleRight.NecessarySplit
import TurmiteLean.Highways.SingleRight.Block293
import TurmiteLean.Highways.SingleRight.Block507
import TurmiteLean.Highways.SingleRight.Block533
import TurmiteLean.Highways.SingleRight.Block558
import TurmiteLean.Highways.SingleRight.Block574

/-!
# Updated classification boundary

The original 653-length reduction is preserved. We prove 45 additional
ordinary lengths from blank, using both scalar and interval certificates.
The only observations used below concern the smaller outstanding list.
-/

namespace TurmiteLean.Highways.SingleRight.Blank.Finite

open Compression

theorem interval (n : Nat) (h : inBlock n = true) : HasPeriod (n-2) (56*n-52) := by
  simp only [inBlock,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
  rcases h with ((((((⟨l,u⟩ | ⟨l,u⟩) | ⟨l,u⟩) | ⟨l,u⟩) | ⟨l,u⟩) | ⟨l,u⟩) | ⟨l,u⟩)
  · exact range293 n l u
  · exact range492 n l u
  · exact range494 n l u
  · exact range507 n l u
  · exact range533 n l u
  · exact range558 n l u
  · exact range574 n l u

theorem additional (n : Nat) (h : selected n = true) :
    HasPeriod (n-2) (56*n-52) := by
  simp only [selected,Bool.or_eq_true,List.contains_iff_mem] at h
  exact h.elim (individual n) (interval n)

/-- The complete two-formula law is now equivalent to the ordinary
formula restricted to the 608 outstanding lengths. -/
theorem finite_iff :
    (∀ n, 7 ≤ n → HasPeriod (n-2) (predicted n)) ↔
    (∀ n ∈ outstanding, HasPeriod (n-2) (56*n-52)) := by
  rw [Blank.finite_iff]
  constructor
  · intro h n hn
    exact h n (mem.mp hn).1
  · intro h n hn
    cases e : selected n with
    | false => exact h n (mem.mpr ⟨hn,e⟩)
    | true => exact additional n e

theorem failure_location (n : Nat) (lo : 7 ≤ n) (fail : ¬ HasPeriod (n-2) (predicted n)) :
    n ∈ outstanding := by
  have h := Blank.failure_location n lo fail
  have p := ((remaining_spec n).mp h).2
  have eq : predicted n = 56*n-52 := by
    simp [pending] at p
    unfold predicted
    split
    · rename_i e; simp [e] at p
    · rfl
  refine mem.mpr ⟨h,?_⟩
  cases e : selected n with
  | false => rfl
  | true => exact False.elim (fail (eq.symm ▸ additional n e))

theorem verified (n : Nat) (lo : 7 ≤ n) (done : n ∉ outstanding) :
    HasPeriod (n-2) (predicted n) := by
  apply Classical.byContradiction
  exact fun fail => done (failure_location n lo fail)

/-- Conditional only on the finite physical observations at the remaining
lengths. These observations say nothing about the subsequent trajectory. -/
theorem classification (observed : observations) (n : Nat) (lo : 7 ≤ n) :
    HasPeriod (n-2) (predicted n) := by
  by_cases a : n ∈ outstanding
  · have small := ((remaining_spec n).mp (mem.mp a).1).1.2
    apply single_row Ledger.checked n lo small
    intro r hr eq
    exact observed r hr (by rwa [eq])
  exact verified n lo a

theorem iff_exception (observed : observations) (n : Nat) (lo : 7 ≤ n) :
    ¬ StandardPath n ↔ n = 65 ∨ n = 143 ∨ n = 283 := by
  rw [standard_iff lo (classification observed n lo)]
  omega

end TurmiteLean.Highways.SingleRight.Blank.Finite
