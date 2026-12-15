import TurmiteLean.Highways.SingleRight.FiniteProgress
import TurmiteLean.Highways.SingleRight.LowAfter30_63_35_44_36_47_64_60_56_15_29

/-!
# Combined classification after 16 new low-length proofs

The unrestricted equivalence is unconditional. The classification and
exception corollaries still require observations on the reduced list.
-/

namespace TurmiteLean.Highways.SingleRight.Blank.Finite.Low.After30_63_35_44_36_47_64_60_56_15_29

open Compression

theorem complete_iff :
    (∀ n, 7 ≤ n → HasPeriod (n-2) (predicted n)) ↔
    (∀ n ∈ pending, HasPeriod (n-2) (56*n-52)) :=
  Finite.finite_iff.trans reduced

theorem failure_location (n : Nat) (lo : 7 ≤ n) (fail : ¬ HasPeriod (n-2) (predicted n)) :
    n ∈ pending := by
  have h := Finite.failure_location n lo fail
  have p := ((remaining_spec n).mp (Finite.mem.mp h).1).2
  have eq : predicted n = 56*n-52 := by
    simp [Blank.pending] at p
    unfold predicted
    split
    · rename_i e; simp [e] at p
    · rfl
  have excluded (xs : List Nat) (done : ∀ i ∈ xs, HasPeriod (i-2) (56*i-52)) :
      n ∉ xs := fun hn => fail (eq.symm ▸ done n hn)
  have small : n ∈ pendingPilot :=
    List.mem_filter.mpr ⟨h, by simp [excluded _ pilot_proved]⟩
  exact List.mem_filter.mpr ⟨small, by simp [excluded _ proved]⟩

theorem verified (n : Nat) (lo : 7 ≤ n) (done : n ∉ pending) :
    HasPeriod (n-2) (predicted n) := by
  apply Classical.byContradiction
  exact fun fail => done (failure_location n lo fail)

def observations : Prop := ∀ r ∈ Ledger.readings, r.n ∈ pending → r.Recorded

theorem classification (observed : observations) (n : Nat) (lo : 7 ≤ n) :
    HasPeriod (n-2) (predicted n) := by
  by_cases a : n ∈ pending
  · have h : n ∈ outstanding := (List.mem_filter.mp (List.mem_filter.mp a).1).1
    have small := ((remaining_spec n).mp (Finite.mem.mp h).1).1.2
    apply single_row Ledger.checked n lo small
    intro r hr eq
    exact observed r hr (by rwa [eq])
  exact verified n lo a

theorem iff_exception (observed : observations) (n : Nat) (lo : 7 ≤ n) :
    ¬ StandardPath n ↔ n = 65 ∨ n = 143 ∨ n = 283 := by
  rw [standard_iff lo (classification observed n lo)]
  omega

end TurmiteLean.Highways.SingleRight.Blank.Finite.Low.After30_63_35_44_36_47_64_60_56_15_29
