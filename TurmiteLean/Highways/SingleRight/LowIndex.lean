import TurmiteLean.Highways.SingleRight.BatchIndex

/-!
# Subtracting verified low-length cases

This independent arithmetic check never assigns an entrance to a ledger row.
Every deletion in the equivalence requires a proof of the least period.
-/

namespace TurmiteLean.Highways.SingleRight.Blank.Finite.Low

open Compression

def pilot : List Nat := [49,53,50,14,33]

def exclude (base certified : List Nat) := base.filter (fun n => !(certified.contains n))

def pendingPilot := exclude outstanding pilot

theorem remove_iff {base certified : List Nat}
    (prove : ∀ n ∈ certified, HasPeriod (n-2) (56*n-52)) :
    (∀ n ∈ base, HasPeriod (n-2) (56*n-52)) ↔
    (∀ n ∈ exclude base certified, HasPeriod (n-2) (56*n-52)) := by
  constructor
  · exact fun h n hn => h n (List.mem_filter.mp hn).1
  · intro h n hn
    by_cases hi : n ∈ certified
    · exact prove n hi
    exact h n (List.mem_filter.mpr ⟨hn, by simp [hi]⟩)

set_option maxRecDepth 30000
set_option maxHeartbeats 6000000

theorem pendingPilot_count :
    pendingPilot.length = 603 ∧ (pendingPilot.filter (· < 65)).length = 46 := by
  unfold pendingPilot exclude outstanding remaining
  rw [(lengths Ledger.checked).1]
  decide +kernel

theorem pendingPilot_nodup : pendingPilot.Nodup := by
  unfold pendingPilot exclude
  exact nodup.filter _

end TurmiteLean.Highways.SingleRight.Blank.Finite.Low
