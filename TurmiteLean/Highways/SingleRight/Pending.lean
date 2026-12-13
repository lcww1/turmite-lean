import TurmiteLean.Highways.SingleRight.ClassificationCore

/-! The finite work list can be checked without loading any transient proofs. -/

namespace TurmiteLean.Highways.SingleRight.Blank

open Compression

def pending (n : Nat) : Bool :=
  !(exceptional n || n == 13 || n == 76 || n == 107 || n == 108 || (250 ≤ n && n ≤ 272))

def OrdinaryObservations : Prop :=
  ∀ r ∈ Ledger.readings, pending r.n = true → r.Recorded

/-- The lengths of the required observations, in ledger order. -/
def remaining : List Nat := (Ledger.readings.map Compression.Reading.n).filter pending

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
theorem remaining_count : remaining.length = 653 := by
  unfold remaining
  rw [(lengths Ledger.checked).1]
  decide +kernel

end TurmiteLean.Highways.SingleRight.Blank
