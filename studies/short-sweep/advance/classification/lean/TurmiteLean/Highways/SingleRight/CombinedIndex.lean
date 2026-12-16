import TurmiteLean.Highways.SingleRight.ReuseIndex

/-!
# Single-right lengths left after both replay batches

Keep the earlier work lists stable. Of the 16 low-length proofs, six already
appear in the 24-length fast replay batch. Only the other ten are new here.
This module checks the lists without importing the long orbit calculations.
-/
namespace TurmiteLean.Highways.SingleRight.Blank.Combined

open Compression

def batch : List Nat := [15,29,35,36,44,47,56,60,63,64]

def outstanding := Reuse.outstanding.filter fun n => !(batch.contains n)

def low := outstanding.filter (· < 65)

def observations : Prop := ∀ r ∈ Ledger.readings, r.n ∈ outstanding → r.Recorded

def lowObservations : Prop := ∀ r ∈ Ledger.readings, r.n ∈ low → r.Recorded

theorem mem {n : Nat} :
    n ∈ outstanding ↔ n ∈ Reuse.outstanding ∧ n ∉ batch := by
  simp [outstanding]

theorem low_mem {n : Nat} :
    n ∈ low ↔ n ∈ outstanding ∧ n < 65 := by
  simp [low]

theorem nodup : outstanding.Nodup := Reuse.nodup.filter _

theorem low_nodup : low.Nodup := nodup.filter _

set_option maxRecDepth 60000
set_option maxHeartbeats 30000000

theorem count : outstanding.length = 574 := by
  unfold outstanding Reuse.outstanding Finite.outstanding remaining
  rw [(lengths Ledger.checked).1]
  decide +kernel

theorem batch_spec : batch = Reuse.outstanding.filter batch.contains := by
  unfold Reuse.outstanding Finite.outstanding remaining
  rw [(lengths Ledger.checked).1]
  decide +kernel

theorem low_spec :
    low = [7,8,9,10,16,17,18,19,20,22,23,24,25,26,28,31,34,
           37,38,39,40,41,42,43,45,48,51,52,54,55,57,58,59,61] := by
  unfold low outstanding Reuse.outstanding Finite.outstanding remaining
  rw [(lengths Ledger.checked).1]
  decide +kernel

theorem below65 : low.length = 34 := by rw [low_spec]; rfl

end TurmiteLean.Highways.SingleRight.Blank.Combined
