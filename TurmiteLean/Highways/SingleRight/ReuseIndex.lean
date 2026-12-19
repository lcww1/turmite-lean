import TurmiteLean.Highways.SingleRight.BatchIndex

/-! Keep the input to the post-divergence survey frozen. The new list
filters that input by exactly the lengths in the fast replay batch. -/

namespace TurmiteLean.Highways.SingleRight.Blank.Reuse

open Compression

def batch : List Nat := [12,14,30,33,49,50,53,98,103,129,150,158,175,177,185,204,208,225,242,248,275,285,290,311]

def outstanding := Finite.outstanding.filter fun n => !(batch.contains n)

def observations : Prop := ∀ r ∈ Ledger.readings, r.n ∈ outstanding → r.Recorded

theorem mem {n : Nat} :
    n ∈ outstanding ↔ n ∈ Finite.outstanding ∧ n ∉ batch := by
  simp [outstanding]

set_option maxRecDepth 40000
set_option maxHeartbeats 10000000

theorem count : outstanding.length = 584 := by
  unfold outstanding Finite.outstanding remaining
  rw [(lengths Ledger.checked).1]
  decide +kernel

theorem below65 : (outstanding.filter (· < 65)).length = 44 := by
  unfold outstanding Finite.outstanding remaining
  rw [(lengths Ledger.checked).1]
  decide +kernel

theorem nodup : outstanding.Nodup := Finite.nodup.filter _

theorem batch_spec : batch = Finite.outstanding.filter batch.contains := by
  unfold Finite.outstanding remaining
  rw [(lengths Ledger.checked).1]
  decide +kernel

end TurmiteLean.Highways.SingleRight.Blank.Reuse
