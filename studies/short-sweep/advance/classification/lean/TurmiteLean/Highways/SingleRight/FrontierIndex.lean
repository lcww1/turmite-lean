import TurmiteLean.Highways.SingleRight.CombinedIndex

/-!
# Work list after 41 and 45

Keep the 574-case combined index available separately. Restriction to the
initial interval commutes with removal of the two new lengths.
-/
namespace TurmiteLean.Highways.SingleRight.Blank.Frontier

open Compression

def batch : List Nat := [41,45]

def outstanding := Combined.outstanding.filter fun n => !(batch.contains n)

def low := Combined.low.filter fun n => !(batch.contains n)

def observations : Prop := ∀ r ∈ Ledger.readings, r.n ∈ outstanding → r.Recorded

def lowObservations : Prop := ∀ r ∈ Ledger.readings, r.n ∈ low → r.Recorded

theorem mem {n : Nat} :
    n ∈ outstanding ↔ n ∈ Combined.outstanding ∧ n ∉ batch := by
  simp [outstanding]

theorem low_mem {n : Nat} :
    n ∈ low ↔ n ∈ outstanding ∧ n < 65 := by
  simp [low,Combined.low_mem,mem,and_assoc,and_comm,and_left_comm]

theorem nodup : outstanding.Nodup := Combined.nodup.filter _

theorem low_nodup : low.Nodup := Combined.low_nodup.filter _

theorem batch_spec : batch = Combined.low.filter batch.contains := by
  rw [Combined.low_spec]
  decide +kernel

theorem low_spec :
    low = [7,8,9,10,16,17,18,19,20,22,23,24,25,26,28,31,34,
           37,38,39,40,42,43,48,51,52,54,55,57,58,59,61] := by
  unfold low
  rw [Combined.low_spec]
  decide +kernel

theorem below65 : low.length = 32 := by rw [low_spec]; rfl

/-- Discharge a proved family from a universal claim on a list. -/
theorem restrict {all done : List Nat} {P : Nat → Prop} (ok : ∀ n ∈ done, P n) :
    (∀ n ∈ all, P n) ↔ (∀ n ∈ all.filter (fun n => !(done.contains n)), P n) := by
  constructor
  · exact fun h n hn => h n (List.mem_filter.mp hn).1
  · intro h n hn
    by_cases a : n ∈ done
    · exact ok n a
    apply h
    simp [hn,a]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
theorem count : outstanding.length = 572 := by
  unfold outstanding Combined.outstanding Reuse.outstanding Finite.outstanding remaining
  rw [(lengths Ledger.checked).1]
  decide +kernel

end TurmiteLean.Highways.SingleRight.Blank.Frontier
