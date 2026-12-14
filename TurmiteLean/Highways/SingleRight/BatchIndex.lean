import TurmiteLean.Highways.SingleRight.Pending

/-! A versioned work list. The original list of 653 lengths stays
unchanged, so replay receipts and the prefix survey have a stable input. -/

namespace TurmiteLean.Highways.SingleRight.Blank.Finite

open Compression

def singles : List Nat := [11,21,27,32,46,62,71,116,117,118,131,135,137,138,151,164,181,190,191,196,222]
def inBlock (n : Nat) : Bool :=
  (293 ≤ n && n ≤ 294) ||
  (492 ≤ n && n ≤ 493) ||
  (494 ≤ n && n ≤ 496) ||
  (507 ≤ n && n ≤ 508) ||
  (533 ≤ n && n ≤ 535) ||
  (558 ≤ n && n ≤ 562) ||
  (574 ≤ n && n ≤ 580)

def selected (n : Nat) := singles.contains n || inBlock n
def outstanding := remaining.filter (fun n => !(selected n))
def observations : Prop :=
  ∀ r ∈ Ledger.readings, r.n ∈ outstanding → r.Recorded

theorem mem {n : Nat} : n ∈ outstanding ↔ n ∈ remaining ∧ selected n = false := by
  simp only [outstanding,List.mem_filter,Bool.not_eq_true']

set_option maxRecDepth 30000
set_option maxHeartbeats 6000000

theorem count : outstanding.length = 608 := by
  unfold outstanding remaining
  rw [(lengths Ledger.checked).1]
  decide +kernel

theorem below65 : (outstanding.filter (· < 65)).length = 51 := by
  unfold outstanding remaining
  rw [(lengths Ledger.checked).1]
  decide +kernel

theorem nodup : outstanding.Nodup := by
  unfold outstanding remaining
  rw [(lengths Ledger.checked).1]
  exact ((List.nodup_range' _).filter _).filter _

end TurmiteLean.Highways.SingleRight.Blank.Finite
