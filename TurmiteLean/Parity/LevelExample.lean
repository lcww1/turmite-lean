import TurmiteLean.Parity.LevelRecovery

/-! The zero column in the observed gap at opening area 204.
The match counts are input. The kernel checks the recurrence, the first
spurious payment and the least sufficient cap on this sequence. -/
namespace TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges.Origin.Distance.Peak.ReturnBias.Record.Level.Example

private def replay (d : Nat) : List (Nat × Nat) → List Contest
  | [] => []
  | (p,q)::rest =>
    let x : Contest := ⟨p,q,d⟩
    x :: replay x.next rest

private theorem valid (d : Nat) (xs : List (Nat × Nat)) : linked d (replay d xs) := by
  induction xs generalizing d with
  | nil => trivial
  | cons x xs ih => exact ⟨rfl,ih _⟩

-- The gap has 20 returns. Retain all 21 pieces, including empty ones.
def column : List Contest :=
  replay 0 ((List.range 21).map fun i =>
    (if i ∈ [5,11,14,17] then 1 else 0, if i ∈ [3,7,10,15,19] then 1 else 0))

theorem first_false :
    onLevel (records column) = 0 ∧ capped 1 0 column = 1 ∧
    capped 1 0 (column.take 14) = 0 ∧ capped 1 0 (column.take 15) = 1 ∧
    debt 0 (column.take 14).reverse = 1 ∧ stored 0 1 (column.take 14).reverse = 0 ∧
    least 0 [] column = 2 := by
  decide +kernel

theorem threshold (c : Nat) :
    capped c 0 column = onLevel (records column) ↔ 2 ≤ c := by
  have ok : linked 0 column := valid _ _
  rw [exact_threshold 0 c column ok, first_false.2.2.2.2.2.2]

end TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges.Origin.Distance.Peak.ReturnBias.Record.Level.Example
