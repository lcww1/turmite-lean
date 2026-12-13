import Lean.Elab.Term
import TurmiteLean.Parity.OutwardLimit

/-! The physical replay is external. Kernel evaluation checks the arithmetic
on each recorded return gap, including the short ones. -/
namespace TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges.Origin.Distance.Excursion.Witness

-- Opening area, touched sites, outward overflows, sites used at most 32
-- times, and one plus the least retreat (0 encodes insufficient supply).
private abbrev Sample := Nat × Nat × Nat × Nat × Nat

open Lean Elab Term in
elab "outwardRows% " file:term : term => do
  let t ← elabTermEnsuringType file (mkConst ``String)
  let .lit (.strVal s) ← Meta.whnf t | throwError "expected CSV data"
  let head :: rows := s.trimAsciiEnd.toString.splitOn "\n" | throwError "empty census"
  unless head == "area,sites,O,sites32,retreat32" do throwError "bad headings"
  let mut last := 0
  let mut chunks : List (List Sample) := []
  let mut block := []
  let mut n := 0
  for row in rows do
    let parts := row.splitOn ","
    let some [m,s,o,k] := (parts.take 4).mapM String.toNat? | throwError "bad row"
    let some d := parts[4]?.bind String.toInt? | throwError "bad retreat"
    unless parts.length == 5 && last < m && -1 ≤ d do throwError "bad data at {m}"
    last := m
    block := (m,s,o,k,(d+1).toNat) :: block
    n := n+1
    if n == 128 then
      chunks := block.reverse :: chunks
      block := []
      n := 0
  if n > 0 then chunks := block.reverse :: chunks
  return toExpr chunks.reverse

set_option maxRecDepth 100000
set_option maxHeartbeats 200000000

private noncomputable def sample : List (List Sample) :=
  outwardRows% (include_str "../../docs/llrr_lap_range_evidence/outward.csv")

theorem measured :
    sample.all (fun rows => rows.all (fun (m,s,o,k,d) =>
      k ≤ s && s ≤ m && o*o ≤ 40*k && (d == 0) == (64*o > k) &&
      (m ≤ 55776 || 64*o ≤ s) &&
      (m ≤ 59300 || (64*o ≤ k && 1 ≤ d && d ≤ 13)))) = true := by
  decide +kernel

theorem exceptions :
    (sample.map List.length).sum = 56598 ∧
    (sample.map fun rows => rows.countP fun (_,s,o,_,_) => decide (s < 64*o)).sum = 137 ∧
    sample.any (fun rows => rows.any fun (m,s,o,_,_) => m == 55776 && s < 64*o) = true := by
  constructor <;> decide +kernel

theorem late :
    (sample.map fun rows => rows.countP fun (m,_,_,_,_) => decide (59300 < m)).sum = 55285 ∧
    (sample.map fun rows => rows.countP fun (m,_,_,_,d) => decide (59300 < m ∧ 1 < d)).sum = 94 ∧
    sample.any (fun rows => rows.any fun (m,_,_,_,d) => m == 4043992 && d == 13) = true := by
  constructor <;> decide +kernel

end TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges.Origin.Distance.Excursion.Witness
