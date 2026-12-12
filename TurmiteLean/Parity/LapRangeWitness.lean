import Lean.Elab.Term
import TurmiteLean.Parity.LapPrefixRanges

/-! Arithmetic on the exported long-gap measurements. The identification of the
rows, and coverage of the short gaps, are supplied by deterministic replay. -/
namespace TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges.Witness

private abbrev Row := Nat × Nat × Nat × Nat × Nat × Nat

open Lean Elab Term in
elab "lapRangeTable% " source:term : term => do
  let t ← elabTermEnsuringType source (mkConst ``String)
  let .lit (.strVal s) ← Meta.whnf t | throwError "expected literal range table"
  let header :: rows := s.trimAsciiEnd.toString.splitOn "\n" | throwError "empty range table"
  unless header == "opening,closing,area,sites,segments,range,boundary_range,max_minority,unordered_drift" do
    throwError "unexpected range-table header"
  let mut result : List Row := []
  let mut lastArea := 0
  let mut lastClose := 0
  for row in rows do
    let some [a,b,m,sites,laps,r,br,h,q] := (row.splitOn ",").mapM String.toNat?
      | throwError "invalid range table row"
    unless lastArea < m && lastClose < a && a+2*m+1 < b && b ≤ 50000000000 && laps > 0 do
      throwError "incorrect long-gap clocks or rank"
    result := (m,sites,r,br,h,q) :: result
    lastArea := m
    lastClose := b
  return toExpr result.reverse

set_option maxRecDepth 150000 in
private noncomputable def recorded : List Row :=
  lapRangeTable% (include_str "../../docs/llrr_lap_range_evidence/measured.csv")

/-- Opening ranks at which each numerical test overspent, in increasing order. -/
noncomputable def exceptions : List Nat × List Nat × List Nat :=
  let bad (test : Row → Bool) := (recorded.filter test).map Prod.fst
  (bad (fun (m,s,r,_,_,_) => 2*m < s+r/2),
   bad (fun (m,s,_,_,h,q) => 2*m < s+q/2+h),
   bad (fun (m,s,_,br,_,_) => 2*m < 2*s+br/2))

set_option maxRecDepth 150000 in
set_option maxHeartbeats 16000000 in
theorem recorded_exceptions : recorded.length = 2842 ∧
    exceptions = ([64], [16,34,64,94], [16,34,64,94,400]) ∧
    recorded.all (fun (m,s,r,br,h,q) =>
      s ≤ m && h ≤ s && br ≤ r && br ≤ q && r ≤ br+2*h) = true := by decide +kernel

end TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges.Witness
