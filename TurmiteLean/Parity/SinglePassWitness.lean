import Lean.Elab.Term
import TurmiteLean.Parity.SinglePassPairs

/-! Numerical checks of the two sufficient tests. The replay supplies the
connection between the rows and the physical walk. -/
namespace TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges.SinglePassWitness

private abbrev Row := Nat × Nat × Nat × Nat × Nat × Nat × Nat

open Lean Elab Term in
elab "singlePassTable% " original:term " with " measured:term : term => do
  let readRows (source : Syntax) : TermElabM (List String) := do
    let t ← elabTermEnsuringType source (mkConst ``String)
    let .lit (.strVal s) ← Meta.whnf t | throwError "expected a CSV string"
    return s.trimAsciiEnd.toString.splitOn "\n"
  let oldHeader :: oldRows ← readRows original | throwError "missing gap table"
  let header :: rows ← readRows measured | throwError "missing pair table"
  unless oldHeader == "opening,closing,area,sites,segments,range,boundary_range,max_minority,unordered_drift" &&
      header == "opening,lap,exits,alternating,alternating_returns,physical_even,physical_odd,sampled_even,sampled_odd,budget_even,budget_odd,doubles,cancelled,adjacent,delayed,absolute_pairs,pair_range,tail_range" &&
      oldRows.length == rows.length do
    throwError "gap tables disagree in schema or length"
  let mut result : List Row := []
  for old in oldRows, row in rows do
    let some [a,_,m,s,_,r,_,h,_] := (old.splitOn ",").mapM String.toNat?
      | throwError "invalid gap row"
    let some [b,_,_,_,alt,_,_,_,_,_,q,_,_,_,_,_,c,_] := (row.splitOn ",").mapM String.toNat?
      | throwError "invalid pair row"
    unless a == b do throwError "opening clock mismatch"
    result := (m,s,r,c,h,alt,q) :: result
  return toExpr result.reverse

set_option maxRecDepth 160000 in
private noncomputable def recorded : List Row :=
  singlePassTable% (include_str "../../docs/llrr_lap_range_evidence/measured.csv")
    with (include_str "../../docs/llrr_lap_range_evidence/bias.csv")

noncomputable def overspends : List Nat × List Nat :=
  let bad (f : Row → Bool) := (recorded.filter f).map Prod.fst
  (bad (fun (m,s,_,c,_,_,_) => 2*(m-s) < c),
   bad (fun (m,s,_,_,h,alt,q) => 2*m < s + q + alt/2 + h))

set_option maxRecDepth 160000 in
set_option maxHeartbeats 20000000 in
theorem recorded_completion_bounds : recorded.length = 2842 ∧
    overspends = ([16,34,64,94], [16,34,64,94]) ∧
    recorded.all (fun (m,s,r,c,h,alt,q) =>
      s ≤ m && r ≤ 2*c+2*s && r ≤ 2*q+alt+2*h) = true := by decide +kernel

end TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges.SinglePassWitness
