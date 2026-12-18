import Lean
import TurmiteLean.Parity.HeightGrowth

/-! Kernel reduction checks the measured maxima for each group of
100,000 opening areas. Simulation, coverage and choice of extrema
are external. Prefix tests use two different tolerance conventions. -/
namespace TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges.Origin.Distance.Excursion.Radial.Central.Heights

set_option maxHeartbeats 100000000
set_option maxRecDepth 40000

private abbrev Group := Nat × Nat × Nat × Nat × Nat × Nat

open Lean Elab Term in
elab "heightGroups% " input:term : term => do
  let t ← elabTermEnsuringType input (mkConst ``String)
  let .lit (.strVal s) ← Meta.whnf t | throwError "expected CSV"
  let head :: lines := s.trimAsciiEnd.toString.splitOn "\n" | throwError "empty"
  unless head == "kind,block,cases,value,sites,area" do throwError "unexpected header"
  let mut result : List Group := []
  for line in lines do
    let some [k,b,n,v,s,m] := (line.splitOn ",").mapM String.toNat? | throwError "bad row"
    result := (k,b,n,v,s,m)::result
  return toExpr result.reverse

private noncomputable def groups : List Group :=
  heightGroups% (include_str "../../docs/llrr_lap_range_evidence/height_limits.csv")

private def valid : Group → Bool
  | (k,b,n,v,s,m) => 0 < n && 0 < s && m/100000 == b &&
    match k with
    | 0 | 1 | 2 => v*v ≤ 30*s
    | 3 => 2*v ≤ 31*s
    | 4 => 2*v ≤ 29*s
    | 5 => 8*v ≤ 125*s
    | 6 => 8*v ≤ 115*s
    | _ => false

private noncomputable def count (kind : Nat) :=
  (groups.map fun (k,_,n,_) => if k == kind then n else 0).sum

theorem measured :
    groups.length = 840 ∧ groups.all valid = true ∧
    ([0,1,2,3,4,5,6].map count) = [142535,142535,142535,142535,142535,138721,138721] ∧
    (groups.filter fun (k,_,_,v,s,_) => k ≤ 2 && 29*s < v*v).map
      (fun (k,_,_,v,s,m) => (k,v,s,m)) =
      [(0,2752,257670,1434966),(1,2752,253131,1434966),(2,2755,253131,1434966)] := by
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

end TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges.Origin.Distance.Excursion.Radial.Central.Heights
