import Lean
import TurmiteLean.Parity.CentralExpansion

/-! Kernel checks of the arithmetic of the externally measured minima.
Each group fixes X or exterior demand, with its own count and least s.
Neither the simulation nor exhaustive coverage is certified here. -/
namespace TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges.Origin.Distance.Excursion.Radial.Central

set_option maxHeartbeats 200000000
set_option maxRecDepth 50000

private abbrev Group := Nat × Nat × Nat × Nat × Nat

open Lean Elab Term in
elab "centralGroups% " input:term : term => do
  let t ← elabTermEnsuringType input (mkConst ``String)
  let .lit (.strVal s) ← Meta.whnf t | throwError "expected CSV"
  let head :: lines := s.trimAsciiEnd.toString.splitOn "\n" | throwError "empty"
  unless head == "kind,value,cases,sites,area" do throwError "unexpected header"
  let mut result : List Group := []
  for line in lines do
    let some [k,v,n,a,m] := (line.splitOn ",").mapM String.toNat? | throwError "bad row"
    result := (k,v,n,a,m)::result
  return toExpr result.reverse

private noncomputable def groups : List Group :=
  centralGroups% (include_str "../../docs/llrr_lap_range_evidence/central_minima.csv")

private def paid : Group → Bool
  | (k,v,n,s,m) => 0 < n && 832 < m && k ≤ 1 && if k == 0 then v*v ≤ 40*s else 512*v ≤ s

private noncomputable def multiplicity (i : Nat) :=
  (groups.map fun (k,_,n,_,_) => if i == k then n else 0).sum

private noncomputable def units (i : Nat) :=
  (groups.map fun (k,v,n,_,_) => if i == k then n*v else 0).sum

theorem grouped_limits :
    groups.length = 2514 ∧ groups.all paid = true ∧
    multiplicity 0 = 130434 ∧ multiplicity 1 = 130434 ∧
    units 0 = 9408199 ∧ units 1 = 1174465 ∧
    (groups.filter fun (k,v,_,s,_) => k == 0 && 38*s < v*v) =
      [(0,2385,2,149535,357342)] ∧
    (groups.filter fun (k,v,_,s,_) => k == 1 && s < 625*v) =
      [(1,5484,1,3423567,5909750)] := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

end TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges.Origin.Distance.Excursion.Radial.Central
