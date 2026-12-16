import TurmiteLean.Parity.SupplierWitness
import TurmiteLean.Parity.SupplierOverlap

/-! Cross-check the numerical overlap tests separately from the
explicit choice of H laps with H targets each. -/
namespace TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges.Origin.Distance.Peak.ReturnBias.Record.Level.Survival.Older.Access.Ring.Spread.Witness

set_option maxHeartbeats 100000000
set_option maxRecDepth 40000

-- Area, H, distinct, raw first and second moments, exact frequencies
-- one to three, first and second moments capped at four.
private abbrev Measures := Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat

open Lean Elab Term in
elab "spreadStats% " input:term : term => do
  let t ← elabTermEnsuringType input (mkConst ``String)
  let .lit (.strVal s) ← Meta.whnf t | throwError "expected a CSV"
  let head :: lines := s.trimAsciiEnd.toString.splitOn "\n" | throwError "no rows"
  unless head == "area,H,laps,reaching,distinct,total,squares,most,once,twice,three,cap,capped_squares" do
    throwError "bad moments header"
  let mut rows : List Measures := []
  for line in lines do
    let some [m,h,_,_,d,t,c,_,a,b,e,u,v] := (line.splitOn ",").mapM String.toNat?
      | throwError "bad moments row"
    rows := (m,h,d,t,c,a,b,e,u,v)::rows
  return toExpr rows.reverse

private noncomputable def stats : List Measures :=
  spreadStats% (include_str "../../docs/llrr_lap_range_evidence/spread_repeats.csv")

private def passes : Measures → Bool
  | (_,h,d,t,c,a,b,e,u,v) =>
    let rest := d-a-b-e
    decide (a+b+e ≤ d ∧ u = a+2*b+3*e+4*rest ∧ v = a+4*b+9*e+16*rest ∧
      0 < v ∧ v ≤ c ∧ u ≤ t ∧ t*t ≤ d*c ∧
      h*h ≤ d-a ∧ 3*(h*h) ≤ a+2*b+3*(d-a-b) ∧ 16*(h*h)+v ≤ 8*u ∧ h*h*v ≤ u*u)

private def rawMiss : Measures → Bool
  | (_,h,_,t,c,_,_,_,_,_) => decide (t*t < h*h*c)

private def fourMiss : Measures → Bool
  | (_,h,_,_,_,_,_,_,u,_) => decide (u < 4*(h*h))

theorem overlap_census :
    stats.map (fun r => (r.1,r.2.1)) = data.map (fun r => (r.1,r.2.2.2.1)) ∧
    stats.all passes = true ∧
    (stats.filter rawMiss).map Prod.fst = [3830724] ∧
    (stats.filter fourMiss).map Prod.fst = [3830724] := by
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

end TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges.Origin.Distance.Peak.ReturnBias.Record.Level.Survival.Older.Access.Ring.Spread.Witness
