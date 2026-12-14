import Lean.Elab.Term
import TurmiteLean.Parity.LevelCarry

/-! The openings in the late gap. These are kernel checks on counts
from the direction audit. They do not certify the trajectory. -/
namespace TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges.Origin.Distance.Peak.ReturnBias.Record.Level.CarryWitness

-- index, last change, last record plus one, balanced pieces, outward, inward, carried
private abbrev Entry := Nat × Nat × Nat × Nat × Nat × Nat × Nat

open Lean Elab Term in
elab "openingRows% " input:term : term => do
  let t ← elabTermEnsuringType input (mkConst ``String)
  let .lit (.strVal s) ← Meta.whnf t | throwError "expected CSV"
  let hd :: rows := s.trimAsciiEnd.toString.splitOn "\n" | throwError "missing events"
  unless hd == "piece,axis,coordinate,entry,outward,inward,last_change,last_record,balanced,first,old,carried" do
    throwError "wrong header"
  let mut result : List Entry := []
  for row in rows do
    let [i,_,_,_,p,q,a,r,f,_,_,c] := row.splitOn "," | throwError "bad event row"
    let some [piece,u,v,prev,flat,carry] := [i,p,q,a,f,c].mapM String.toNat?
      | throwError "bad event counts"
    let some paid := r.toInt? | throwError "invalid predecessor"
    unless -1 ≤ paid && paid ≤ prev && prev < piece && flat < piece-prev do
      throwError "bad order at {i}"
    result := (piece,prev,(paid+1).toNat,flat,u,v,carry) :: result
  return toExpr result.reverse

set_option maxHeartbeats 50000000
set_option maxRecDepth 20000

private noncomputable def events : List Entry :=
  openingRows% (include_str "../../docs/llrr_lap_range_evidence/zero_events.csv")

private noncomputable def delayed (quiet : Bool) :=
  events.filter fun (i,a,r,f,_,_,_) =>
    a+1 == r && a+1 < i && (f == 0) == quiet

private def totals (xs : List Entry) :=
  (xs.length,
   (xs.map fun (_,_,_,_,p,q,_) => p-q).sum,
   (xs.map fun (_,_,_,_,_,_,c) => c).sum,
   (xs.map fun (_,_,_,_,p,_,c) => p-c).sum,
   (xs.map fun (_,_,_,_,_,q,c) => c-q).sum,
   (xs.map fun (_,_,_,_,p,q,c) => min c (p-q)).sum)

theorem observed :
    events.length = 1313 ∧
    events.all (fun (_,_,_,_,p,q,c) => q < p && c ≤ p) = true ∧
    totals (delayed true) = (502,1340,2844,50,1296,1306) ∧
    totals (delayed false) = (141,324,382,270,132,246) := by
  decide +kernel

end TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges.Origin.Distance.Peak.ReturnBias.Record.Level.CarryWitness
