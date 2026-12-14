import TurmiteLean.Parity.SurvivalWitness

/-! Arithmetic on the detailed 643-event inventory. Neither the
physical trace nor the matching between the two audits is certified
by this finite check. -/
namespace TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges.Origin.Distance.Peak.ReturnBias.Record.Level.Survival.Example

-- Piece, previous record, last contact, last reach, distance, pause
-- depth, p, q, stock, lost, wrong parity, cancelled, missed, paid,
-- on previous record, older, on last contact, added, shared.
private abbrev Row := Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat ×
    Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat

open Lean Elab Term in
elab "releaseRows% " input:term : term => do
  let t ← elabTermEnsuringType input (mkConst ``String)
  let .lit (.strVal s) ← Meta.whnf t | throwError "expected CSV"
  let hd :: rows := s.trimAsciiEnd.toString.splitOn "\n" | throwError "no inventory"
  unless hd == "piece,axis,coordinate,record,contact,reach,depth,outward,inward,waiting,lost,wrong_parity,cancelled,unreached,carried,on_record,older,on_contact,added,shared" do
    throwError "unexpected inventory header"
  let mut data : List Row := []
  for row in rows do
    let clock :: axis :: coord :: fields := row.splitOn "," | throwError "missing event"
    let some z := coord.toInt? | throwError "bad coordinate"
    unless axis == "x" || (axis == "y" && z != -1) do throwError "invalid axis"
    let some [j,i,u,h,m,p,q,w,l,f,c,r,d,o,a,b,n,g] :=
      (clock :: fields).mapM String.toNat? | throwError "bad event"
    data := (j,i,u,h,z.natAbs,m,p,q,w,l,f,c,r,d,o,a,b,n,g) :: data
  return toExpr data.reverse

set_option maxHeartbeats 120000000
set_option maxRecDepth 40000

private noncomputable def sample : List Row :=
  releaseRows% (include_str "../../docs/llrr_lap_range_evidence/survival_events.csv")

private def valid : Row → Bool
  | (j,i,u,h,z,m,p,q,w,l,f,c,r,d,o,a,b,n,g) =>
    i+1 < j && i ≤ h && h ≤ u && u < j && q < p &&
    decide (z ≤ m) == decide (i < u) && decide (z < m) == decide (i < h) &&
    w == l+f+r+d && c ≤ f && d == o+a && d ≤ p &&
    (i < u || l == 0) && (i < h || d == p) &&
    (j%2 != i%2 || o == 0) && p+q ≤ n+g && b ≤ g && b ≤ p && p-b ≤ n &&
    (j%2 != u%2 || (b == 0 && p-q+2*q ≤ n))

private def totals (rows : List Row) :=
  (rows.length,
   (rows.map fun (_,_,_,_,_,_,p,q,_,_,_,_,_,_,_,_,_,_,_) => p-q).sum,
   (rows.map fun (_,_,_,_,_,_,_,_,w,_,_,_,_,_,_,_,_,_,_) => w).sum,
   (rows.map fun (_,_,_,_,_,_,_,_,_,l,_,_,_,_,_,_,_,_,_) => l).sum,
   (rows.map fun (_,_,_,_,_,_,_,_,_,_,f,_,_,_,_,_,_,_,_) => f).sum,
   (rows.map fun (_,_,_,_,_,_,_,_,_,_,_,_,r,_,_,_,_,_,_) => r).sum,
   (rows.map fun (_,_,_,_,_,_,_,_,_,_,_,_,_,d,_,_,_,_,_) => d).sum)

theorem outcomes :
    sample.all valid = true ∧
    totals sample = (643,1664,65963,853,30938,30946,3226) ∧
    totals (sample.filter fun (_,i,u,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_) => i == u) =
      (446,1235,45769,0,21148,21900,2721) ∧
    totals (sample.filter fun (j,_,u,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_) => j%2 == u%2) =
      (20,30,1862,4,911,886,61) := by
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

end TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges.Origin.Distance.Peak.ReturnBias.Record.Level.Survival.Example
