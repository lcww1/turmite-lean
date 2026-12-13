import Lean.Elab.Term
import TurmiteLean.Parity.ReturnBiasWitness
import TurmiteLean.Parity.RecordWindows

/-! Kernel arithmetic on the recorded return gaps. The CSV reader
checks row alignment. Generation of trajectories and the extraction
of the records are external to Lean. -/
namespace TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges.Origin.Distance.Peak.ReturnBias.Record.Witness

-- area, L, outward, inward, deficit, A, light sites, E
private abbrev Sample := Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat

open Lean Elab Term in
elab "recordRows% " input:term " peaks " peaks:term " fromOutward " old:term : term => do
  let read (src : Syntax) : TermElabM (List String) := do
    let t ← elabTermEnsuringType src (mkConst ``String)
    let .lit (.strVal s) ← Meta.whnf t | throwError "expected CSV data"
    return s.trimAsciiEnd.toString.splitOn "\n"
  let hd :: rs ← read input | throwError "missing records"
  let ph :: ps ← read peaks | throwError "missing peaks"
  let oh :: os ← read old | throwError "missing outward data"
  unless hd == "area,pieces,events,outward,inward,debt,at_high_gain" &&
      ph == "area,boundary,peak,adjacent,lap_bound" && oh == "area,sites,O,sites32,retreat32" &&
      rs.length == ps.length && rs.length == os.length do throwError "wrong tables"
  let mut last := 0
  let mut blocks : List (List Sample) := []
  let mut chunk := []
  let mut n := 0
  for r in rs, p in ps, o in os do
    let some [m,k,t,u,v,d,a] := (r.splitOn ",").mapM String.toNat? | throwError "bad record"
    let some [i,l,h,j,_] := (p.splitOn ",").mapM String.toNat? | throwError "bad peak row"
    let some [z,_,out,s] := ((o.splitOn ",").take 4).mapM String.toNat? | throwError "bad area"
    unless last < m && m == i && i == z && k ≤ t && t ≤ l && l ≤ h && h ≤ j && h ≤ out do
      throwError "inconsistent data at area {m}"
    last := m
    chunk := (m,l,u,v,d,a,s,(j-h)+(out-l)) :: chunk
    n := n+1
    if n == 128 then
      blocks := chunk.reverse :: blocks
      chunk := []
      n := 0
  if n > 0 then blocks := chunk.reverse :: blocks
  return toExpr blocks.reverse

set_option maxRecDepth 100000
set_option maxHeartbeats 250000000

private noncomputable def sample : List (List Sample) :=
  recordRows% (include_str "../../docs/llrr_lap_range_evidence/records.csv")
    peaks (include_str "../../docs/llrr_lap_range_evidence/peaks.csv")
    fromOutward (include_str "../../docs/llrr_lap_range_evidence/outward.csv")

theorem separate_tests :
    (sample.map List.length).sum = 56598 ∧
    sample.all (fun rows => rows.all fun (_,l,u,v,d,a,s,_) =>
      let b := l-a
      l+v+d == u && a ≤ l && 3*(a*a) ≤ 40*s && 3*(b*b) ≤ 10*s) = true := by
  constructor <;> decide +kernel

theorem joint_test :
    sample.flatMap (fun rows => (rows.filter fun (_,l,_,_,_,a,s,e) =>
      let b := l-a
      decide (24*s < a*a + 2*(b*b) + 6*(e*e))).map Prod.fst) = [64,94,452] := by
  decide +kernel

end TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges.Origin.Distance.Peak.ReturnBias.Record.Witness
