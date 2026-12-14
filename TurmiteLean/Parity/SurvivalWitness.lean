import Lean.Elab.Term
import TurmiteLean.Parity.LevelWitness
import TurmiteLean.Parity.PendingSupport

/-! Kernel arithmetic on the new contact data. Trajectory generation,
classification of contacts and CSV alignment remain external. -/
namespace TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges.Origin.Distance.Peak.ReturnBias.Record.Level.Survival.Witness

-- Area, A, B, E, s32, D, missed, grazed, crossed, recent, older.
private abbrev Sample := Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat

open Lean Elab Term in
elab "survivalRows% " survival:term " recordsIn " input:term " peaks " pk:term " fromOutward " old:term : term => do
  let read (src : Syntax) : TermElabM (List String) := do
    let t ← elabTermEnsuringType src (mkConst ``String)
    let .lit (.strVal s) ← Meta.whnf t | throwError "expected CSV data"
    return s.trimAsciiEnd.toString.splitOn "\n"
  let title :: us ← read survival | throwError "missing contact records"
  let hd :: rs ← read input | throwError "missing records"
  let ph :: ps ← read pk | throwError "missing peaks"
  let oh :: os ← read old | throwError "missing outward data"
  unless title == "area,miss,grazed,crossed,recent_A,remote_A" &&
      us.length == rs.length &&
      hd == "area,seed,tie,adjacent,delayed,quarter,three_eighths,half,full" &&
      ph == "area,boundary,peak,adjacent,lap_bound" && oh == "area,sites,O,sites32,retreat32" &&
      rs.length == ps.length && rs.length == os.length do throwError "wrong tables"
  let mut last := 0
  let mut blocks : List (List Sample) := []
  let mut chunk := []
  let mut n := 0
  for row in us, r in rs, p in ps, o in os do
    let some [id,x,y,z1,u,v] := (row.splitOn ",").mapM String.toNat?
      | throwError "bad contact row"
    let some [m,f,t,j,d,_,_,_,_] := (r.splitOn ",").mapM String.toNat? | throwError "bad record"
    let some [i,l,h,up,_] := (p.splitOn ",").mapM String.toNat? | throwError "bad peak row"
    let some [z,_,out,s] := ((o.splitOn ",").take 4).mapM String.toNat? | throwError "bad area"
    let a := f+t+j+d
    unless last < m && id == m && m == i && i == z && l ≤ h && h ≤ up && h ≤ out && a ≤ l do
      throwError "inconsistent data at area {m}"
    last := m
    chunk := (m,a,l-a,(up-h)+(out-l),s,d,x,y,z1,u,v) :: chunk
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
  survivalRows% (include_str "../../docs/llrr_lap_range_evidence/survival.csv")
    recordsIn (include_str "../../docs/llrr_lap_range_evidence/zero.csv")
    peaks (include_str "../../docs/llrr_lap_range_evidence/peaks.csv")
    fromOutward (include_str "../../docs/llrr_lap_range_evidence/outward.csv")

theorem separate :
    (sample.map List.length).sum = 56598 ∧
    sample.all (fun rows => rows.all fun (_,a,_,_,s,d,x,y,z,u,v) =>
      x+y+z == d && u+v == a && 3*(u*u) ≤ 14*s && 5*(v*v) ≤ 11*s) = true := by
  constructor <;> decide +kernel

theorem joint :
    sample.flatMap (fun rows => (rows.filter fun (_,_,b,e,s,_,_,_,_,u,v) =>
      decide (144*s < 10*(u*u)+15*(v*v)+12*(b*b)+36*(e*e))).map Prod.fst) =
      [64,94,452] := by
  decide +kernel

end TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges.Origin.Distance.Peak.ReturnBias.Record.Level.Survival.Witness
