import Lean.Elab.Term
import TurmiteLean.Parity.RecordExample
import TurmiteLean.Parity.LevelMirror
import TurmiteLean.Parity.LevelExample

/-! Kernel arithmetic on the measured records. Trajectory generation,
site attribution, cap computations and CSV alignment are external. -/
namespace TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges.Origin.Distance.Peak.ReturnBias.Record.Level.Witness

-- area, A, B, E, s32, contact or opening, immediate, delayed, four capped totals
private abbrev Sample := Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat

open Lean Elab Term in
elab "levelRows% " levels:term " recordsIn " input:term " peaks " pk:term " fromOutward " old:term : term => do
  let read (src : Syntax) : TermElabM (List String) := do
    let t ← elabTermEnsuringType src (mkConst ``String)
    let .lit (.strVal s) ← Meta.whnf t | throwError "expected CSV data"
    return s.trimAsciiEnd.toString.splitOn "\n"
  let title :: us ← read levels | throwError "missing level splits"
  let hd :: rs ← read input | throwError "missing records"
  let ph :: ps ← read pk | throwError "missing peaks"
  let oh :: os ← read old | throwError "missing outward data"
  unless title == "area,seed,tie,adjacent,delayed,quarter,three_eighths,half,full" &&
      us.length == rs.length &&
      hd == "area,pieces,events,outward,inward,debt,at_high_gain" &&
      ph == "area,boundary,peak,adjacent,lap_bound" && oh == "area,sites,O,sites32,retreat32" &&
      rs.length == ps.length && rs.length == os.length do throwError "wrong tables"
  let mut last := 0
  let mut blocks : List (List Sample) := []
  let mut chunk := []
  let mut n := 0
  for row in us, r in rs, p in ps, o in os do
    let some [id,f,tie,j,w,q,c,half,whole] := (row.splitOn ",").mapM String.toNat?
      | throwError "bad level split"
    let some [m,k,t,_,_,_,a] := (r.splitOn ",").mapM String.toNat? | throwError "bad record"
    let some [i,l,h,up,_] := (p.splitOn ",").mapM String.toNat? | throwError "bad peak row"
    let some [z,_,out,s] := ((o.splitOn ",").take 4).mapM String.toNat? | throwError "bad area"
    unless last < m && id == m && m == i && i == z && k ≤ t && t ≤ l && l ≤ h && h ≤ up && h ≤ out && a ≤ l do
      throwError "inconsistent data at area {m}"
    last := m
    chunk := (m,a,l-a,(up-h)+(out-l),s,f+tie,j,w,q,c,half,whole) :: chunk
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
  levelRows% (include_str "../../docs/llrr_lap_range_evidence/zero.csv")
    recordsIn (include_str "../../docs/llrr_lap_range_evidence/records.csv")
    peaks (include_str "../../docs/llrr_lap_range_evidence/peaks.csv")
    fromOutward (include_str "../../docs/llrr_lap_range_evidence/outward.csv")

theorem separate :
    (sample.map List.length).sum = 56598 ∧
    sample.all (fun rows => rows.all fun (_,a,_,_,s,t,j,w,q,c,h,f) =>
      t+j+w == a && 3*budget t j w ≤ 40*s &&
      a == f && f ≤ h && h ≤ c && c ≤ q && 3*(c*c) ≤ 40*s) = true := by
  constructor <;> decide +kernel

theorem quarter :
    sample.flatMap (fun rows => (rows.filter fun (_,_,_,_,s,_,_,_,q,_,_,_) =>
      decide (40*s < 3*(q*q))).map Prod.fst) = [1434966] := by
  decide +kernel

theorem joint :
    sample.flatMap (fun rows => (rows.filter fun (_,_,b,e,s,t,j,w,_,c,_,_) =>
      decide (24*s < budget t j w + 2*(b*b) + 6*(e*e) ∨
              24*s < c*c + 2*(b*b) + 6*(e*e))).map Prod.fst) = [64,94,452] := by
  decide +kernel

end TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges.Origin.Distance.Peak.ReturnBias.Record.Level.Witness
