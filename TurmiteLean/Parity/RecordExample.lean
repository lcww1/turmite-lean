import TurmiteLean.Parity.RecordWitness

/-! Detailed late-gap audit. The reader groups the line records by
piece and checks the running threshold against the preceding record
on that line. The kernel evaluates each contest on the imported counts. -/
namespace TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges.Origin.Distance.Peak.ReturnBias.Record.Example

-- incoming score, threshold, outward, inward, closing score, gain
private abbrev Entry := Nat × Nat × Nat × Nat × Nat × Nat
-- index, outward, inward, deficit, gain, gain from threshold, first touches
private abbrev Piece := Nat × Nat × Nat × Nat × Nat × Nat × Nat × List Entry

open Lean Elab Term in
elab "recordPieces% " input:term " lineRows " lines:term : term => do
  let read (src : Syntax) : TermElabM (List String) := do
    let t ← elabTermEnsuringType src (mkConst ``String)
    let .lit (.strVal s) ← Meta.whnf t | throwError "expected CSV data"
    return s.trimAsciiEnd.toString.splitOn "\n"
  let head :: ps ← read input | throwError "missing pieces"
  let title :: ls ← read lines | throwError "missing lines"
  unless head == "piece,opening,closing,lines,outward,inward,debt,gain,at_high_gain,new_sites" &&
      title == "piece,axis,coordinate,tolerance,entry,threshold,outward,inward,exit,gain,new_sources,next_lap" do
    throwError "bad headers"
  let mut rest := ls
  let mut prev := 0
  let mut clock := 24802372946
  let mut result : List Piece := []
  let mut high : Std.HashMap (String × Int) (Nat × Nat × Nat) := {}
  for row in ps do
    let some [i,a,b,n,u,v,d,g,h,t] := (row.splitOn ",").mapM String.toNat?
      | throwError "bad piece data"
    unless prev < i && i ≤ 194006 && clock ≤ a && a < b && b ≤ 24857712405 && n > 0 do
      throwError "bad clock at {i}"
    prev := i
    clock := b
    let mut lineData : List Entry := []
    for _ in [:n] do
      let l :: tail := rest | throwError "missing record at {i}"
      rest := tail
      let j :: axis :: z :: fields := l.splitOn "," | throwError "bad line data"
      let some k := z.toInt? | throwError "bad coordinate"
      let some [tol,x,c,p,m,y,r,_,_] := fields.mapM String.toNat? | throwError "bad values"
      let id := (axis,k)
      let (last,band,top) := high.getD id (0,tol,tol)
      unless j.toNat? == some i && (axis == "x" || (axis == "y" && k != -1)) &&
          last < i && tol == band && c == top do throwError "bad threshold at {i}"
      high := high.insert id (i,band,y)
      lineData := (x,c,p,m,y,r) :: lineData
    result := (i,u,v,d,g,h,t,lineData.reverse) :: result
  unless rest.isEmpty && high.size == 188 do throwError "unexpected line coverage"
  return toExpr result.reverse

set_option maxRecDepth 100000
set_option maxHeartbeats 100000000

private noncomputable def late : List Piece :=
  recordPieces% (include_str "../../docs/llrr_lap_range_evidence/record_pieces.csv")
    lineRows (include_str "../../docs/llrr_lap_range_evidence/record_lines.csv")

private def valid : Piece → Bool
  | (_,u,v,d,g,a,_,xs) =>
    let events := xs.map fun (x,c,p,m,_,_) => Contest.mk p m (c-x)
    (xs.all fun (x,c,p,m,y,r) =>
      x ≤ c && x+p == y+m && c+r == y && 0 < r && (Contest.mk p m (c-x)).gain == r) &&
    outwardTotal events == u && inwardTotal events == v && deficitTotal events == d &&
    amount events == g && onLevel events == a

theorem detailed : late.all valid = true := by decide +kernel

theorem counts :
    late.length = 847 ∧ (late.map fun (_,_,_,_,_,_,_,xs) => xs.length).sum = 2091 ∧
    (late.filter fun (i,_,_,_,_,_,_,_) => i == 194006).length = 1 ∧
    (late.filter fun (_,_,_,_,_,_,t,_) => t == 0).length = 517 := by
  constructor <;> decide +kernel

theorem totals :
    (late.map fun (_,u,_,_,_,_,_,_) => u).sum = 13260 ∧
    (late.map fun (_,_,v,_,_,_,_,_) => v).sum = 6241 ∧
    (late.map fun (_,_,_,d,_,_,_,_) => d).sum = 1827 ∧
    (late.map fun (_,_,_,_,g,_,_,_) => g).sum = 5192 ∧
    (late.map fun (_,_,_,_,_,a,_,_) => a).sum = 3378 := by
  constructor <;> decide +kernel

end TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges.Origin.Distance.Peak.ReturnBias.Record.Example
