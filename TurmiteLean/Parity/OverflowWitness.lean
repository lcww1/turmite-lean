import Lean.Elab.Term
import TurmiteLean.Parity.OverflowRepeats

/-! Arithmetic on the replay. The chronology and the association of these
numbers with blank trajectories are measured outside Lean. -/
namespace TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges.Origin.Distance.Witness

-- closing clock, m, s, duration, r, d, E, centre count, start radius,
-- outward overflow, absolute residual, negative part held, signed residual, signed held
private abbrev Sample := Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Int × Int

set_option synthInstance.maxSize 4096 in
open Lean Elab Term in
elab "distanceRows% " file:term " against " old:term " andTraffic " prior:term : term => do
  let read (input : Syntax) : TermElabM (List String) := do
    let t ← elabTermEnsuringType input (mkConst ``String)
    let .lit (.strVal s) ← Meta.whnf t | throwError "expected a CSV string"
    return s.trimAsciiEnd.toString.splitOn "\n"
  let head :: rows ← read file | throwError "missing census"
  let header :: legacy ← read old | throwError "missing overlap"
  let title :: previous ← read prior | throwError "missing traffic"
  let fields := "area,sites,returns,gate_south,E,space,start_dist,end_dist,east0,row_reads,tail,held,inward,outward,opposed,tail_abs,held_negative,largest_quiet_line,largest_quiet_all,quiet_groups"
  unless head == "opening,closing," ++ fields ++ ",axis,coordinate,side,first,last,stamp" &&
      header == "opening," ++ fields ++ ",outer_lines,all_lines" &&
      (title.splitOn ",")[23]? == some "spill_8" && legacy.length == 2842 && previous.length == 2842 do
    throwError "bad scan tables"
  let mut back := legacy
  let mut traffic := previous
  let mut result : List Sample := []
  let mut last := 0
  let mut area := 0
  for row in rows do
    let parts := row.splitOn ","
    let some [a,z,m,s,r,d,e,j,x,y,h,v] := (parts.take 12).mapM String.toNat?
      | throwError "bad scan record"
    let some [tail,held] := ((parts.drop 12).take 2).mapM String.toInt?
      | throwError "bad terminal counts"
    let some [i,o,f,w,l] := ((parts.drop 14).take 5).mapM String.toNat?
      | throwError "bad directional counts"
    unless parts.length == 28 && last < a && area < m && a+m < z && s ≤ m &&
        tail.natAbs ≤ w && -held ≤ (l : Int) && 8*j ≤ s && e == i+f && f ≤ o &&
        2*(e : Int) == 2*(h : Int)+v+x-y-tail-2*held+2*((o : Int)+f) do
      throwError "inconsistent scan at {a}"
    if z ≤ 50000000000 && a+2*m+1 < z then
      let line :: pending := back | throwError "extra old record"
      let checkRow :: pendingTraffic := traffic | throwError "missing old charges"
      let cols := checkRow.splitOn ","
      unless ((line.splitOn ",").take 21 == toString a :: (parts.drop 2).take 20) &&
          cols.take 5 == [a,m,s,r,d].map toString &&
          cols[20]? == some (toString j) && cols[23]? == some (toString e) do
        throwError "replays disagree at {a}"
      back := pending
      traffic := pendingTraffic
    last := z
    area := m
    result := (z,m,s,z-a,r,d,e,2*h+v,x,o,w,l,tail,held) :: result
  unless back.isEmpty && traffic.isEmpty do throwError "missing overlap"
  return toExpr result.reverse

set_option maxRecDepth 350000
set_option maxHeartbeats 100000000
private noncomputable def sample : List Sample :=
  distanceRows% (include_str "../../docs/llrr_lap_range_evidence/overflow_scan.csv")
    against (include_str "../../docs/llrr_lap_range_evidence/overflow.csv")
    andTraffic (include_str "../../docs/llrr_lap_range_evidence/traffic.csv")

theorem table_test :
    sample.all (fun (_,m,s,n,r,d,e,c,x,o,w,l,_,_) =>
      gateBudget r d + e + s ≤ n &&
      (m ≤ 59300 || (r+c+x+4*o+w+2*l ≤ 2*(m-s) && gateBudget r d + e ≤ m-s))) = true ∧
    ((sample.filter fun (_,m,s,_,r,d,e,_,_,_,_,_,_,_) => m-s < gateBudget r d + e).map
      fun (_,m,_,_,_,_,_,_,_,_,_,_,_,_) => m) =
      [16,34,64,94,140,164,290,400,452,528,730,1682,3830,59300] := by
  constructor <;> decide +kernel

theorem sparse_test :
    sample.all (fun (_,m,s,_,r,_,_,c,x,o,_,_,t,h) =>
      m ≤ 59300 || (0 ≤ t+2*h && s ≤ 4*(m-s) && 64*o ≤ s && 4*(c+x+r) ≤ 7*(m-s))) = true := by
  decide +kernel

theorem extension :
    sample.length = 7089 ∧
    (sample.filter fun x => 59300 < x.2.1).length = 6647 ∧
    (sample.filter fun x => 50000000000 ≤ x.1).length = 458 ∧
    sample.all (fun (z,m,s,_,r,d,e,c,x,o,w,l,_,_) =>
      z < 50000000000 || (3*(gateBudget r d + e) ≤ m-s &&
        2*(r+c+x+4*o+w+2*l) ≤ 3*(m-s))) = true := by
  constructor <;> decide +kernel

end TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges.Origin.Distance.Witness
