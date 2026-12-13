import Lean.Elab.Term
import TurmiteLean.Parity.LineOverflow

/-! Numerical consequences of the imported replay counts. The walker
and the code which collects the counters are outside the kernel. -/
namespace TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges.Origin.TrafficWitness

-- area, returns, gate south, Q, odd laps, upper visits, orphans, empty, extra, peak
private abbrev Axis := Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat
-- area, sites, returns, gate south, row sites, other width, space, plus, minus, spill
private abbrev Lines := Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat

set_option synthInstance.maxSize 512 in
open Lean Elab Term in
elab "trafficRows% " file:term " against " previous:term : term => do
  let read (input : Syntax) : TermElabM (List String) := do
    let t ← elabTermEnsuringType input (mkConst ``String)
    let .lit (.strVal s) ← Meta.whnf t | throwError "expected a CSV string"
    return s.trimAsciiEnd.toString.splitOn "\n"
  let "opening,area,sites,returns,gate_south,north_pairs,south_pairs,axis_lo,axis_hi,C" :: reference ←
    read previous | throwError "bad origin table"
  let head :: rows ← read file | throwError "missing traffic table"
  let leading := "opening,area,sites,returns,gate_south,Q,odd_laps,upper,orphans,empty,extra,peak,row_sites,other_width,other_pairs"
  let fields := ["space","plus","minus","spill","reset"]
  let header := leading.splitOn "," ++ [4,8,16,32,64].flatMap fun j => fields.map fun f => s!"{f}_{j}"
  unless head.splitOn "," == header && rows.length == reference.length do
    throwError "bad traffic table"
  let mut axis : List Axis := []
  let mut lines : List Lines := []
  for row in rows, old in reference do
    let some [a,m,s,r,d,_,q,lo,hi,c] := (old.splitOn ",").mapM String.toInt?
      | throwError "bad origin row"
    let some xs := (row.splitOn ",").mapM String.toNat? | throwError "bad traffic row"
    unless xs.length == 40 && (xs.take 6).map Int.ofNat == [a,m,s,r,d,q] &&
        lo ≤ 0 && 0 ≤ hi && (xs[13]! : Int) + hi - lo == c do throwError "unmatched observations"
    axis := (xs[1]!,xs[3]!,xs[4]!,xs[5]!,xs[6]!,xs[7]!,xs[8]!,xs[9]!,xs[10]!,xs[11]!) :: axis
    lines := (xs[1]!,xs[2]!,xs[3]!,xs[4]!,xs[12]!,xs[13]!,xs[20]!,xs[21]!,xs[22]!,xs[23]!) :: lines
  return toExpr (axis.reverse,lines.reverse)

set_option maxRecDepth 180000
set_option maxHeartbeats 35000000
private noncomputable def replay : List Axis × List Lines :=
  trafficRows% (include_str "../../docs/llrr_lap_range_evidence/traffic.csv")
    against (include_str "../../docs/llrr_lap_range_evidence/origin.csv")

theorem odd_contacts :
    replay.1.length = 2842 ∧
    replay.1.all (fun (_,r,d,q,k,u,o,z,x,peak) =>
      r == 2*k && q+o == u && u+z == k+x && x+d ≤ z && 3*u ≤ 2*gateBudget r d &&
      q ≤ gateBudget r d && peak ≤ 11) = true ∧
    (replay.1.filter (fun (_,_,_,_,k,u,_,_,_,_) => k < 2*u)).length = 450 ∧
    replay.1.any (fun (_,_,_,_,_,_,_,_,_,p) => p == 11) = true := by
  constructor <;> decide +kernel

theorem other_lines :
    replay.2.length = 2842 ∧
    replay.2.all (fun (m,s,_,_,a,w,j,p,n,e) =>
      s ≤ m && 8*j+a ≤ s && max p n ≤ e && e ≤ p+n && w ≤ e+2*j) = true ∧
    ((replay.2.filter fun (m,s,r,d,_,_,j,_,_,e) =>
      2*(m-s) < gateBudget r d + e + 2*j).map Prod.fst) = [16,34,64,94,400] ∧
    (replay.2.filter fun (m,_,_,_,_,_,_,_,_,_) => 400 < m).length = 2835 := by
  constructor <;> decide +kernel

theorem coarse_target :
    replay.2.all (fun (m,s,r,d,_,_,_,_,_,e) =>
      (m ≤ 400 || s ≤ 4*(m-s)) && (m ≤ 59300 || gateBudget r d + e ≤ m-s)) = true ∧
    replay.2.any (fun (m,s,r,d,_,_,_,_,_,e) => m == 59300 && m-s < gateBudget r d + e) = true := by
  constructor <;> decide +kernel

-- Common key for comparing runs, followed by the extra contact counts.
private abbrev Gap := Nat × Nat × Nat × Nat × Nat × Nat × Nat
private abbrev ExceptionRow := Gap × Nat × Nat

open Lean Elab Term in
elab "exceptions% " file:term " withPhases " checkFile:term : term => do
  let read (input : Syntax) : TermElabM (List String) := do
    let t ← elabTermEnsuringType input (mkConst ``String)
    let .lit (.strVal s) ← Meta.whnf t | throwError "expected a CSV string"
    return s.trimAsciiEnd.toString.splitOn "\n"
  let "opening,closing,area,returns,gate_south,upper,orphans,Q,budget" :: rows ←
    read file | throwError "bad upper header"
  let "opening,closing,area,returns,gate_south,north_pairs,Q,budget" :: phases ←
    read checkFile | throwError "bad phase header"
  let mut candidates : List ExceptionRow := []
  let mut failures : List Gap := []
  for row in rows do
    let some [a,z,m,r,d,u,o,q,b] := (row.splitOn ",").mapM String.toNat?
      | throwError "bad contact record"
    candidates := ((a,z,m,r,d,q,b),u,o) :: candidates
  for row in phases do
    let some [a,z,m,r,d,_,q,b] := (row.splitOn ",").mapM String.toNat?
      | throwError "bad phase record"
    failures := (a,z,m,r,d,q,b) :: failures
  return toExpr (candidates.reverse,failures.reverse)

private noncomputable def exceptions : List ExceptionRow × List Gap :=
  exceptions% (include_str "../../docs/llrr_lap_range_evidence/upper_exceptions.csv")
    withPhases (include_str "../../docs/llrr_lap_range_evidence/debt_exceptions.csv")

set_option synthInstance.maxSize 4096 in
/-- Both scans report the same eight failures of gate dominance. All
candidate intervals, including the eight, fit the duration test. -/
theorem short_exceptions :
    exceptions.1.length = 701 ∧ exceptions.2.length = 8 ∧
    exceptions.1.all (fun ((a,z,m,r,d,q,b),u,o) =>
      a < z && z-a ≤ 2*m+1 && b == gateBudget r d && b < u && q+o == u) = true ∧
    ((exceptions.1.filter fun ((_,_,_,_,_,q,b),_,_) => b < q).map Prod.fst) =
      exceptions.2 := by
  constructor <;> decide +kernel

end TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges.Origin.TrafficWitness
