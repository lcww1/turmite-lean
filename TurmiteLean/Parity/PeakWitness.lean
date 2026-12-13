import Lean.Elab.Term
import TurmiteLean.Parity.OutwardWitness
import TurmiteLean.Parity.PeakPending

/-! Kernel checks on the imported counts. The orbit, line words, and
the correspondence between the two tables and the walk are external. -/
namespace TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges.Origin.Distance.Peak.Witness

-- m, light sites, outward overflow, boundary, peak, one round, zero rounds
private abbrev Sample := Nat × Nat × Nat × Nat × Nat × Nat × Nat

open Lean Elab Term in
elab "peakRows% " input:term " againstOutward " prior:term : term => do
  let read (src : Syntax) : TermElabM (List String) := do
    let t ← elabTermEnsuringType src (mkConst ``String)
    let .lit (.strVal s) ← Meta.whnf t | throwError "expected CSV data"
    return s.trimAsciiEnd.toString.splitOn "\n"
  let head :: rows ← read input | throwError "empty peak file"
  let prev :: other ← read prior | throwError "empty outward file"
  unless head == "area,boundary,peak,adjacent,lap_bound" &&
      prev == "area,sites,O,sites32,retreat32" && rows.length == other.length do
    throwError "bad census tables"
  let mut last := 0
  let mut result : List (List Sample) := []
  let mut block := []
  let mut size := 0
  for row in rows, ref in other do
    let some [m,b,p,j,l] := (row.splitOn ",").mapM String.toNat? | throwError "bad peak"
    let some [area,_,o,k] := ((ref.splitOn ",").take 4).mapM String.toNat?
      | throwError "bad outward row"
    unless m == area && last < m do throwError "order at {m}"
    last := m
    block := (m,k,o,b,p,j,l) :: block
    size := size+1
    if size == 128 then
      result := block.reverse :: result
      block := []
      size := 0
  if size > 0 then result := block.reverse :: result
  return toExpr result.reverse

set_option maxRecDepth 100000
set_option maxHeartbeats 250000000

private noncomputable def sample : List (List Sample) :=
  peakRows% (include_str "../../docs/llrr_lap_range_evidence/peaks.csv")
    againstOutward (include_str "../../docs/llrr_lap_range_evidence/outward.csv")

theorem measurements :
    sample.all (fun rows => rows.all (fun (_,s,o,b,p,j,l) =>
      b ≤ p && p ≤ o && p ≤ j && j ≤ l && p*p ≤ 33*s && 2*(j*j) ≤ 69*s)) = true := by
  decide +kernel

private def fails (j p o s : Nat) := decide (36*s < j*j + 9*((o-p)*(o-p)))

theorem one_round_test :
    sample.flatMap (fun rows =>
      (rows.filter fun (_,s,o,_,p,j,_) => fails j p o s).map Prod.fst) = [64,94,452] := by
  decide +kernel

theorem zero_round_test :
    sample.flatMap (fun rows =>
      (rows.filter fun (_,s,o,_,p,_,l) => fails l p o s).map Prod.fst) =
        [64,94,452,1434966,1802580,2538664] := by
  decide +kernel

theorem counts :
    (sample.map List.length).sum = 56598 ∧
    (sample.map fun rows => rows.countP fun (_,_,_,_,p,j,_) => p == j).sum = 38727 ∧
    (sample.map fun rows => rows.countP fun (_,_,o,_,p,_,_) => p == 0 && o > 0).sum = 347 := by
  constructor <;> decide +kernel

end TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges.Origin.Distance.Peak.Witness
