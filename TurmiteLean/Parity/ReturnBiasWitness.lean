import Lean.Elab.Term
import TurmiteLean.Parity.PeakWitness
import TurmiteLean.Parity.ReturnMatching

/-! Imported numbers for all completed return gaps at the previous
horizon. The trajectory and the extraction of the per-line minima
are external to Lean. -/
namespace TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges.Origin.Distance.Peak.ReturnBias.Witness

-- area, light sites, boundary, cost at twice tolerance, cost at line size,
-- count of lines needing more than their size, outward count, one-round slack
private abbrev Row := Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat

open Lean Elab Term in
elab "biasRows% " raw:term " peaksFrom " peaks:term " lightFrom " light:term : term => do
  let read (src : Syntax) : TermElabM (List String) := do
    let t ← elabTermEnsuringType src (mkConst ``String)
    let .lit (.strVal s) ← Meta.whnf t | throwError "expected CSV data"
    return s.trimAsciiEnd.toString.splitOn "\n"
  let hd :: rows ← read raw | throwError "missing boundary counts"
  let hp :: ps ← read peaks | throwError "missing peaks"
  let hl :: ls ← read light | throwError "missing light sites"
  unless hd == "area,L,c2,cs,overS" && hp == "area,boundary,peak,adjacent,lap_bound" &&
      hl == "area,sites,O,sites32,retreat32" && rows.length == ps.length &&
      rows.length == ls.length do throwError "wrong census tables"
  let mut last := 0
  let mut result : List (List Row) := []
  let mut block := []
  let mut size := 0
  for r in rows, x in ps, y in ls do
    let some [m,l,t,c,k] := (r.splitOn ",").mapM String.toNat? | throwError "bad boundary row"
    let some [a,b,p,j,_] := (x.splitOn ",").mapM String.toNat? | throwError "bad peak row"
    let some [z,_,o,s] := ((y.splitOn ",").take 4).mapM String.toNat? | throwError "bad sites row"
    unless last < m && m == a && m == z && l == b && p ≤ j && p ≤ o do
      throwError "different records at {m}"
    last := m
    block := (m,s,l,t,c,k,o,j-p) :: block
    size := size+1
    if size == 128 then
      result := block.reverse :: result
      block := []
      size := 0
  if size > 0 then result := block.reverse :: result
  return toExpr result.reverse

set_option maxRecDepth 100000
set_option maxHeartbeats 250000000

private noncomputable def sample : List (List Row) :=
  biasRows% (include_str "../../docs/llrr_lap_range_evidence/return_bias.csv")
    peaksFrom (include_str "../../docs/llrr_lap_range_evidence/peaks.csv")
    lightFrom (include_str "../../docs/llrr_lap_range_evidence/outward.csv")

theorem boundary_test :
    (sample.map List.length).sum = 56598 ∧
    sample.all (fun rows => rows.all fun (_,s,l,t,c,k,o,_) =>
      k == 0 && l == c && l ≤ t && t ≤ o && l*l ≤ 30*s) = true := by
  constructor <;> decide +kernel

theorem carry_test :
    sample.flatMap (fun rows =>
      (rows.filter fun (_,s,_,t,_,_,_,_) => decide (30*s < t*t)).map Prod.fst) = [64] := by
  decide +kernel

theorem remainder_test :
    sample.flatMap (fun rows => (rows.filter fun (_,s,_,t,_,_,o,e) =>
      let d := o+e-t
      decide (2*s < 3*(d*d))).map Prod.fst) = [94,290,452,528,796,832] := by
  decide +kernel

end TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges.Origin.Distance.Peak.ReturnBias.Witness
