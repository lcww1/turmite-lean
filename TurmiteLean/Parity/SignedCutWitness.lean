import Lean.Elab.Term
import TurmiteLean.Parity.SignedCutSurplus

/-! Kernel arithmetic on the exported closed-plateau cut table. Its identification
with the blank walk, including the extrema at physical times, comes from replay. -/

namespace TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.Witness

private abbrev CutRow := Bool × Int × Int × Int × Int × Int × Int
-- Column-zero flag, right crossings, left crossings, tail, pairs, low, high.
private abbrev Table := List CutRow

open Lean Elab Term in
elab "cutTable% " source:term : term => do
  let term ← elabTermEnsuringType source (mkConst ``String)
  let .lit (.strVal s) ← Meta.whnf term | throwError "expected literal cut table"
  let head :: rows := s.trimAsciiEnd.toString.splitOn "\n" | throwError "empty table"
  unless head == "axis,coordinate,positive_right,positive_left,endpoint,tail,signed_pairs,prefix_min,prefix_max" do
    throwError "unexpected header"
  let mut result : Table := []
  let mut previous : Option (Nat × Int × Int) := none
  for row in rows do
    let axis :: fields := row.splitOn "," | throwError "empty cut row"
    unless axis == "column" || axis == "row" do throwError "invalid axis"
    let some [z,r,l,ep,u,p,lo,hi] := fields.mapM String.toInt? | throwError "invalid fields"
    unless ep == 0 && r >= 0 && l >= 0 do throwError "invalid closed-cut counts"
    let a : Nat := if axis == "column" then 0 else 1
    if let some (lastAxis,lastZ,lastRight) := previous then
      unless lastAxis < a || (lastAxis == a && lastZ < z) do throwError "unordered cut rows"
      if lastAxis == a && z == lastZ+1 then
        unless l == lastRight do throwError "adjacent cuts disagree"
      else
        unless l == 0 && lastRight == 0 do throwError "nonzero cut at coordinate gap"
    else unless l == 0 do throwError "nonzero first left cut"
    previous := some (a,z,r)
    result := (a == 0 && z == 0,r,l,u,p,lo,hi) :: result
  unless previous.any (fun row => row.2.2 == 0) do throwError "nonzero final right cut"
  return toExpr result.reverse

set_option maxRecDepth 80000 in
private def recorded : Table := cutTable% (include_str "../../docs/llrr_cut_surplus_evidence/plateau-cuts.csv")

structure Totals where
  cutVariation : Nat := 0
  tailVariation : Nat := 0
  shared : Nat := 0
  pairs : Nat := 0
  ranges : Nat := 0
  columnZero : Option (Int × Int × Int × Int) := none
  deriving DecidableEq

def recordedTotals : Option Totals :=
  recorded.foldlM (init := ({} : Totals)) fun acc (central,r,l,u,p,lo,hi) => do
    let g := r-l
    guard (2*p == g-u && lo ≤ min 0 g && max 0 g ≤ hi)
    if central then guard acc.columnZero.isNone
    return { cutVariation := acc.cutVariation + g.natAbs, tailVariation := acc.tailVariation + u.natAbs,
             shared := acc.shared + overlap g u, pairs := acc.pairs + p.natAbs,
             ranges := acc.ranges + (hi-lo).natAbs,
             columnZero := if central then some (r,l,u,p) else acc.columnZero }

set_option maxRecDepth 80000 in
set_option maxHeartbeats 16000000 in
theorem recorded_plateau_balance :
    recordedTotals = some ⟨1064450,58682,34221,527345,1249020,some (275506,275559,23,-38)⟩ ∧
      2*527345 + 2*34221 = 1064450 + 58682 ∧ 527345 ≤ 2*2538664 := by decide +kernel

end TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.Witness
