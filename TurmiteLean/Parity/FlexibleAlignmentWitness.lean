import Lean.Elab.Term
import TurmiteLean.Parity.FlexibleAlignment

/-! The kernel checks the arithmetic on the 3,127 exported line records. The
identification of those records with the late blank orbit is by replay. -/

namespace TurmiteLean.Parity.PairedDepartureBudget.VisitOrder.Witness

-- Keep the CSV inspectable and turn its decimal fields into ordinary Lean literals.
private abbrev Row := Nat × Nat × Nat × Nat × Nat × Nat
private abbrev Table := List Row

open Lean Elab Term in
elab "alignmentTable% " source:term : term => do
  let term ← elabTermEnsuringType source (mkConst ``String)
  let .lit (.strVal s) ← Meta.whnf term | throwError "expected literal line table"
  let header := "axis,coordinate,failures,positive,changes_even,changes_odd,same_inside_lap,same_across_laps"
  let head :: rows := s.trimAsciiEnd.toString.splitOn "\n" | throwError "empty line table"
  unless head == header do throwError "unexpected line-table header"
  let mut result : Table := []
  let mut previous : Option (Nat × Int) := none
  for row in rows do
    let [axis, coord, n, pos, even, odd, intra, inter] := row.splitOn "," | throwError "invalid line record"
    unless axis == "column" || axis == "row" do throwError "invalid axis"
    let some c := coord.toInt? | throwError "invalid coordinate"
    let k := (if axis == "column" then 0 else 1, c)
    if let some (prevAxis,prevCoord) := previous then
      unless prevAxis < k.1 || (prevAxis == k.1 && prevCoord < k.2) do throwError "unordered line keys"
    previous := some k
    let some [a,b,c,d,e,f] := [n,pos,even,odd,intra,inter].mapM String.toNat?
      | throwError "invalid count"
    result := (a,b,c,d,e,f) :: result
  return toExpr result.reverse

set_option maxRecDepth 60000 in
private def recorded : Table := alignmentTable% (include_str "../../docs/llrr_flexible_alignment_evidence/plateau-lines.csv")

private structure Counts where
  lines : Nat := 0
  raw : Nat := 0
  flexible : Nat := 0
  surplus : Nat := 0
  withinLap : Nat := 0
  acrossLaps : Nat := 0
  imbalance : Nat := 0
  deriving DecidableEq

private def counts (rows : Table) : Option Counts := do
  rows.foldlM (init := ({} : Counts)) fun acc (n,pos,u,v,within,across) => do
    guard (0 < n && pos ≤ n && 2*u ≤ n && 2*v ≤ n-1 && 1+within+across+u+v == n)
    let neg := n-pos
    return { lines := acc.lines+1, raw := acc.raw+n, flexible := acc.flexible+(n-2*max u v),
             surplus := acc.surplus+(max pos neg-min pos neg), withinLap := acc.withinLap+within,
             acrossLaps := acc.acrossLaps+across, imbalance := acc.imbalance+(max u v-min u v) }

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private theorem recorded_counts : counts recorded =
    some ⟨3127, 13400979, 6132395, 527345, 4985580, 1209299, 65611⟩ := by decide +kernel

def recordedCosts : Option (Nat × Nat) :=
  (counts recorded).map (fun c => (c.flexible,c.surplus))

/-- The exported plateau table exceeds the flexible budget by 1,055,067 pairs.
The signed surplus in the same table is below the budget. -/
theorem recorded_alignment_obstruction :
    recordedCosts = some (6132395,527345) ∧
      6132395 = 2*2538664 + 1055067 ∧ 527345 ≤ 2*2538664 := by
  rw [recordedCosts,recorded_counts]
  decide

end TurmiteLean.Parity.PairedDepartureBudget.VisitOrder.Witness
