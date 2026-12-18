import Lean
import TurmiteLean.Parity.HeightTrigger

/-! Arithmetic on the clocks from the tightest observed prefix up to
the first population which would pay for another unit. The trajectory
and measurements themselves are external. -/
namespace TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges.Origin.Distance.Excursion.Radial.Central.Heights

set_option maxHeartbeats 50000000
set_option maxRecDepth 20000

-- Tick, new site, pending outward, score increment, tolerance,
-- score before the step, low before the step, current line height.
private abbrev Row := Int × Int × Int × Int × Int × Int × Int × Int

open Lean Elab Term in
elab "heightWindow% " input:term : term => do
  let t ← elabTermEnsuringType input (mkConst ``String)
  let .lit (.strVal s) ← Meta.whnf t | throwError "expected CSV"
  let head :: lines := s.trimAsciiEnd.toString.splitOn "\n" | throwError "empty"
  unless head == "tick,x,y,d,axis,index,first,central,pending_out,step,b,score,low,H,if_plus,sites" do
    throwError "unexpected header"
  let mut result : List Row := []
  for line in lines do
    let some [tick,_,_,_,_,_,newSite,_,pending,step,b,f,low,h,_,_] :=
      (line.splitOn ",").mapM String.toInt? | throwError "bad row"
    result := (tick,newSite,pending,step,b,f,low,h)::result
  return toExpr result.reverse

private noncomputable def window : List Row :=
  heightWindow% (include_str "../../docs/llrr_lap_range_evidence/height_window.csv")

private def margin : Row → Int
  | (_,_,_,_,b,f,low,h) => min b (low + 2*b) + h - f

theorem window_check :
    window.map Prod.fst = (List.range 424).map (fun (i : Nat) => ((i:Int)+6088318)) ∧
    window.countP (fun (_,fresh,_) => fresh == 1) = 54 ∧
    window.countP (fun (_,_,pending,_) => pending == 1) = 77 ∧
    window.countP (fun (_,_,_,step,_) => step == 1) = 36 ∧
    window.all (fun r => decide (1 ≤ margin r)) = true ∧
    (window.filter fun (_,_,_,step,_) => step == 1).all
      (fun r => decide (4 ≤ margin r)) = true := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

end TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges.Origin.Distance.Excursion.Radial.Central.Heights
