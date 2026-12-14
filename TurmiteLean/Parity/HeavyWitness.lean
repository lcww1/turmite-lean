import TurmiteLean.Parity.HeavyBudget
import TurmiteLean.Parity.OlderWitness

/-! Finite arithmetic on the measured heavy rows. Walk extraction,
component searches, and the counts supplied by both C++ replays are
external to these kernel checks. -/
namespace TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges.Origin.Distance.Peak.ReturnBias.Record.Level.Survival.Older.Access.Witness

-- opening area, light area, H, forced dark, closing area, both ends,
-- excursion area, whole pieces, origin count, first ring, medium, second ring
private abbrev Sample :=
  Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat

set_option maxRecDepth 100000
set_option maxHeartbeats 400000000

open Lean Elab Term in
elab "heavyRows% " input:term : term => do
  let t ← elabTermEnsuringType input (mkConst ``String)
  let .lit (.strVal s) ← Meta.whnf t | throwError "expected CSV"
  let head :: rows := s.trimAsciiEnd.toString.splitOn "\n" | throwError "missing rows"
  unless head == "area,closing,sites32,H,offers,dark,empty_min,empty_max,close,both,excursion,union,origin,component,frontier,medium,outer" do
    throwError "wrong header"
  let mut blocks : List (List Sample) := []
  let mut chunk := []
  let mut prev := 0
  let mut clock := 0
  let mut n := 0
  for row in rows do
    let some [m,c,s,h,k,g,d,e,x,y,a,u,o,_,b,r,z] := (row.splitOn ",").mapM String.toNat?
      | throwError "bad counts"
    unless m > prev && c > clock && c < 120000000000 && d ≤ e && e ≤ h && g ≤ h && h ≤ k do
      throwError "bad order or demand"
    prev := m
    clock := c
    chunk := (m,s,h,d,x,y,a,u,o,b,r,z) :: chunk
    n := n+1
    if n == 128 then
      blocks := chunk.reverse :: blocks
      chunk := []
      n := 0
  if n > 0 then blocks := chunk.reverse :: blocks
  return toExpr blocks.reverse

private noncomputable def rows : List (List Sample) :=
  heavyRows% (include_str "../../docs/llrr_lap_range_evidence/heavy.csv")

private def check : Sample → Bool
  | (_,s,h,d,x,y,a,u,o,b,r,z) =>
    0 < h && d ≤ h && x ≤ y && y ≤ u && a ≤ u && u ≤ s && b+z ≤ s &&
    32 < o && b == r && (h < 24 || h*h ≤ a) && h*h ≤ max u (b+z)

private def shortExact : Sample → Bool
  | (_,_,h,_,_,_,a,_,_,b,_,_) => decide (max a b < h*h)

private def shortWhole : Sample → Bool
  | (_,_,h,_,_,_,_,u,_,b,_,_) => decide (max u b < h*h)

private def misses (test : Sample → Bool) (bs : List (List Sample)) :=
  bs.flatMap fun block => (block.filter test).map Prod.fst

theorem census :
    (rows.map List.length).sum = 26118 ∧
    (rows.map fun block => (block.map fun r => r.2.2.1).sum).sum = 403823 ∧
    rows.all (fun block => block.all check) = true ∧
    misses shortExact rows = [2398142,3830724] ∧
    misses shortWhole rows = [3830724] := by
  refine ⟨?_,?_,?_,?_,?_⟩ <;> decide +kernel

-- The two sets in the maximum can overlap. Even their measured union
-- can be too small. Read the actual joint size from the second replay.
open Lean Elab Term in
elab "jointRow% " input:term : term => do
  let t ← elabTermEnsuringType input (mkConst ``String)
  let .lit (.strVal s) ← Meta.whnf t | throwError "expected CSV"
  let head :: rows := s.trimAsciiEnd.toString.splitOn "\n" | throwError "missing examples"
  unless head == "area,opening,closing,sites,H,groups,offers,active,dark,light_visits,interval_visits,empty_min,empty_max,sites32,close,open,both,three,excursion,union,medium,with_rim,hull_rim,lit,external,covered,paid,width,crossings" do
    throwError "wrong examples"
  let [row] := rows.filter (fun r => r.startsWith "3830724,") | throwError "expected one case"
  let some [_,_,_,_,h,_,_,_,_,_,_,_,_,s,_,_,_,_,a,u,b,j,k,_,_,_,_,_,_] :=
    (row.splitOn ",").mapM String.toNat? | throwError "bad example"
  return toExpr (h,s,a,u,b,j,k)

private def exampleRow : Nat × Nat × Nat × Nat × Nat × Nat × Nat :=
  jointRow% (include_str "../../docs/llrr_lap_range_evidence/heavy_cases.csv")

theorem joint_shortfall :
    exampleRow = (14,360878,103,122,113,162,171) ∧
    exampleRow.2.2.2.2.2.2 < exampleRow.1 * exampleRow.1 ∧
    exampleRow.1 * exampleRow.1 ≤ exampleRow.2.1 := by decide +kernel

end TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges.Origin.Distance.Peak.ReturnBias.Record.Level.Survival.Older.Access.Witness
