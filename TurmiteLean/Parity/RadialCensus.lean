import Lean
import TurmiteLean.Parity.RadialQuota

/-! Kernel arithmetic on externally computed envelopes. A row records
a fixed demand, how often it occurs and the smallest supplies in its
class. Enumeration and the minima themselves come from the replays. -/
namespace TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges.Origin.Distance.Excursion.Radial

set_option maxHeartbeats 200000000
set_option maxRecDepth 60000

-- area, sites, O, visible
private abbrev Early := Nat × Nat × Nat × Nat
-- group type (0 gap, 1 band), units, multiplicity, least full,
-- least visible, opening area and band attaining least visible
private abbrev Minimum := Nat × Nat × Nat × Nat × Nat × Nat × Nat

open Lean Elab Term in
elab "earlyRows% " input:term : term => do
  let t ← elabTermEnsuringType input (mkConst ``String)
  let .lit (.strVal s) ← Meta.whnf t | throwError "CSV expected"
  let head :: lines := s.trimAsciiEnd.toString.splitOn "\n" | throwError "empty"
  unless head == "area,sites,O,visible" do throwError "early columns"
  let mut rows : List Early := []
  for line in lines do
    let some [m,s,o,v] := (line.splitOn ",").mapM String.toNat? | throwError "early data"
    rows := (m,s,o,v)::rows
  return toExpr rows.reverse

open Lean Elab Term in
elab "envelopeRows% " input:term : term => do
  let t ← elabTermEnsuringType input (mkConst ``String)
  let .lit (.strVal s) ← Meta.whnf t | throwError "CSV expected"
  let head :: lines := s.trimAsciiEnd.toString.splitOn "\n" | throwError "empty"
  unless head == "kind,units,cases,sites,visible,area,band" do throwError "envelope columns"
  let mut rows : List Minimum := []
  for line in lines do
    let some [k,o,n,s,v,m,b] := (line.splitOn ",").mapM String.toNat? | throwError "bad data"
    rows := (k,o,n,s,v,m,b)::rows
  return toExpr rows.reverse

private noncomputable def early : List Early :=
  earlyRows% (include_str "../../docs/llrr_lap_range_evidence/radial_early.csv")

private noncomputable def minima : List Minimum :=
  envelopeRows% (include_str "../../docs/llrr_lap_range_evidence/radial_minima.csv")

private def valid : Minimum → Bool
  | (k,o,n,s,v,m,_) =>
    0 < o && 0 < n && k ≤ 1 && 55776 < m && v ≤ s && 77*o ≤ v &&
      (k == 1 || o*o ≤ 40*s)

private noncomputable def countAt (kind cutoff : Nat) :=
  (minima.map fun (k,o,n,_) => if k == kind && o ≥ cutoff then n else 0).sum

private noncomputable def unitsAt (kind : Nat) :=
  (minima.map fun (k,o,n,_) => if k == kind then n*o else 0).sum

private noncomputable def smallMiss :=
  early.filter fun (_,s,o,_) => s < 64*o

theorem initial_census :
    early.length = 1244 ∧
    early.all (fun (m,s,o,v) => 0 < o && m ≤ 55776 && v ≤ s && o*o ≤ 40*s) = true ∧
    smallMiss.length = 137 ∧
    (smallMiss.map Prod.fst).getLast? = some 55776 ∧
    (early.filter fun (_,s,o,v) => 64*o ≤ s && v < 64*o).map Prod.fst = [5600,5758,40058] ∧
    (early.map fun r => r.2.2.1).sum = 42504 := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem envelope_census :
    minima.length = 3289 ∧
    minima.all valid = true ∧
    countAt 0 1 = 117474 ∧ countAt 1 1 = 232431 ∧ countAt 1 12 = 80801 ∧
    unitsAt 0 = 7891157 ∧ unitsAt 1 = 7891157 ∧
    (minima.filter fun (k,o,_,_,v,_,_) => k == 1 && v < 78*o).map
      (fun (_,o,_,_,v,m,b) => (m,b,o,v)) = [(85144,0,567,44133)] := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

end TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges.Origin.Distance.Excursion.Radial
