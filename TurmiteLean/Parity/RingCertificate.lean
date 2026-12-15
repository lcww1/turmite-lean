import TurmiteLean.Parity.RingPorts
import TurmiteLean.Parity.HeavyWitness

/-! Check the two alternatives and an explicit choice for every
destination. The external replay supplies the clocks and cells.
A zero time means there is no qualifying site on that leg. -/
namespace TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges.Origin.Distance.Peak.ReturnBias.Record.Level.Survival.Older.Access.Ring.Certificate

set_option maxHeartbeats 200000000
set_option maxRecDepth 100000

private abbrev TripData := Nat × Nat × Nat × Cell × Nat × Cell

open Lean Elab Term in
elab "ringTrips% " input:term : term => do
  let t ← elabTermEnsuringType input (mkConst ``String)
  let .lit (.strVal s) ← Meta.whnf t | throwError "expected CSV"
  let head :: rows := s.trimAsciiEnd.toString.splitOn "\n" | throwError "missing trips"
  unless head == "area,start,stop,first,fx,fy,last,lx,ly" do throwError "wrong header"
  let mut trips : List TripData := []
  for row in rows do
    let some [m,b,e,u,x,y,v,z,w] := (row.splitOn ",").mapM String.toInt?
      | throwError "bad trip"
    unless m == 3830724 && b ≥ 0 && e ≥ 0 && u ≥ 0 && v ≥ 0 do throwError "bad clock"
    trips := (b.toNat,e.toNat,u.toNat,(x,y),v.toNat,(z,w)) :: trips
  return toExpr trips.reverse

open Lean Elab Term in
elab "ringRows% " input:term : term => do
  let t ← elabTermEnsuringType input (mkConst ``String)
  let .lit (.strVal s) ← Meta.whnf t | throwError "expected CSV"
  let head :: rows := s.trimAsciiEnd.toString.splitOn "\n" | throwError "missing choices"
  unless head == "x,y,one,two,chosen" do throwError "wrong header"
  let mut data : List (Row × Nat) := []
  for row in rows do
    let some [x,y,i,j,k] := (row.splitOn ",").mapM String.toInt? | throwError "bad choice"
    unless i ≥ 0 && j ≥ 0 && k ≥ 0 do throwError "negative index"
    data := (((x,y),(i.toNat,j.toNat)),k.toNat) :: data
  return toExpr data.reverse

private def trips : List TripData :=
  ringTrips% (include_str "../../docs/llrr_lap_range_evidence/ring_trips.csv")

private def choices : List (Row × Nat) :=
  ringRows% (include_str "../../docs/llrr_lap_range_evidence/ring_choices.csv")

private def ordered (prev : Nat) : List TripData → Bool
  | [] => true
  | (s,v,x,_,y,_)::ts =>
    prev ≤ s && s+1 < v && v < 50137015626 &&
    (x == 0 || (s+1 < x && x+1 < v)) && (y == 0 || (s+1 < y && y+1 < v)) &&
    (x == 0 || y == 0 || x ≤ y) && ordered v ts

private def ends (i : Nat) (z : Cell) : Bool :=
  match trips[i]? with
  | none => false
  | some (s,v,x,c,y,d) =>
    (x != 0 && x ≤ s+3 && z == c) || (y != 0 && v ≤ y+3 && z == d)

private def correct : Row × Nat → Bool
  | ((c,i,j),k) => ends i c && ends j c && (i == k || j == k)

/-- Number of independently assigned sites in the exceptional gap. -/
def assignedCount := choices.length

private def labels := choices.map (fun x => x.1.1)
private def chosen := choices.map Prod.snd
private def pairs := choices.map (fun x => x.1.2)

theorem assignment :
    trips.length = 1319 ∧ ordered 50136320123 trips = true ∧
    assignedCount = 89 ∧ labels.Nodup ∧ chosen.Nodup ∧ choices.all correct = true ∧
    (pairs.countP fun p => p.1 != p.2) = 88 ∧ 14*14 ≤ 113 + choices.length := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

/-- The options alone suffice even without using the supplied choices. -/
theorem capacity : ∃ xs, Select pairs xs ∧ xs.Nodup ∧ xs.length = 89 := by
  have cap : (slots pairs).all (fun id => decide ((slots pairs).count id ≤ 2)) = true := by
    decide +kernel
  have lim (id : Nat) : (slots pairs).count id ≤ 2 := by
    by_cases mem : id ∈ slots pairs
    · exact of_decide_eq_true (List.all_eq_true.mp cap id mem)
    · simp [List.count_eq_zero_of_not_mem mem]
  obtain ⟨xs,h,uniq⟩ := choose pairs lim
  exact ⟨xs,h,uniq,by rw [h.size]; decide +kernel⟩

open Lean Elab Term in
elab "ringFront% " input:term : term => do
  let t ← elabTermEnsuringType input (mkConst ``String)
  let .lit (.strVal s) ← Meta.whnf t | throwError "expected CSV"
  let head :: rows := s.trimAsciiEnd.toString.splitOn "\n" | throwError "missing sites"
  unless head == "area,x,y,mask,visits,back,leave,enter,other,streak,last" do
    throwError "wrong header"
  let mut sites : List Cell := []
  for row in rows do
    let some [m,x,y,_,_,_,_,_,_,_,_] := (row.splitOn ",").mapM String.toInt?
      | throwError "bad site"
    if m == 3830724 then sites := (x,y) :: sites
  return toExpr sites.reverse

private def front : List Cell :=
  ringFront% (include_str "../../docs/llrr_lap_range_evidence/ring_sites.csv")

private def missing (arrive : Bool) := (labels.filter fun z => !port front arrive z).length

/-- Even if every first-to-second edge of the chosen orientation
were used, it could not supply the 83 missing sites. -/
theorem port_obstruction :
    front.Nodup ∧ front.length = 113 ∧
    labels.all (fun z => port front true z || port front false z) = true ∧
    missing true = 21 ∧ missing false = 21 ∧
    113 + (96 - missing true) < 14*14 ∧ 113 + (96 - missing false) < 14*14 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

end TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges.Origin.Distance.Peak.ReturnBias.Record.Level.Survival.Older.Access.Ring.Certificate
