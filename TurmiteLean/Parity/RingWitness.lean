import TurmiteLean.Parity.RingCertificate

/-! The two-ended count is needed at a single opening area.
Use no second-ring count at any other opening. The older census
provides H, U and the first-ring size independently of this scan. -/
namespace TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges.Origin.Distance.Peak.ReturnBias.Record.Level.Survival.Older.Access.Ring.Witness

set_option maxHeartbeats 300000000
set_option maxRecDepth 100000

private abbrev Gap := Nat × Nat × Nat × Nat × Nat

open Lean Elab Term in
elab "ringGaps% " input:term : term => do
  let t ← elabTermEnsuringType input (mkConst ``String)
  let .lit (.strVal s) ← Meta.whnf t | throwError "expected CSV"
  let head :: rows := s.trimAsciiEnd.toString.splitOn "\n" | throwError "missing rows"
  unless head == "area,closing,sites32,H,offers,dark,empty_min,empty_max,close,both,excursion,union,origin,component,frontier,medium,outer" do
    throwError "wrong header"
  let mut blocks : List (List Gap) := []
  let mut block := []
  let mut prev := 0
  for row in rows do
    let some [m,_,_,h,_,_,_,_,_,_,_,u,_,_,b,_,z] := (row.splitOn ",").mapM String.toNat?
      | throwError "bad gap"
    unless m > prev do throwError "out of order"
    prev := m
    block := (m,h,u,b,z) :: block
    if block.length == 128 then
      blocks := block.reverse :: blocks
      block := []
  if !block.isEmpty then blocks := block.reverse :: blocks
  return toExpr blocks.reverse

private noncomputable def gaps : List (List Gap) :=
  ringGaps% (include_str "../../docs/llrr_lap_range_evidence/heavy.csv")

private def need : Gap → Bool
  | (_,h,u,_,_) => decide (u < h*h)

private def short : Gap → Bool
  | (_,h,u,b,_) => decide (max u b < h*h)

private def fits : Gap → Bool
  | (m,h,u,b,z) =>
    let extra := if m == 3830724 then Certificate.assignedCount else 0
    extra ≤ z && h*h ≤ max u (b+extra)

theorem census :
    (gaps.map List.length).sum = 26118 ∧
    (gaps.map fun b => b.countP need).sum = 719 ∧
    (gaps.flatMap fun b => b.filter short) = [(3830724,14,122,113,96)] ∧
    gaps.all (fun b => b.all fits) = true := by
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

-- area, H, U, B, outer ring, outward and either-direction contacts,
-- immediate returns, corner and bay subtotals, corner visits and crossings,
-- number of corners and longest same-site streaks
private abbrev Counts :=
  Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat

open Lean Elab Term in
elab "ringCounts% " input:term : term => do
  let t ← elabTermEnsuringType input (mkConst ``String)
  let .lit (.strVal s) ← Meta.whnf t | throwError "expected CSV"
  let head :: rows := s.trimAsciiEnd.toString.splitOn "\n" | throwError "missing rows"
  unless head == "area,opening,closing,H,U,B,outer,depart,instant,lateral,deep,foreign,unfinished,direct,edges,direct_sites,first_sites,complete_sites,out_sites,in_sites,either_sites,visits,corners,corner_visits,corner_back,through,idle,corner_streak,bays,bay_visits,bay_back,streak" do
    throwError "wrong header"
  let mut data : List Counts := []
  let mut prev := 0
  for row in rows do
    let some [m,_,_,h,u,b,z,_,r,_,_,_,_,_,_,_,_,_,o,_,e,_,c,n,x,t,_,j,_,_,y,k] :=
      (row.splitOn ",").mapM String.toNat? | throwError "bad row"
    unless m > prev do throwError "out of order"
    prev := m
    if u < h*h then data := (m,h,u,b,z,o,e,r,x,y,n,t,c,j,k) :: data
  return toExpr data.reverse

private def scan : List Counts :=
  ringCounts% (include_str "../../docs/llrr_lap_range_evidence/ring_turns.csv")

private def valid : Counts → Bool
  | (_,h,_,b,z,o,e,r,x,y,n,t,c,j,k) =>
    o ≤ e && e ≤ z && h*h ≤ b+e && r == x+y && n ≤ 2*t+2*c && 2*t ≤ n+2*c && j ≤ 2 && k ≤ 32

private def oneWay : Counts → Bool
  | (_,h,_,b,_,o,_,_,_,_,_,_,_,_,_) => decide (b+o < h*h)

private def relevant : Counts → Gap
  | (m,h,u,b,z,_,_,_,_,_,_,_,_,_,_) => (m,h,u,b,z)

private def fullRun : Counts → Bool
  | (_,_,_,_,_,_,_,_,_,_,_,_,_,_,k) => k == 32

theorem residual :
    scan.map relevant = (gaps.flatMap fun b => b.filter need) ∧
    scan.all valid = true ∧ (scan.filter oneWay).map Prod.fst = [3830724] ∧
    scan.countP fullRun = 352 := by
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

end TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges.Origin.Distance.Peak.ReturnBias.Record.Level.Survival.Older.Access.Ring.Witness
