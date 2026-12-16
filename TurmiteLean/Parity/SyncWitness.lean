import TurmiteLean.Parity.SyncPlan
import TurmiteLean.Parity.RingWitness

/-! Kernel arithmetic on the recorded schedules. The walk-to-table
correspondence is external. The physical conclusion below states its
inputs explicitly and does not assume the inequality on H. -/
namespace TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges.Origin.Distance.Peak.ReturnBias.Record.Level.Survival.Older.Access.Ring.Sync.Witness

set_option maxHeartbeats 240000000
set_option maxRecDepth 80000

private abbrev Raw := Nat × Cell × Cell × Nat × Nat × Nat ×
  List (Nat × Nat × Nat × Nat × Nat)

open Lean Elab Term in
elab "syncPlan% " input:term : term => do
  let t ← elabTermEnsuringType input (mkConst ``String)
  let .lit (.strVal s) ← Meta.whnf t | throwError "expected CSV"
  let head :: rows := s.trimAsciiEnd.toString.splitOn "\n" | throwError "missing rows"
  unless head == "kind,x,y,reads,group,bx,by,d,word,out,samples" do throwError "wrong header"
  let mut data : List Raw := []
  for row in rows do
    let cells := row.splitOn ","
    let some [kind,x,y,m,_,u,v,d,w,f] := (cells.take 10).mapM String.toInt?
      | throwError "bad row"
    unless cells.length == 11 && 0 ≤ kind && kind ≤ 2 && 0 < m && m ≤ 32 &&
        0 ≤ d && d ≤ 3 && 0 ≤ w && w ≤ 1 && 0 ≤ f && f ≤ 1 do throwError "bad field"
    let mut points := []
    for stamp in (cells.getLast?.getD "").splitOn "|" do
      let some [a,b,c,i,j] := (stamp.splitOn ":").mapM String.toNat? | throwError "bad stamp"
      unless 50136320123 ≤ a && a ≤ c && c+2 ≤ b && b < 50137015626 &&
          (kind == 0 || c+3 ≤ b) && i < 32 && j < 32 do throwError "outside trip"
      points := (a,b,c,i,j)::points
    data := (kind.toNat,(x,y),(u,v),d.toNat,w.toNat,f.toNat,points.reverse)::data
  return toExpr data.reverse

private def decode : Raw → Row
  | (kind,z,x,d,w,f,samples) =>
    let dir := match d with
      | 0 => Side.north
      | 1 => Side.east
      | 2 => Side.south
      | _ => Side.west
    (kind,z,x,dir,if w = 0 then .left else .right,f == 1,
      samples.map fun (s,v,t,i,j) => (s,v,t,increment i,increment j))

def plan : List Row :=
  (syncPlan% (include_str "../../docs/llrr_lap_range_evidence/sync_plan.csv")).map decode

theorem checked : Valid plan := by
  unfold Valid
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

theorem counts :
    (plan.countP fun r => r.1 == 0) = 41 ∧
    (plan.countP fun r => r.1 == 1) = 40 ∧
    (plan.countP fun r => r.1 == 2) = 2 ∧
    plan.length = 83 ∧ 113 + plan.length = 14*14 := by
  refine ⟨?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem exceptional (σ : SymbolField) (a n : Nat)
    (data : ∀ r ∈ plan, Input σ a n r)
    (first : (ring σ a n false).length = 113) :
    (∃ xs, Assigned σ a n (plan.map item) xs ∧ xs.Nodup ∧ xs.length = 83) ∧
    14*14 ≤ (ring σ a n false).length + (ring σ a n true).length := by
  obtain ⟨⟨xs,leg,nd,size⟩,area⟩ := certified σ a n plan data checked
  have len := counts.2.2.2.1
  exact ⟨⟨xs,leg,nd,size.trans len⟩,by omega⟩

private abbrev Counts := Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat ×
  Nat × Nat × Nat × Nat × Nat × Nat

open Lean Elab Term in
elab "syncRows% " input:term : term => do
  let t ← elabTermEnsuringType input (mkConst ``String)
  let .lit (.strVal s) ← Meta.whnf t | throwError "expected CSV"
  let head :: rows := s.trimAsciiEnd.toString.splitOn "\n" | throwError "missing rows"
  unless head == "area,opening,closing,H,U,B,outer,used,visits,same,flip,single,open,two,straight,both,one,miss,duplex,dual_visits,dual_legs,busy,legs,complete,repeat,reverse,peak,forced,upper,balanced,direct,middle,short_sites,pair_sites,forced_sites" do throwError "bad header"
  let mut data : List Counts := []
  let mut prev := 0
  for row in rows do
    let some [m,_,_,h,u,b,z,e,c,a,d,l,_,f,g,t,y,j,_,_,_,k,p,_,i,r] :=
      ((row.splitOn ",").take 26).mapM String.toNat? | throwError "bad row"
    unless prev < m && f == g do throwError "order or shape"
    prev := m
    if u < h*h then data := (m,h,b,z,e,c,a,d,l,f,t,y,j,k,p,i+r)::data
  return toExpr data.reverse

private def data : List Counts :=
  syncRows% (include_str "../../docs/llrr_lap_range_evidence/sync_scan.csv")

private def valid : Counts → Bool
  | (m,h,b,z,e,c,a,d,l,f,t,y,j,k,p,q) =>
    let extra := if m == 3830724 then plan.length else 0
    c == e+a+d+l && f == t+y+j && p == k+q && extra ≤ z && h*h ≤ b+extra

theorem residual :
    data.length = 719 ∧ data.all valid = true ∧
    (data.filter fun r => r.2.2.1 < r.2.1*r.2.1).map Prod.fst = [3830724] := by
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

end TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges.Origin.Distance.Peak.ReturnBias.Record.Level.Survival.Older.Access.Ring.Sync.Witness
