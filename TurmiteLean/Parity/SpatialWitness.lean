import Lean.Elab.Term
import TurmiteLean.Parity.SpatialObstruction
import TurmiteLean.Parity.SpatialPartition

/-! Finite arithmetic on the recorded long gaps. The physical origin of the
numbers and the interval optimizations are checked separately by replay. -/

namespace TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges.SpatialWitness

-- m, s, C, predecessor, best per-line fixed 16 offset, unshifted 16,
-- unshifted 32, centred 32, individual sites, chosen limit-15 cost.
private abbrev Row := Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat
-- m, s, C, unshifted 16, centred 32, adaptive 14, 15, 16, opposition, timing.
private abbrev Adaptive := Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat

open Lean Elab Term in
elab "spatialRows% " source:term " andCuts " cuts:term " andGrid " grid:term : term => do
  let read (input : Syntax) : TermElabM (List String) := do
    let t ← elabTermEnsuringType input (mkConst ``String)
    let .lit (.strVal s) ← Meta.whnf t | throwError "expected a CSV string"
    return s.trimAsciiEnd.toString.splitOn "\n"
  let header :: rows ← read source | throwError "no spatial census"
  let names (w : Nat) := (List.range w).map fun i => s!"w{w}_{i}"
  unless header.splitOn "," == ["opening","area","sites","C","site_ranges",
      "predecessor_ranges","line_min_16"] ++ names 16 ++ ["line_min_32"] ++ names 32 do
    throwError "wrong spatial schema"
  let cutHeader :: more ← read cuts | throwError "no partition census"
  unless cutHeader.splitOn "," == ["opening","area","allowance","C","w16_0",
      "central_merge","w32_16"] ++ ((List.range 16).map fun i => s!"optimal_{i+1}") ++
      ["opposition","timing"] do
    throwError "wrong partition schema"
  let "opening,area,allowance,C,w15_7" :: remaining ← read grid
    | throwError "missing or invalid remaining grid schema"
  let mut grids := remaining
  let mut data : List Row := []
  let mut adaptive : List Adaptive := []
  let mut rest := more
  for row in rows do
    let some xs := (row.splitOn ",").mapM String.toNat? | throwError "invalid spatial row"
    unless xs.length == 56 do throwError "wrong spatial length"
    let a := xs[0]!
    let m := xs[1]!
    let s := xs[2]!
    let c := xs[3]!
    let fixed := xs[7]!
    let centre := xs[40]!
    let sites := xs[4]!
    let mut price := sites
    if m > 94 && fixed > 2*(m-s) then
      let next :: tail := rest | throwError "missing adaptive row"
      let some ys := (next.splitOn ",").mapM String.toNat? | throwError "invalid adaptive row"
      unless ys.length == 25 && ys.take 5 == [a,m,2*(m-s),c,fixed] && ys[6]! == centre do
        throwError "partition row mismatch"
      adaptive := (m,s,c,fixed,centre,ys[20]!,ys[21]!,ys[22]!,ys[23]!,ys[24]!) :: adaptive
      price := ys[21]!
      rest := tail
    else if m > 94 && sites > 2*(m-s) then
      let next :: tail := grids | throwError "missing grid row"
      let some [clock,area,cap,whole,cost] := (next.splitOn ",").mapM String.toNat?
        | throwError "invalid grid row"
      unless clock == a && area == m && cap == 2*(m-s) && whole == c do
        throwError "grid row mismatch"
      price := cost
      grids := tail
    data := (m,s,c,xs[5]!,xs[6]!,fixed,xs[24]!,centre,sites,price) :: data
  unless grids.isEmpty do throwError "extra grid rows"
  unless rest.isEmpty do throwError "extra adaptive rows"
  return toExpr (data.reverse,adaptive.reverse)

set_option maxRecDepth 160000 in
set_option maxHeartbeats 15000000 in
private noncomputable def recorded : List Row × List Adaptive :=
  spatialRows% (include_str "../../docs/llrr_lap_range_evidence/spatial.csv")
    andCuts (include_str "../../docs/llrr_lap_range_evidence/partitions.csv")
    andGrid (include_str "../../docs/llrr_lap_range_evidence/remaining15.csv")

noncomputable def overspends (f : Row → Nat) : List Nat :=
  (recorded.1.filter (fun r => 2*(r.1-r.2.1) < f r)).map Prod.fst

private def small : List Nat := [16,34,64,94]

set_option maxRecDepth 160000 in
set_option maxHeartbeats 25000000 in
theorem recorded_spatial_bounds : recorded.1.length = 2842 ∧
    recorded.1.all (fun (m,s,c,p,l,u,_,b,sites,price) =>
      s ≤ m && c ≤ p && c ≤ l && l ≤ u && c ≤ b && b ≤ u && u ≤ sites &&
        c ≤ price && price ≤ sites && (sites > 2*(m-s) || price == sites)) = true ∧
    (overspends (fun (_,_,_,p,_,_,_,_,_,_) => p)).length = 4+69 ∧
    overspends (fun (_,_,_,_,l,_,_,_,_,_) => l) = small ++ [430988] ∧
    overspends (fun (_,_,_,_,_,_,z,_,_,_) => z) = small ++ [400,1682,59300,430988] ∧
    overspends (fun (_,_,_,_,_,_,_,b,_,_) => b) = small ∧
    overspends (fun (_,_,_,_,_,_,_,_,_,price) => price) = small ∧
    (overspends (fun (_,_,_,_,_,_,_,_,sites,_) => sites)).length = 4+89 := by decide +kernel

set_option maxRecDepth 160000 in
set_option maxHeartbeats 20000000 in
theorem recorded_adaptive_bounds :
    let failed := (recorded.1.filter (fun (m,s,_,_,_,u,_,_,_,_) => 94 < m && 2*(m-s) < u)).map
      (fun (m,s,c,_,_,u,_,b,_,price) => (m,s,c,u,b,price))
    failed = recorded.2.map (fun (m,s,c,u,b,_,y,_,_,_) => (m,s,c,u,b,y)) ∧
    recorded.2.length = 9 ∧
    recorded.2.all (fun (m,s,c,u,b,x,y,z,o,r) =>
      u == b+o+r && c ≤ z && z ≤ y && y ≤ x && y ≤ 2*(m-s)) = true ∧
    (recorded.2.filter (fun (m,s,_,_,_,x,_,_,_,_) => 2*(m-s) < x)).map Prod.fst = [430988] ∧
    (430988,313811,115112,279384,212917,234841,229939,225413,30920,35547) ∈ recorded.2 := by
  constructor <;> decide +kernel

end TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges.SpatialWitness
