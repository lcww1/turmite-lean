import Lean.Elab.Term
import TurmiteLean.Parity.OriginGeometry
import TurmiteLean.Parity.OriginMirror

/-! Kernel arithmetic on the origin replay. The numerical interval minima,
physical trajectory and gap selection are replay data. -/

namespace TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges.Origin.Witness

-- m, s, C, singleton, returns, gate south, north pairs, south pairs, -low, high
private abbrev Row := Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat
-- opening area, touched sites, returns, gate south, C
private abbrev Key := Nat × Nat × Nat × Nat × Nat
-- core, core axis, narrower exterior, wider exterior
private abbrev Region := Nat × Nat × Nat × Nat
-- regions at 23, 24, 40, 64, 128 and 256
private abbrev Entry := Key × Region × Region × Region × Region × Region × Region

set_option synthInstance.maxSize 512 in
open Lean Elab Term in
elab "originRows% " axis:term " against " previous:term " usingCores " table:term : term => do
  let read (input : Syntax) : TermElabM (List String) := do
    let t ← elabTermEnsuringType input (mkConst ``String)
    let .lit (.strVal s) ← Meta.whnf t | throwError "expected a CSV string"
    return s.trimAsciiEnd.toString.splitOn "\n"
  let "opening,area,sites,returns,gate_south,north_pairs,south_pairs,axis_lo,axis_hi,C" :: rows ←
    read axis | throwError "bad axis table"
  let header :: spatial ← read previous | throwError "missing spatial table"
  unless (header.splitOn ",").take 5 == ["opening","area","sites","C","site_ranges"] &&
      spatial.length == rows.length do throwError "bad spatial header or length"
  let head :: cores ← read table | throwError "missing core table"
  unless head.splitOn "," == ["opening","area","sites","radius","core","core_axis"] ++
      ((List.range 14).map fun i => s!"outside_{i+1}") do throwError "bad core header"
  let mut main : List Row := []
  let mut detail : List Entry := []
  let mut rest := cores
  for row in rows, prior in spatial do
    let some [a,m,s,r,g,p,q,lo,hi,c] := (row.splitOn ",").mapM String.toInt?
      | throwError "invalid row"
    let some [clock,area,sites,total,single] := ((prior.splitOn ",").take 5).mapM String.toNat?
      | throwError "invalid prior row"
    unless a == clock && m == area && s == sites && c == total &&
        lo ≤ 0 && 0 ≤ hi && 0 ≤ p && 0 ≤ q && 0 ≤ r && 0 ≤ g do throwError "unmatched row"
    main := (area,sites,total,single,r.toNat,g.toNat,p.toNat,q.toNat,lo.natAbs,hi.toNat) :: main
    if area > 94 && single > 2*(area-sites) then
      let mut regions : List Region := []
      for radius in ([-1,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,18,20,22,23,24,
                      26,28,30,32,36,40,48,56,64,80,96,128,160,192,256] : List Int) do
        let line :: tail := rest | throwError "missing core record"
        let fields := line.splitOn ","
        unless fields.length == 20 && fields.take 4 == [toString a,toString m,toString s,
            toString radius] do throwError "unmatched radius"
        let some xs := (fields.drop 4).mapM String.toNat? | throwError "bad costs"
        if radius == 23 || radius == 24 || radius == 40 then
          regions := (xs[0]!,xs[1]!,xs[14]!,xs[15]!) :: regions
        if radius == 64 then regions := (xs[0]!,xs[1]!,xs[10]!,xs[12]!) :: regions
        if radius == 128 then regions := (xs[0]!,xs[1]!,xs[5]!,xs[6]!) :: regions
        if radius == 256 then regions := (xs[0]!,xs[1]!,xs[3]!,xs[4]!) :: regions
        rest := tail
      let [u,v,f,w,h,z] := regions.reverse | throwError "wrong region count"
      detail := ((area,sites,r.toNat,g.toNat,total),u,v,f,w,h,z) :: detail
  unless rest.isEmpty do throwError "unused core records"
  return toExpr (main.reverse,detail.reverse)

set_option maxRecDepth 160000 in
set_option maxHeartbeats 30000000 in
private noncomputable def recorded : List Row × List Entry :=
  originRows% (include_str "../../docs/llrr_lap_range_evidence/origin.csv")
    against (include_str "../../docs/llrr_lap_range_evidence/spatial.csv")
    usingCores (include_str "../../docs/llrr_lap_range_evidence/cores.csv")

set_option maxRecDepth 160000 in
set_option maxHeartbeats 25000000 in
theorem return_row_arithmetic :
    recorded.1.length = 2842 ∧
    recorded.1.all (fun (m,s,c,u,r,g,p,q,l,h) =>
      s ≤ m && q ≤ p && p ≤ gateBudget r g && gateBudget r g ≤ p+1 &&
      p-q ≤ l+h && l+h ≤ p && l+h ≤ c && c ≤ u) = true ∧
    (recorded.1.filter (fun (_,_,_,_,_,_,p,q,l,h) => p-q == l+h)).length = 1903 ∧
    (recorded.1.filter (fun (_,_,_,_,_,_,p,q,l,h) => p-q+7 < l+h)) = [] := by
  constructor <;> decide +kernel

set_option maxRecDepth 160000 in
set_option maxHeartbeats 25000000 in
theorem selected_gaps :
    ((recorded.1.filter fun (m,s,_,u,_,_,_,_,_,_) => 94 < m && 2*(m-s) < u).map
      fun (m,s,c,_,r,g,_,_,_,_) => (m,s,r,g,c)) = recorded.2.map Prod.fst ∧
    recorded.2.length = 89 := by decide +kernel

private def raw (g : Region) : Nat := g.1 + g.2.2.2
private def narrow (g : Region) : Nat := g.1 + g.2.2.1
-- Keep all exterior charges even though the return theorem allows the
-- exterior of row -1 to be dropped as well.
private def priced (b : Nat) (g : Region) := g.1 - g.2.1 + g.2.2.2 + b

set_option maxRecDepth 160000 in
set_option maxHeartbeats 25000000 in
theorem split_arithmetic :
    recorded.2.all (fun ((m,s,r,g,c),_,b,f,d,h,e) =>
      let cap := 2*(m-s)
      c ≤ raw b && raw b ≤ cap && c ≤ narrow d && narrow d ≤ cap &&
      c ≤ narrow e && narrow e ≤ cap && d.2.1 ≤ d.1 && e.2.1 ≤ e.1 &&
      f.2.1 ≤ f.1 && h.2.1 ≤ h.1 &&
      (m ≤ 400 || (priced (r/2) d ≤ cap && priced (r/2) e ≤ cap &&
        priced (gateBudget r g) f ≤ cap && priced (gateBudget r g) h ≤ cap))) = true ∧
    ((recorded.2.filter fun ((m,s,_,_,_),a,_,_,_,_,_) => 2*(m-s) < raw a).map
        fun z => z.1.1) = [430988] ∧
    ((recorded.2.filter fun ((m,s,r,g,_),_,_,f,_,_,_) => 2*(m-s) < priced (gateBudget r g) f).map
        fun z => z.1.1) = [400] := by
  constructor <;> decide +kernel

end TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges.Origin.Witness
