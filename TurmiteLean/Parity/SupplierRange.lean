import TurmiteLean.Parity.SupplierSquare
import TurmiteLean.Parity.SupplierCensus

/-! Combine a uniform small-demand theorem with the supplier-lap test
for the remaining cases. The finite split checks only input counts. -/
namespace TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges.Origin.Distance.Peak.ReturnBias.Record.Level.Survival.Older.Access.Ring.Spread

theorem large_origin (σ : SymbolField) (hb : BlockAligned σ) (hr : ReflInvariant σ)
    (a n U : Nat) (ks : List LineKey) (high : 70 ≤ departureCount σ a n (0,0)) :
    let os := offers (W σ a).symbols (touched (trace σ a n)) ks (lapPartition σ hb a n)
    let H := heavyCost (isLight σ a n) os
    (3 ≤ H → U < H*H → ∃ S js, Supports σ hb a n os S js ∧
      (3*(H*H) ≤ mass 3 S js ∨ 16*(H*H)+collisions 4 S js ≤ 8*mass 4 S js)) →
    H*H ≤ max U ((ring σ a n false).length + (ring σ a n true).length) := by
  intro os H enough
  rcases Nat.lt_or_ge H 3 with small|big
  · exact small_demand σ hb hr a n H U high (by omega)
  · exact square_of_overlap σ hb a n U ks (enough big)

namespace Witness

set_option maxHeartbeats 180000000
set_option maxRecDepth 60000

open Lean Elab Term in
elab "supplierOrigins% " input:term : term => do
  let t ← elabTermEnsuringType input (mkConst ``String)
  let .lit (.strVal s) ← Meta.whnf t | throwError "expected CSV"
  let head :: lines := s.trimAsciiEnd.toString.splitOn "\n" | throwError "no data"
  unless head == "area,closing,sites32,H,offers,dark,empty_min,empty_max,close,both,excursion,union,origin,component,frontier,medium,outer" do
    throwError "wrong origin header"
  let mut rows : List (Nat × Nat × Nat × Nat × Nat) := []
  for line in lines do
    let some [m,e,_,h,_,_,_,_,_,_,_,u,count,_,_,_,_] := (line.splitOn ",").mapM String.toNat?
      | throwError "bad origin row"
    if u < h*h then rows := (m,e,h,u,count)::rows
  return toExpr rows.reverse

private noncomputable def origins : List (Nat × Nat × Nat × Nat × Nat) :=
  supplierOrigins% (include_str "../../docs/llrr_lap_range_evidence/heavy.csv")

private def key : Gap → Nat × Nat × Nat × Nat
  | (m,a,n,h,u,_) => (m,a+n,h,u)

theorem origin_census :
    origins.map (fun r => (r.1,r.2.1,r.2.2.1,r.2.2.2.1)) = data.map key ∧
    origins.all (fun r => 70 ≤ r.2.2.2.2) = true ∧
    (origins.filter fun r => r.2.2.1 ≤ 2).length = 544 ∧
    (origins.filter fun r => 3 ≤ r.2.2.1).length = 175 := by
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

end Witness
end TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges.Origin.Distance.Peak.ReturnBias.Record.Level.Survival.Older.Access.Ring.Spread
