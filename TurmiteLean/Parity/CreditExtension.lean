import Lean
import TurmiteLean.Parity.CreditBudget

/-! Arithmetic of the 120–180 billion step extension. The inputs are
measurements, including the enumeration of positive heavy records. -/
namespace TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges.Origin.Distance.Peak.ReturnBias.Record.Level.Survival.Older.Access.Ring.Spread.Credit

open Excursion

set_option synthInstance.maxSize 4096
set_option maxRecDepth 100000
set_option maxHeartbeats 400000000

-- Area, heavy cost, light area, whole pieces, two rings,
-- destinations reached at least once, exactly once, exactly twice,
-- free and unrestricted complete-lap credits.
private abbrev Sample := Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat

open Lean Elab Term in
elab "extensionData% " input:term : term => do
  let t ← elabTermEnsuringType input (mkConst ``String)
  let .lit (.strVal s) ← Meta.whnf t | throwError "expected CSV"
  let head :: lines := s.trimAsciiEnd.toString.splitOn "\n" | throwError "no data"
  unless head == "area,opening,closing,H,light,U,B,S,suppliers,full,free,double_laps,centre_laps,joint_laps,incidences,sites,once,twice,raw,open,touch,I3,odd,even,all_centre,all_joint,all_incidences,inclusive" do
    throwError "unexpected extension header"
  let mut chunks : List (List Sample) := []
  let mut chunk := []
  let mut prev := 0
  let mut clock := 120000000000
  for line in lines do
    let some [m,a,b,h,s,u,x,y,_,_,_,_,_,_,_,d,j,k,_,_,_,c,_,_,_,_,_,v] :=
      (line.splitOn ",").mapM String.toNat? | throwError "bad extension row"
    unless m > prev && clock < a && a < b && b < 180000000000 do
      throwError "extension out of order"
    prev := m
    clock := b
    chunk := (m,h,s,u,x,y,d,j,k,c,v)::chunk
    if chunk.length == 128 then
      chunks := chunk.reverse::chunks
      chunk := []
  if !chunk.isEmpty then chunks := chunk.reverse::chunks
  return toExpr chunks.reverse

private noncomputable def data : List (List Sample) :=
  extensionData% (include_str "../../docs/llrr_lap_range_evidence/credit_extension.csv")

private def sane : Sample → Bool
  | (_,h,s,u,b,t,d,j,k,c,v) =>
    0 < h && u ≤ s && b+t ≤ s && d ≤ b+t && j+k ≤ d &&
    c+2*j+k == 3*d && c ≤ v && v ≤ 3*(b+t)

private def residual : Sample → Bool
  | (_,h,_,u,_,_,_,_,_,_,_) => u < h*h

private def fails : Sample → Bool
  | (_,h,_,_,_,_,_,_,_,c,_) => c < 3*(h*h)

private def tooFew : Sample → Bool
  | (_,h,_,_,b,t,_,_,_,_,_) => b+t < h*h

private def lightFails : Sample → Bool
  | (_,h,s,_,_,_,_,_,_,_,_) => s < h*h

private noncomputable def countRows (p : Sample → Bool) :=
  (data.map fun chunk => (chunk.filter p).length).sum

private noncomputable def exceptions (p : Sample → Bool) :=
  data.flatMap fun chunk => (chunk.filter p).map Prod.fst

/-- Keys of all new rows requiring the alternative to U, with their
ring sizes and measurements to compare against the turn-only replay. -/
noncomputable def laterKeys : List (Nat × Nat × Nat × Nat × Nat) :=
  data.flatMap fun block => (block.filter residual).map fun (m,h,_,u,b,t,_,_,_,c,_) =>
    (m,h,u,b+t,c)

theorem extension_census :
    (data.map List.length).sum = 6479 ∧
    data.all (fun block => block.all sane) = true ∧
    countRows fails = 450 ∧ countRows tooFew = 384 ∧ countRows residual = 124 ∧
    exceptions (fun r => residual r && fails r) = [7472366,8063730] ∧
    exceptions lightFails = [7472366,8063730] ∧
    data.flatMap (fun block => block.filter lightFails) =
      [(7472366,2260,2881837,2838789,79977,34695,31616,15925,8598,54400,343642),
       (8063730,2014,3620777,3596770,117403,50129,276,276,0,276,501939)] := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

/-- Conditional on only H and an upper bound on the light population.
No timing or placement of the supporting laps could rescue either row. -/
theorem no_reassignment {σ : SymbolField} {hb : BlockAligned σ} {a n H : Nat}
    {os : List Offer} {S js} (w : Supports σ hb a n os S js)
    (input : (H = 2260 ∧ (pool 32 (trace σ a n)).length ≤ 2881837) ∨
      (H = 2014 ∧ (pool 32 (trace σ a n)).length ≤ 3620777)) :
    ∀ r : Nat, 0 < r → mass r S js < r*(H*H) := by
  have small : (pool 32 (trace σ a n)).length < H*H := by
    rcases input with ⟨rfl,le⟩|⟨rfl,le⟩ <;> omega
  have bound : (bothRings σ a n).length < H*H := by
    rw [bothRings,List.length_append]
    exact Nat.lt_of_le_of_lt (ring_area σ a n) small
  exact fun r pos => Nat.lt_of_le_of_lt (overlap w r).1 (Nat.mul_lt_mul_of_pos_left bound pos)

end TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges.Origin.Distance.Peak.ReturnBias.Record.Level.Survival.Older.Access.Ring.Spread.Credit
