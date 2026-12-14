import TurmiteLean.Parity.OlderCertificates
import TurmiteLean.Parity.OlderFrequency
import TurmiteLean.Parity.OlderSpacing

/-! Full-census arithmetic. The audit of the matching algorithm on
individual lines is in OlderCertificates. Elsewhere its output and
the walk are external inputs. -/
namespace TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges.Origin.Distance.Peak.ReturnBias.Record.Level.Survival.Older.Witness

-- area, closing clock, light sites, V, two distinct maxima, light repeats, heavy units
private abbrev Sample := Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat

open Lean Elab Term in
elab "olderRows% " input:term : term => do
  let t ← elabTermEnsuringType input (mkConst ``String)
  let .lit (.strVal s) ← Meta.whnf t | throwError "expected CSV"
  let head :: rows := s.trimAsciiEnd.toString.splitOn "\n" | throwError "missing observations"
  unless head == "area,closing,sites32,V,matched_all,matched_light,repeated_light,heavy" do
    throwError "wrong header"
  let mut blocks : List (List Sample) := []
  let mut chunk := []
  let mut prev := 0
  let mut clock := 0
  let mut n := 0
  for row in rows do
    let some [m,c,l,v,a,b,r,h] := (row.splitOn ",").mapM String.toNat? | throwError "bad counts"
    unless m > prev && c > clock && c < 120000000000 do throwError "bad order"
    prev := m
    clock := c
    chunk := (m,c,l,v,a,b,r,h) :: chunk
    n := n+1
    if n == 128 then
      blocks := chunk.reverse :: blocks
      chunk := []
      n := 0
  if n > 0 then blocks := chunk.reverse :: blocks
  return toExpr blocks.reverse

set_option maxRecDepth 100000
set_option maxHeartbeats 400000000

private noncomputable def sample : List (List Sample) :=
  olderRows% (include_str "../../docs/llrr_lap_range_evidence/older.csv")

private def tests : Sample → Bool
  | (_,_,s,v,m,b,r,h) =>
    let l := b+r
    let d := v-m
    b ≤ m && m ≤ v && b ≤ s && l ≤ 16*b && v == l+h &&
    5*(v*v) ≤ 11*s &&
    325*(m*m + 64*(d*d)) ≤ 704*s &&
    35*(3*(l*l) + 4*(h*h)) ≤ 132*s

theorem census :
    (sample.map List.length).sum = 81625 ∧
    (sample.map fun chunk => chunk.countP (fun z => z.2.1 < 60000000000)).sum = 56598 ∧
    sample.all (fun chunk => chunk.all tests) = true := by
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

end TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges.Origin.Distance.Peak.ReturnBias.Record.Level.Survival.Older.Witness
