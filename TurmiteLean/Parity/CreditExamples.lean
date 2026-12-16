import Lean
import TurmiteLean.Parity.CreditBudget

/-! Recompute the lower bound from per-site histograms for both
historical gaps where grouping solely by length falls short. -/
namespace TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges.Origin.Distance.Peak.ReturnBias.Record.Level.Survival.Older.Access.Ring.Spread.Credit

set_option maxRecDepth 60000
set_option maxHeartbeats 180000000

-- Length, singles, class size, laps missing a supplier, laps reaching z.
private abbrev Bin := Nat × Nat × Nat × Nat × Nat
private abbrev Place := Cell × List Bin

open Lean Elab Term in
elab "creditPlaces% " input:term : term => do
  let t ← elabTermEnsuringType input (mkConst ``String)
  let .lit (.strVal s) ← Meta.whnf t | throwError "expected CSV"
  let head :: lines := s.trimAsciiEnd.toString.splitOn "\n" | throwError "no rows"
  unless head == "area,x,y,length,singles,size,miss,reach" do throwError "bad class header"
  let mut rows : List (Nat × Place) := []
  let mut groups : Std.HashMap (Nat × Nat × Nat) (Nat × Nat) := {}
  for line in lines do
    let [area,x,y,l,s,n,u,b] := line.splitOn "," | throwError "bad class row"
    let some [m,len,singles,total,miss,reach] := [area,l,s,n,u,b].mapM String.toNat?
      | throwError "bad counts"
    let some [i,j] := [x,y].mapM String.toInt? | throwError "bad site"
    let key := (m,len,singles)
    if let some r := groups[key]? then
      unless r == (total,miss) do throwError "different supplier counts for one class"
    groups := groups.insert key (total,miss)
    let a := (len,singles,total,miss,reach)
    match rows with
    | (m',z,rest)::tail =>
      if m == m' && z == (i,j) then
        rows := (m,z,a::rest)::tail
      else
        rows := (m,(i,j),[a])::rows
    | [] => rows := [(m,(i,j),[a])]
  return toExpr (rows.reverse.map fun (m,z,bs) => (m,z,bs.reverse))

private noncomputable def places : List (Nat × Place) :=
  creditPlaces% (include_str "../../docs/llrr_lap_range_evidence/credit_examples.csv")

private noncomputable def atArea (m : Nat) :=
  (places.filter fun r => r.1 == m).map Prod.snd

private def increasing {α : Type} (less : α → α → Bool) : List α → Bool
  | [] | [_] => true
  | x::y::xs => less x y && increasing less (y::xs)

private def validBins (p : Place) :=
  increasing (fun (l,s,_,_,_) (k,t,_,_,_) => l < k || (l == k && s < t)) p.2 &&
  p.2.all fun (l,s,n,u,b) => s ≤ l && (l-s)%2 == 0 && u ≤ n && 0 < b && b ≤ n

private def valid (ps : List Place) :=
  increasing (fun ((x,y),_) ((u,v),_) => y < v || (y == v && x < u)) ps && ps.all validBins

private def amount (keep : Bin → Bool) (p : Place) :=
  min 3 ((p.2.filter keep).map fun (_,_,_,miss,reach) => reach-miss).sum

private def total (keep : Bin → Bool) (ps : List Place) := (ps.map (amount keep)).sum

private def alone : Bin → Bool
  | (_,_,n,_,_) => n == 1

private def rescue : Bin → Bool
  | (l,s,n,u,_) => u == 0 && (n == 1 || (n == 2 && ((l == 164 && s == 92) ||
      (l == 260 && s == 160))))

private noncomputable def small := atArea 1098584
private noncomputable def tight := atArea 3830724

theorem marginal_examples :
    places.length = 323 ∧ small.length = 114 ∧ tight.length = 209 ∧
    valid small = true ∧ valid tight = true ∧
    total (fun _ => true) small = 82 ∧ total (fun _ => true) tight = 592 ∧
    total alone tight = 584 ∧ total rescue tight = 592 ∧
    total alone tight < 3*(14*14) ∧ 3*(14*14) ≤ total rescue tight ∧
    (tight.filter (fun p => amount alone p < amount rescue p)).map Prod.fst =
      [(-10,-2),(-9,-1),(-7,-1),(8,-1),(-9,0),(-7,0),(8,0),(-10,1)] := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

end TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges.Origin.Distance.Peak.ReturnBias.Record.Level.Survival.Older.Access.Ring.Spread.Credit
