import TurmiteLean.Parity.CreditExtension
import TurmiteLean.Parity.SupplierWitness

/-! Compare the turn-derived credit table with the two independent
lists of residual gaps. The kernel checks the reported arithmetic,
not the simulation or the grouping of the physical laps. -/
namespace TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges.Origin.Distance.Peak.ReturnBias.Record.Level.Survival.Older.Access.Ring.Spread.Credit

set_option maxRecDepth 80000
set_option maxHeartbeats 240000000
set_option synthInstance.maxSize 4096

-- Area, H, U, B₂, free, supplier, centre, joint, sites, once, twice,
-- I₃, radius 3 and 4, length, (length, singles), singleton classes.
private abbrev Row := Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat ×
  Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat

open Lean Elab Term in
elab "creditRows% " input:term : term => do
  let t ← elabTermEnsuringType input (mkConst ``String)
  let .lit (.strVal s) ← Meta.whnf t | throwError "expected CSV"
  let head :: lines := s.trimAsciiEnd.toString.splitOn "\n" | throwError "missing summary"
  unless head == "area,H,U,B2,free,singles,doubles,supplier,centre,joint,incidences,sites,once,twice,I3,r1,r2,r3,r4,r5,r6,r7,r8,dyadic,w1024,w256,w64,w16,exact,shape,classes,singletons,alone,shared" do
    throwError "incorrect header"
  let mut rows : List Row := []
  let mut last := 0
  for line in lines do
    let some values := (line.splitOn ",").mapM String.toNat? | throwError "bad counts"
    let ([m,h,u,b,n,_,_,s,c,j,_,d,x,y,k], [_,_,r,t,_,_,_,_,_,_,_,_,_,l,f,_,_,p,_]) :=
      values.splitAt 15 | throwError "incorrect number of columns"
    unless last < m do throwError "incorrect gap order"
    last := m
    rows := (m,h,u,b,n,s,c,j,d,x,y,k,r,t,l,f,p)::rows
  return toExpr rows.reverse

private noncomputable def allRows : List Row :=
  creditRows% (include_str "../../docs/llrr_lap_range_evidence/credit_radii.csv")

private def check : Row → Bool
  | (_,h,u,b,n,s,c,j,d,x,y,k,r,t,l,f,p) =>
    u < h*h && d ≤ b && x+y ≤ d && k+2*x+y == 3*d &&
    r ≤ t && t ≤ k && l ≤ f && p ≤ f && f ≤ k &&
    j ≤ s && j ≤ c && s+c ≤ n+j && 2*s*c < n*j

private def ids (which : Row → Nat) (rows : List Row) :=
  (rows.filter fun r => which r < 3*(r.2.1*r.2.1)).map Prod.fst

private def original : Row → Nat × Nat × Nat
  | (m,h,u,_) => (m,h,u)

private def later : Row → Nat × Nat × Nat × Nat × Nat
  | (m,h,u,b,_,_,_,_,_,_,_,k,_) => (m,h,u,b,k)

theorem residual_census :
    allRows.length = 843 ∧
    (allRows.take 719).map original = Witness.data.map (fun (m,_,_,h,u,_) => (m,h,u)) ∧
    (allRows.drop 719).map later = laterKeys ∧
    allRows.all check = true ∧
    ids (fun (_,_,_,_,_,_,_,_,_,_,_,k,_) => k) allRows = [7472366,8063730] ∧
    ids (fun (_,_,_,_,_,_,_,_,_,_,_,_,r,_) => r) allRows = [3830724,7472366,8063730] ∧
    ids (fun (_,_,_,_,_,_,_,_,_,_,_,_,_,t,_) => t) allRows = [7472366,8063730] ∧
    ids (fun (_,_,_,_,_,_,_,_,_,_,_,_,_,_,l,_) => l) allRows = [1098584,3830724,7472366,8063730] ∧
    ids (fun (_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,f,_) => f) allRows = [7472366,8063730] := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

end TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges.Origin.Distance.Peak.ReturnBias.Record.Level.Survival.Older.Access.Ring.Spread.Credit
