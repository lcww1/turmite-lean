import Lean
import TurmiteLean.Parity.RadialMatching

/-! Tight radial windows. Rows report prefix counts at the occupied
landing radii. Bounds for all intervening radii follow by shrinking
a nonempty demand interval to its first and last landing. -/
namespace TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges.Origin.Distance.Excursion.Radial

private theorem add_left (l h : Nat) (es : List Event)
    (absent : ∀ e ∈ es, landing e ≠ l) :
    demand l h es = demand (l+1) h es := by
  unfold demand
  apply congrArg List.length
  apply List.filter_congr
  intro e he
  have ne := absent e he
  apply Bool.eq_iff_iff.mpr
  simp only [want,decide_eq_true_eq]
  omega

private theorem sub_right (l h : Nat) (es : List Event)
    (absent : ∀ e ∈ es, landing e ≠ h+1) :
    demand l (h+1) es = demand l h es := by
  unfold demand
  apply congrArg List.length
  apply List.filter_congr
  intro e he
  have ne := absent e he
  apply Bool.eq_iff_iff.mpr
  simp only [want,decide_eq_true_eq]
  omega

private theorem larger (xs : List Cell) (d t l h i j : Nat)
    (low : l ≤ i) (high : j ≤ h) :
    supply d t i j xs ≤ supply d t l h xs := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    simp only [supply,List.filter_cons,offer,decide_eq_true_eq] at ih ⊢
    split <;> split <;> (try simp only [List.length_cons]) <;> omega

theorem occupied_windows (q d t : Nat) (es : List Event) (xs : List Cell)
    (check : ∀ e ∈ es, ∀ f ∈ es, landing e ≤ landing f →
      q * demand (landing e) (landing f) es ≤ supply d t (landing e) (landing f) xs) :
    Windows q d t es xs := by
  intro l h le
  induction gap : h-l generalizing l h with
  | zero =>
    have eq : l = h := by omega
    subst h
    by_cases a : ∃ e ∈ es, landing e = l
    · obtain ⟨e,mem,rfl⟩ := a
      exact check e mem e mem (by omega)
    · have empty : es.filter (want l l) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro e he
        have ne : landing e ≠ l := fun p => a ⟨e,he,p⟩
        simp [want]; omega
      simp [demand,empty]
  | succ k ih =>
    by_cases a : ∃ e ∈ es, landing e = l
    · by_cases b : ∃ e ∈ es, landing e = h
      · obtain ⟨e,m,rfl⟩ := a
        obtain ⟨f,n,rfl⟩ := b
        exact check e m f n le
      · obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show h ≠ 0 by omega)
        rw [sub_right _ _ _ (fun e he eq => b ⟨e,he,eq⟩)]
        exact Nat.le_trans (ih l j (by omega) (by omega)) (larger _ _ _ _ _ _ _ (by omega) (by omega))
    · rw [add_left _ _ _ (fun e he eq => a ⟨e,he,eq⟩)]
      exact Nat.le_trans (ih (l+1) h (by omega) (by omega))
        (larger _ _ _ _ _ _ _ (by omega) (by omega))

set_option maxHeartbeats 80000000
set_option maxRecDepth 20000

-- area, radius, smaller and at-most demands, visible sites before
-- r-12 and through r+215, full sites before r-11 and through r+214,
-- total full sites.
private abbrev Cut := Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat

open Lean Elab Term in
elab "radialCuts% " input:term : term => do
  let t ← elabTermEnsuringType input (mkConst ``String)
  let .lit (.strVal s) ← Meta.whnf t | throwError "CSV expected"
  let head :: lines := s.trimAsciiEnd.toString.splitOn "\n" | throwError "empty"
  unless head == "area,radius,before,through,left,right,left11,right214,all_sites" do
    throwError "bad columns"
  let mut rows : List Cut := []
  for line in lines do
    let some [m,r,p,q,x,y,b,c,s] := (line.splitOn ",").mapM String.toNat? | throwError "bad cut"
    rows := (m,r,p,q,x,y,b,c,s)::rows
  return toExpr rows.reverse

private noncomputable def cuts : List Cut :=
  radialCuts% (include_str "../../docs/llrr_lap_range_evidence/radial_endpoints.csv")

private def fits : Cut → Cut → Bool
  | (m,i,a,_,u,_), (n,j,_,b,_,v,_) =>
    m != n || j < i || (a < b && 64*(b-a) + u ≤ v)

private def badLeft : Cut → Bool
  | (m,i,p,_,_,_,u,_,s) => m == 4043992 && i == 1489 && p == 35 && s-u == 317

private def badRight : Cut → Bool
  | (m,i,_,p,_,_,_,u,_) => m == 4116658 && i == 40 && p == 180 && u == 11471

theorem sharp_profiles :
    cuts.length = 75 ∧ cuts.all (fun x => cuts.all (fits x)) = true ∧
    cuts.any badLeft = true ∧ cuts.any badRight = true ∧
    cuts.any (fun (m,_,_,n,_) => m == 4043992 && n == 40) = true ∧
    317 < 64*5 ∧ 11471 < 64*180 := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

end TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges.Origin.Distance.Excursion.Radial
