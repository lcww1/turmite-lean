import TurmiteLean.Parity.PendingDepth

/-! Charge the last contact of a line first. Earlier openings have
to cover the part that is left. A contact requires a departure on the
line and does not require a positive or even a nonzero net change. -/
namespace TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges.Origin.Distance.Peak.ReturnBias.Record.Level.Survival

open Excursion

def contact (k : LineKey) (b : List Event) := b.any fun e => axisKey e == k

/-- The prefix is p ++ r. The suffix r starts with the most recent
piece that met this line. The empty history starts at ([],[]). -/
def byAge (recent : Bool) (start : SymbolField) (S : List Cell) (k : LineKey)
    (p r : List Event) (d : Nat) : List (List Event) → Nat
  | [] => 0
  | b::bs =>
    let x := entry start S k (p++r) b d
    let current := if recent then min (charge x) (opened start S k p r b)
      else if d = 0 then carried start S k p r b - x.back else 0
    let before := if contact k b then p++r else p
    let after := if contact k b then b else r++b
    current + byAge recent start S k before after x.next bs

theorem age_split (start : SymbolField) (S : List Cell) (k : LineKey)
    (p r : List Event) (d : Nat) (bs : List (List Event)) :
    onLevel (records (contests start S k (p++r) d bs)) =
      byAge true start S k p r d bs + byAge false start S k p r d bs := by
  rw [sum_charge]
  induction bs generalizing p r d with
  | nil => rfl
  | cons b bs ih =>
    let x := entry start S k (p++r) b d
    let before := if contact k b then p++r else p
    let after := if contact k b then b else r++b
    have tail := ih before after x.next
    have prefixEq : before++after = p++r++b := by
      unfold before after
      split <;> simp
    rw [prefixEq] at tail
    have splitHere : charge x = min (charge x) (opened start S k p r b) +
        (if d = 0 then carried start S k p r b - x.back else 0) := by
      have h : carried start S k p r b + opened start S k p r b = x.out :=
        opening_split start S k p r b
      have hd : x.deficit = d := rfl
      unfold charge rise
      rw [hd]
      split <;> omega
    simp only [contests,List.map_cons,List.sum_cons,byAge,ite_true,Bool.false_eq_true,ite_false]
    unfold before after x at tail
    unfold x at splitHere
    omega

def sumAge (recent : Bool) (start : SymbolField) (S : List Cell)
    (ks : List LineKey) (bs : List (List Event)) :=
  (ks.map fun k => byAge recent start S k [] [] (tolerance S k) bs).sum

theorem ages (start : SymbolField) (S : List Cell) (ks : List LineKey)
    (bs : List (List Event)) :
    onLevel (records (all start S ks bs)) =
      sumAge true start S ks bs + sumAge false start S ks bs := by
  rw [sum_charge]
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    have h := age_split start S k [] [] (tolerance S k) bs
    rw [sum_charge] at h
    simp only [all,line,sumAge,List.flatMap_cons,List.map_cons,List.sum_cons,List.nil_append,
      List.map_append,List.sum_append] at h ih ⊢
    omega

private theorem skipped (σ : SymbolField) (a m : Nat) (k : LineKey) (c : Cell)
    (miss : contact k (trace σ a m) = false) (line : siteLine c = k) :
    exits c (trace σ a m) = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro d mem
  obtain ⟨⟨u,v⟩,inside,eq⟩ := List.mem_filterMap.mp mem
  simp at eq
  obtain ⟨rfl,rfl⟩ := eq
  have h : contact k (trace σ a m) = true := by
    apply List.any_eq_true.mpr
    exact ⟨(u,v),inside,by simp [(physical_key σ a m _ inside).symm.trans line]⟩
  simp [miss] at h

/-- A previous contact of the same parity blocks both signs on
every site it shares with the target. -/
theorem blocked (σ : SymbolField) (hb : BlockAligned σ) (k : LineKey)
    (a n r m l i j : Nat) (prior : Within σ hb (a+n) r i)
    (later : Within σ hb (a+n+r+m) l j)
    (miss : contact k (trace σ (a+n+r) m) = false) (same : i%2 = j%2)
    (c : Cell) (key : siteLine c = k) (hit : exits c (trace σ (a+n) (r+m)) ≠ []) (v : Int) :
    meets v (pending ((W σ a).symbols c) (exits c (trace σ a (n+(r+m)))))
      (exits c (trace σ (a+n+r+m) l)) = 0 := by
  have no := (empty_iff σ _ _ c).mp (skipped σ _ _ k c miss key)
  have eq : a+(n+(r+m))+0 = a+n+r+m := by omega
  unfold meets
  split
  · rename_i meetsNow
    obtain ⟨u,op⟩ := (pending_iff σ a _ c v).mp meetsNow.1
    have keep := op
    obtain ⟨_,hi,here,_,_,last⟩ := op
    have lo : a+n ≤ u := by
      apply Classical.byContradiction
      intro h
      exact hit ((empty_iff σ _ _ c).mpr fun b h1 h2 => last b (by omega) (by omega))
    have stop : u < a+n+r := by
      apply Classical.byContradiction
      intro h
      exact no u (by omega) (by omega) here
    have touchedNow : exits c (trace σ (a+(n+(r+m))+0) l) ≠ [] := by
      rw [eq]
      intro empty
      have h := meetsNow.2
      simp [empty] at h
    have diff := (closing_sign σ hb a (n+(r+m)) 0 l j c v
      (by rw [eq]; exact later) (by simp [trace,exits]) touchedNow u keep).mp
      (by rw [eq]; exact meetsNow.2)
    exact False.elim (diff (by rw [index_of_within σ hb _ _ _ _ prior lo stop,same]))
  · rfl

/-- If the last contact and the target have the same lap parity,
even their common sites cannot pay out of the more recent piece.
The intervening word can be empty. Both pieces may be fragments. -/
theorem same_parity (σ : SymbolField) (hb : BlockAligned σ) (S : List Cell)
    (k : LineKey) (a n r m l i j : Nat)
    (prior : Within σ hb (a+n) r i) (later : Within σ hb (a+n+r+m) l j)
    (miss : contact k (trace σ (a+n+r) m) = false) (same : i%2 = j%2) :
    opened (W σ a).symbols S k (trace σ a n) (trace σ (a+n) (r+m))
      (trace σ (a+n+r+m) l) = 0 := by
  let suffix := trace σ (a+n) (r+m)
  let t := trace σ (a+n+r+m) l
  have one (c : Cell) (key : siteLine c = k) (hit : exits c suffix ≠ []) :
      matchAt (W σ a).symbols k (trace σ a n ++ suffix) t c = 0 := by
    have h := blocked σ hb k a n r m l i j prior later miss same c key hit (outsideSign k)
    rw [trace_append σ a n (r+m)] at h
    exact h
  change opened (W σ a).symbols S k (trace σ a n) suffix t = 0
  unfold opened
  induction S with
  | nil => rfl
  | cons c cs ih =>
    by_cases key : siteLine c = k
    · by_cases hit : exits c suffix = []
      · simp [key,hit,ih]
      · simp [key,hit,one c key hit,ih]
    · simp [key,ih]

/-- Weighted Cauchy. The slack is exactly the square of 2u - 3v. -/
theorem age_weight (u v : Nat) :
    6*((u+v)*(u+v)) ≤ 10*(u*u)+15*(v*v) := by
  let z := 2*(u : Int) - 3*v
  have pos : 0 ≤ z*z := by
    rcases Int.le_total 0 z with h|h
    · exact Int.mul_nonneg h h
    · rw [show z*z = -z * -z by grind]
      exact Int.mul_nonneg (by omega) (by omega)
  have id : 6*((↑(u+v) : Int)*↑(u+v)) + z*z =
      10*((u : Int)*u) + 15*((v : Int)*v) := by unfold z; grind
  omega

theorem separate_bounds (start : SymbolField) (S : List Cell)
    (ks : List LineKey) (bs : List (List Event)) (s : Nat) :
    let a := onLevel (records (all start S ks bs))
    let u := sumAge true start S ks bs
    let v := sumAge false start S ks bs
    3*(u*u) ≤ 14*s → 5*(v*v) ≤ 11*s → 3*(a*a) ≤ 40*s := by
  intro a u v recent old
  have h : a = u+v := ages start S ks bs
  have bound := age_weight u v
  rw [h]
  omega

theorem square_by_age (σ : SymbolField) (hb : BlockAligned σ) (a n : Nat)
    (ks : List LineKey) :
    let t := trace σ a n
    let S := touched t
    let start := (W σ a).symbols
    let bs := lapPartition σ hb a n
    let u := sumAge true start S ks bs
    let v := sumAge false start S ks bs
    let b := fromBelow (records (all start S ks bs))
    let e := extra start S ks bs
    let s := (Excursion.pool 32 t).length
    let o := outside start S ks t
    10*(u*u)+15*(v*v)+12*(b*b)+36*(e*e) ≤ 144*s → o*o ≤ 40*s := by
  intro t S start bs u v b e s o joint
  let A := onLevel (records (all start S ks bs))
  have eq : A = u+v := ages start S ks bs
  have bound : 6*(A*A) ≤ 10*(u*u)+15*(v*v) := by rw [eq]; exact age_weight u v
  exact square o A b e s (components σ hb a n ks).2.1 (by omega)

end TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges.Origin.Distance.Peak.ReturnBias.Record.Level.Survival
