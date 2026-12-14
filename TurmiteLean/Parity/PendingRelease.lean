import TurmiteLean.Parity.PendingClock

/-! Count the four outcomes of a pending outward pair at a fixed cut.
A group of later pieces can spend an opening at most once, no matter
how many intervening laps missed the site. -/
namespace TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges.Origin.Distance.Peak.ReturnBias.Record.Level.Survival

open Excursion
open scoped Classical

noncomputable def count (S : List Cell) (k : LineKey) (P : Cell → Prop) :=
  ((S.filter fun c => siteLine c == k).filter fun c => decide (P c)).length

theorem split_count (S : List Cell) (k : LineKey) (P Q : Cell → Prop) :
    count S k P = count S k (fun c => P c ∧ Q c) + count S k (fun c => P c ∧ ¬ Q c) := by
  unfold count
  induction S.filter (fun c => siteLine c == k) with
  | nil => rfl
  | cons c cs ih =>
    by_cases p : P c <;> by_cases q : Q c <;> simp [p,q] at ih ⊢ <;> omega

/-- The original sign and its lap parity determine which survivors
will pay. The target piece enters only through its set of sites. -/
theorem release_count (σ : SymbolField) (hb : BlockAligned σ) (a n m l j : Nat)
    (S : List Cell) (k : LineKey) (piece : Within σ hb (a+n+m) l j) :
    carried (W σ a).symbols S k (trace σ a n) (trace σ (a+n) m)
      (trace σ (a+n+m) l) =
    count S k (fun c => Release σ hb a n m l j c (outsideSign k)) := by
  unfold carried count
  induction S.filter (fun c => siteLine c == k) with
  | nil => rfl
  | cons c cs ih =>
    have h := release_iff σ hb a n m l j k c piece
    have bound : carriedAt (W σ a).symbols k (trace σ a n) (trace σ (a+n) m)
        (trace σ (a+n+m) l) c ≤ 1 := by
      unfold carriedAt matchAt meets
      split <;> first | omega | split <;> omega
    by_cases ok : Release σ hb a n m l j c (outsideSign k) <;>
      simp [ok] at h ih ⊢ <;> omega

/-- Distinguish earlier visits, parity exclusion, eligible survivors
missed by this piece, and actual releases. Wrong parity is tested
before testing whether the closing piece reaches the site. -/
theorem inventory_split (σ : SymbolField) (hb : BlockAligned σ) (a n m l j : Nat)
    (S : List Cell) (k : LineKey) (piece : Within σ hb (a+n+m) l j) :
    let start := (W σ a).symbols
    let p := trace σ a n
    let mid := trace σ (a+n) m
    let t := trace σ (a+n+m) l
    let waits := fun c => pending (start c) (exits c p) = some (outsideSign k)
    let live := fun c => waits c ∧ exits c mid = []
    let ok := fun c => Eligible σ hb a n j c (outsideSign k)
    inventory start S k p =
      count S k (fun c => waits c ∧ exits c mid ≠ []) +
      count S k (fun c => live c ∧ ¬ ok c) +
      count S k (fun c => live c ∧ ok c ∧ exits c t = []) +
      carried start S k p mid t := by
  intro start p mid t waits live ok
  have whole : inventory start S k p = count S k waits := by
    unfold inventory count waits
    congr 2
    funext c
    simp
  have covers (c : Cell) (h : ok c) : waits c := by
    obtain ⟨u,op,_⟩ := h
    exact (pending_iff σ a n _ _).mpr ⟨u,op⟩
  have carry : carried start S k p mid t =
      count S k (fun c => (live c ∧ ok c) ∧ ¬ exits c t = []) := by
    rw [release_count σ hb a n m l j S k piece]
    congr 1
    funext c
    apply propext
    change (ok c ∧ exits c mid = [] ∧ exits c t ≠ []) ↔ _
    unfold live
    have := covers c
    grind
  rw [whole,carry]
  have h := split_count S k waits (fun c => exits c mid = [])
  have h' := split_count S k live ok
  have h'' := split_count S k (fun c => live c ∧ ok c) (fun c => exits c t = [])
  simp only [live, and_assoc, ne_eq] at h h' h'' ⊢
  omega

/-- Spend only openings present at the original cut. Once the site has
been touched, subsequent matches there cannot draw on this stock. -/
def spent (start : SymbolField) (S : List Cell) (k : LineKey) (p mid : List Event) :
    List (List Event) → Nat
  | [] => 0
  | b::bs => carried start S k p mid b + spent start S k p (mid++b) bs

theorem append_carry (start : SymbolField) (S : List Cell) (k : LineKey)
    (p mid b t : List Event) :
    carried start S k p mid (b++t) =
      carried start S k p mid b + carried start S k p (mid++b) t := by
  have one (c : Cell) : carriedAt start k p mid (b++t) c =
      carriedAt start k p mid b c + carriedAt start k p (mid++b) t c := by
    have add (u w : List Event) : exits c (u++w) = exits c u ++ exits c w := by simp [exits]
    unfold carriedAt matchAt
    rw [add,add]
    cases exits c mid <;> cases exits c b <;> simp [meets]
  unfold carried
  induction S.filter (fun c => siteLine c == k) with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.map_cons,List.sum_cons,one c,ih]
    omega

theorem spend_once (start : SymbolField) (S : List Cell) (k : LineKey)
    (p mid : List Event) (bs : List (List Event)) :
    spent start S k p mid bs = carried start S k p mid bs.flatten := by
  induction bs generalizing mid with
  | nil =>
    rw [spent,List.flatten_nil,carried]
    induction S.filter (fun c => siteLine c == k) with
    | nil => rfl
    | cons c cs ih => simp [carriedAt,matchAt,meets,exits,← ih]
  | cons b bs ih => rw [spent,List.flatten_cons,append_carry,ih]

theorem stock_bound (start : SymbolField) (S : List Cell) (k : LineKey)
    (p : List Event) (bs : List (List Event)) :
    spent start S k p [] bs ≤ inventory start S k p := by
  rw [spend_once]
  have eq : carriedAt start k p [] bs.flatten = matchAt start k p bs.flatten := by
    funext c
    simp [carriedAt,exits]
  rw [carried,eq]
  exact opportunity_cap start S k p bs.flatten

/-- Only count replenishment on pieces entered at the threshold.
Pay opposing matches out of new supply first. -/
def excess (start : SymbolField) (S : List Cell) (k : LineKey)
    (p mid : List Event) (d : Nat) : List (List Event) → Nat
  | [] => 0
  | b::bs =>
    let x := entry start S k (p++mid) b d
    (if d = 0 then opened start S k p mid b - x.back else 0) +
      excess start S k p (mid++b) x.next bs

theorem window (start : SymbolField) (S : List Cell) (k : LineKey)
    (p mid : List Event) (d : Nat) (bs : List (List Event)) :
    onLevel (records (contests start S k (p++mid) d bs)) ≤
      spent start S k p mid bs + excess start S k p mid d bs := by
  rw [sum_charge]
  induction bs generalizing mid d with
  | nil => exact Nat.le_refl _
  | cons b bs ih =>
    let x := entry start S k (p++mid) b d
    have h : carried start S k p mid b + opened start S k p mid b = x.out :=
      opening_split start S k p mid b
    have next := ih (mid++b) x.next
    have stepBound : charge x ≤ carried start S k p mid b +
        (if d = 0 then opened start S k p mid b - x.back else 0) := by
      have e : x.deficit = d := rfl
      unfold charge rise
      split <;> split <;> omega
    rw [contests,List.map_cons,List.sum_cons,spent,excess,List.append_assoc]
    unfold x at stepBound next
    omega

theorem window_bound (start : SymbolField) (S : List Cell) (k : LineKey)
    (p : List Event) (d : Nat) (bs : List (List Event)) :
    onLevel (records (contests start S k p d bs)) ≤
      inventory start S k p + excess start S k p [] d bs := by
  have w := window start S k p [] d bs
  rw [List.append_nil] at w
  exact Nat.le_trans w (Nat.add_le_add_right (stock_bound start S k p bs) _)

end TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges.Origin.Distance.Peak.ReturnBias.Record.Level.Survival
