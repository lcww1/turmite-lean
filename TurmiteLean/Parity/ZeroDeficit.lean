import TurmiteLean.Parity.RecordSquare

/-! First exits at zero deficit. Flat pieces preserve the deficit.
A finite upper limit on stored debt can only increase the sum charged
at zero. The cap is applied after each piece, never to the initial toll. -/
namespace TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges.Origin.Distance.Peak.ReturnBias.Record.Level

open Excursion

def linked (d : Nat) : List Contest → Prop
  | [] => True
  | x::xs => x.deficit = d ∧ linked x.next xs

theorem linked_contests (start : SymbolField) (S : List Cell) (k : LineKey)
    (p : List Event) (d : Nat) (bs : List (List Event)) :
    linked d (contests start S k p d bs) := by
  induction bs generalizing p d with
  | nil => trivial
  | cons b bs ih => exact ⟨rfl,ih _ _⟩

def rise (x : Contest) := x.out - x.back

def charge (x : Contest) := if x.deficit = 0 then rise x else 0

theorem sum_charge (xs : List Contest) :
    onLevel (records xs) = (xs.map charge).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases d : x.deficit = 0 <;> by_cases g : 0 < x.gain <;>
      simp [records,onLevel,amount,charge,d,g] at ih ⊢ <;>
      simp only [Contest.gain,rise] at * <;> omega

/-- Track the origin of a zero entry through any number of neutral
pieces. A strict record and an exact return from below are distinct. -/
inductive Source where
  | below | opening | contact | immediate | delayed
  deriving DecidableEq, Repr

def advanceSource (s : Source) (x : Contest) : Source :=
  if x.out = x.back then (if s = .immediate then .delayed else s)
  else if x.out < x.back+x.deficit then .below
  else if x.out = x.back+x.deficit then .contact
  else .immediate

theorem gate (s : Source) (x : Contest) (ok : s = .below ↔ 0 < x.deficit) :
    (advanceSource s x = .below ↔ 0 < x.next) ∧
    (advanceSource s x = .immediate ↔ 0 < x.gain) ∧
    (advanceSource s x = .contact ↔
      (s = .contact ∧ x.out = x.back) ∨
      (0 < x.deficit ∧ x.out = x.back+x.deficit)) := by
  unfold advanceSource Contest.next Contest.gain
  cases s <;> grind

def credit (which s : Source) : List Contest → Nat
  | [] => 0
  | x::xs => (if which = s then rise x else 0) + credit which (advanceSource s x) xs

theorem by_source (xs : List Contest) (d : Nat) (h : linked d xs) (s : Source)
    (ok : s = .below ↔ 0 < d) :
    let g := fun a => credit a s xs
    onLevel (records xs) = g .opening + g .contact + g .immediate + g .delayed := by
  rw [sum_charge]
  induction xs generalizing d s with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨rfl,h⟩ := h
    have tail := ih x.next h (advanceSource s x) (gate s x ok).1
    simp only [credit, List.map_cons, List.sum_cons]
    cases s <;> simp [charge] at ok tail ⊢ <;> split <;> omega

def step (c z : Nat) (x : Contest) := min c (z+x.back-x.out)

def capped (c z : Nat) : List Contest → Nat
  | [] => 0
  | x::xs => (if z = 0 then rise x else 0) + capped c (step c z x) xs

theorem antitone (xs : List Contest) {c e z w : Nat} (le : c ≤ e) (left : z ≤ w) :
    capped e w xs ≤ capped c z xs := by
  induction xs generalizing z w with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    have tail := ih (z := step c z x) (w := step e w x) (by unfold step; omega)
    simp only [capped]
    split <;> split <;> omega

theorem upper (xs : List Contest) {d z : Nat} (h : linked d xs) (le : z ≤ d) (c : Nat) :
    onLevel (records xs) ≤ capped c z xs := by
  rw [sum_charge]
  induction xs generalizing d z with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    obtain ⟨rfl,h⟩ := h
    have tail := ih h (show step c z x ≤ x.next by unfold step Contest.next; omega)
    simp only [List.map_cons,List.sum_cons,charge,capped]
    split <;> split <;> omega

def total (caps : LineKey → Nat) (start : SymbolField) (S : List Cell) (ks : List LineKey)
    (bs : List (List Event)) :=
  (ks.map fun k => capped (caps k) (tolerance S k) (line start S k bs)).sum

theorem aggregate (caps : LineKey → Nat) (start : SymbolField) (S : List Cell)
    (ks : List LineKey) (bs : List (List Event)) :
    onLevel (records (all start S ks bs)) ≤ total caps start S ks bs := by
  rw [sum_charge]
  induction ks with
  | nil => exact Nat.le_refl _
  | cons k ks ih =>
    have h := upper _ (linked_contests start S k [] (tolerance S k) bs) (Nat.le_refl _) (caps k)
    rw [sum_charge] at h
    simp only [all, List.flatMap_cons, List.map_append, List.sum_append, total,
      List.map_cons, List.sum_cons] at ih ⊢
    exact Nat.add_le_add h ih

/-- A sufficient test with a bounded counter per line. The jumps
from below and the intralap allowance still refer to the true walk. -/
theorem square_of_cap (σ : SymbolField) (hb : BlockAligned σ) (a n : Nat)
    (ks : List LineKey) (caps : LineKey → Nat) :
    let t := trace σ a n
    let S := touched t
    let start := (W σ a).symbols
    let bs := lapPartition σ hb a n
    let rs := records (all start S ks bs)
    let U := total caps start S ks bs
    let B := fromBelow rs
    let E := extra start S ks bs
    let s := (Excursion.pool 32 t).length
    let O := outside start S ks t
    U*U + 2*(B*B) + 6*(E*E) ≤ 24*s → O*O ≤ 40*s := by
  intro t S start bs rs U B E s O joint
  have h : onLevel rs ≤ U := aggregate caps start S ks bs
  have sum : O ≤ onLevel rs+B+E := (components σ hb a n ks).2.1
  exact square O U B E s (by omega) joint

end TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges.Origin.Distance.Peak.ReturnBias.Record.Level
