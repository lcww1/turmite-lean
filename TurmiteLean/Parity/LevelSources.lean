import TurmiteLean.Parity.ZeroDeficit

/-! A previous outward contributor cannot pay at the next change of
score without an intervening outward exit. This includes exact contacts
from below. Separate them from immediate and delayed continuations. -/
namespace TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges.Origin.Distance.Peak.ReturnBias.Record.Level

open Excursion

/-- Count earlier sources with at least one outward exit in the gap
between these two pieces. This is known before the second piece. -/
def reload (start : SymbolField) (k : LineKey) (p b mid : List Event) (c : Cell) :=
  if outsideSign k ∈ (exits c mid).map directionSign then matchAt start k p b c else 0

def reloaded (start : SymbolField) (S : List Cell) (k : LineKey) (p b mid : List Event) :=
  ((S.filter fun c => siteLine c == k).map (reload start k p b mid)).sum

theorem across_pause (σ : SymbolField) (hb : BlockAligned σ) (start : SymbolField)
    (S : List Cell) (k : LineKey) (p b mid t : List Event) (piece : LapPiece σ hb b) :
    firstMatches (outsideSign k) start S k p b +
      firstMatches (outsideSign k) start S k (p++b++mid) t ≤
        capacity S k + reloaded start S k p b mid := by
  have single (c : Cell) : matchAt start k p b c + matchAt start k (p++b++mid) t c ≤
      1 + reload start k p b mid c := by
    have bound (q u : List Event) : matchAt start k q u c ≤ 1 := by
      unfold matchAt meets
      split <;> omega
    have a := bound p b
    have d := bound (p++b++mid) t
    unfold reload
    split
    · omega
    · rename_i no
      by_cases one : matchAt start k p b c = 1
      · have veto : matchAt start k (p++b++mid) t c ≠ 1 :=
          fun two => no (repeat_requires_exit σ hb start k p b mid t c piece one two)
        omega
      · omega
  unfold firstMatches capacity reloaded
  induction S.filter (fun c => siteLine c == k) with
  | nil => exact Nat.le_refl _
  | cons c cs ih =>
    have := single c
    unfold matchAt at this
    simp only [List.map_cons,List.sum_cons,List.length_cons]
    omega

/-- Flat means equal match counts, including a piece where both are
positive. The entire stretch preserves the incoming deficit. -/
def flat (start : SymbolField) (S : List Cell) (k : LineKey) (p : List Event) :
    List (List Event) → Prop
  | [] => True
  | b::bs =>
    let x := entry start S k p b 0
    x.out = x.back ∧ flat start S k (p++b) bs

theorem skip_flat (start : SymbolField) (S : List Cell) (k : LineKey) (p : List Event)
    (mid : List (List Event)) (neutral : flat start S k p mid) (d : Nat) (t : List Event) :
    (contests start S k p d (mid++[t])).drop mid.length =
      [entry start S k (p++mid.flatten) t d] := by
  induction mid generalizing p with
  | nil => simp [contests]
  | cons b mid ih =>
    have h : (entry start S k p b d).next = d := by
      have eq := neutral.1
      simp only [Contest.next,entry] at eq ⊢
      omega
    simp only [List.cons_append,contests,List.length_cons,List.drop_succ_cons,h,
      List.flatten_cons,ih (p++b) neutral.2,List.append_assoc]

/-- The last nonflat change must either land exactly at the high or
break a record. Charge both gains, the earlier debt and both inward
counts against line capacity plus distinct sources reloaded in between. -/
theorem previous_change (σ : SymbolField) (hb : BlockAligned σ) (start : SymbolField)
    (S : List Cell) (k : LineKey) (p b : List Event) (mid : List (List Event))
    (t : List Event) (d : Nat) (piece : LapPiece σ hb b)
    (neutral : flat start S k (p++b) mid) :
    let x := entry start S k p b d
    let y := entry start S k (p++b++mid.flatten) t x.next
    x.out ≠ x.back → 0 < charge y →
      (contests start S k p d (b::(mid++[t]))).drop (mid.length+1) = [y] ∧
      (0 < x.gain ∨ (0 < d ∧ x.out = x.back+d)) ∧
      x.gain + charge y + d + x.back + y.back ≤
        capacity S k + reloaded start S k p b mid.flatten := by
  intro x y change paid
  have cap : x.out + y.out ≤ capacity S k + reloaded start S k p b mid.flatten :=
    across_pause σ hb start S k p b mid.flatten t piece
  have a : x.deficit = d := rfl
  have z : y.deficit = x.next := rfl
  refine ⟨skip_flat start S k (p++b) mid neutral x.next t,?_⟩
  unfold charge rise at paid ⊢
  unfold Contest.next at z
  unfold Contest.gain
  split at paid <;> split <;> omega

def initial (d : Nat) : Source := if d = 0 then .opening else .below

def part (w : Source) (start : SymbolField) (S : List Cell)
    (ks : List LineKey) (bs : List (List Event)) :=
  (ks.map fun k => credit w (initial (tolerance S k)) (line start S k bs)).sum

theorem sources (start : SymbolField) (S : List Cell) (ks : List LineKey)
    (bs : List (List Event)) :
    let g := fun w => part w start S ks bs
    onLevel (records (all start S ks bs)) =
      g .opening + g .contact + g .immediate + g .delayed := by
  rw [sum_charge]
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    have ok : initial (tolerance S k) = .below ↔ 0 < tolerance S k := by
      unfold initial
      split <;> simp <;> omega
    have h := by_source _ _ (linked_contests start S k [] (tolerance S k) bs) _ ok
    rw [sum_charge] at h
    simp only [part, all, List.flatMap_cons, List.map_append, List.sum_append,
      List.map_cons, List.sum_cons, line] at h ih ⊢
    omega

def budget (t j w : Nat) := 4*(t*t+j*j) + 2*(w*w)

private theorem twice (a b : Nat) : (a+b)*(a+b) ≤ 2*(a*a+b*b) := by
  have h : (0 : Int) ≤ ((a : Int)-b)*(a-b) := by
    by_cases ab : b ≤ a
    · exact Int.mul_nonneg (by omega) (by omega)
    · rw [show ((a : Int)-b)*(a-b) = ((b : Int)-a)*(b-a) by grind]
      exact Int.mul_nonneg (by omega) (by omega)
  grind

/-- The loss is exactly 2(t-j)²+(t+j-w)². -/
theorem weighted_sources (t j w : Nat) : (t+j+w)*(t+j+w) ≤ budget t j w := by
  have := twice t j
  have := twice (t+j) w
  unfold budget
  omega

theorem source_bound (start : SymbolField) (S : List Cell) (ks : List LineKey)
    (bs : List (List Event)) :
    let g := fun w => part w start S ks bs
    let A := onLevel (records (all start S ks bs))
    A*A ≤ budget (g .opening + g .contact) (g .immediate) (g .delayed) := by
  intro g A
  unfold A
  rw [sources]
  exact weighted_sources _ _ _

theorem square_of_sources (σ : SymbolField) (hb : BlockAligned σ) (a n : Nat)
    (ks : List LineKey) :
    let t := trace σ a n
    let S := touched t
    let start := (W σ a).symbols
    let bs := lapPartition σ hb a n
    let g := fun w => part w start S ks bs
    let K := budget (g .opening + g .contact) (g .immediate) (g .delayed)
    let B := fromBelow (records (all start S ks bs))
    let E := extra start S ks bs
    let s := (Excursion.pool 32 t).length
    let O := outside start S ks t
    K + 2*(B*B) + 6*(E*E) ≤ 24*s → O*O ≤ 40*s := by
  intro t S start bs g K B E s O joint
  apply square_of_records σ hb a n ks
  exact Nat.le_trans (Nat.add_le_add_right
    (Nat.add_le_add_right (source_bound start S ks bs) _) _) joint

end TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges.Origin.Distance.Peak.ReturnBias.Record.Level
