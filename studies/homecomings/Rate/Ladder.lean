import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Ring
/-! A uniform finite witness. True = R, integer height, entry at (0,0) heading north.
Fuel is only a bound on the number of transitions examined. -/
namespace TurmiteLean.Redraw.Probability.Rate
noncomputable section

abbrev Field := ℤ → ℤ → Bool

def walk (w : Field) : ℕ → ℤ → ℤ → ℤ → ℤ → Option ℤ
  | 0, _, _, _, _ => none
  | n+1, x, y, dx, dy =>
    if y < 0 then some x
    else if w x y then walk w n (x+dy) (y-dx) dy (-dx)
    else walk w n (x-dy) (y+dx) (-dy) dx

def middle (h : ℕ) : ℤ := -((h : ℤ) % 2)
def dir (b : Bool) : ℤ := if b then 1 else -1

def strip (w : Field) (h : ℕ) : Prop :=
  ∀ i : ℕ, i < h → w (-2) i = false ∧ w (-1) i = true ∧
    w 0 i = false ∧ w 1 i = true

theorem middlePairs (h : ℕ) :
    (middle h = 0 ∧ middle (h+1) = -1) ∨
    (middle h = -1 ∧ middle (h+1) = 0) := by unfold middle; omega

theorem ascent (w : Field) (h n : ℕ) (a : strip w h) :
    walk w (2*h+n) 0 0 0 1 = walk w n (middle h) h 0 1 := by
  induction h generalizing n with
  | zero => simp [middle]
  | succ h ih =>
    rw [show 2*(h+1)+n = 2*h+(n+2) by omega, ih _ (fun i j => a i (by omega))]
    obtain ⟨u,v,l,r⟩ := a h (by omega)
    have h0 : ¬ (h:ℤ) < 0 := by omega
    rcases middlePairs h with ⟨e,f⟩|⟨e,f⟩ <;>
      simp [walk,e,f,v,l,h0]

theorem descent (w : Field) (h n : ℕ) (a : strip w h) (b : Bool) :
    walk w (2*h+n+1) (middle h + dir b) (h-1) 0 (-1) = some (dir b) := by
  induction h with
  | zero => simp [walk, middle]
  | succ h ih =>
    have old := ih (fun i j => a i (by omega))
    obtain ⟨u,v,l,r⟩ := a h (by omega)
    rw [show 2*(h+1)+n+1 = (2*h+n+1)+2 by omega]
    have ht : ((h+1:ℕ):ℤ)-1 = h := by omega
    rw [ht]
    generalize 2*h+n+1 = N at old ⊢
    have h0 : ¬ (h:ℤ) < 0 := by omega
    rcases middlePairs h with ⟨e,f⟩|⟨e,f⟩ <;> cases b <;>
      simp only [e,f,dir, Bool.false_eq_true, ite_false, ite_true] at old ⊢ <;>
      simp [walk,h0,u,v,l,r,sub_eq_add_neg] at old ⊢ <;> exact old

def cap (w : Field) (h : ℕ) (odd : Bool) : Prop :=
  let m := middle h
  w (m-1) h = false ∧
    if odd then w m h = true ∧ w m (h+1) = false ∧ w (m+1) (h+1) = false
    else w (m+1) h = true

def markedTurn (w : Field) (h : ℕ) (odd : Bool) :=
  w (middle h + if odd then 1 else 0) h

theorem pivotal (w : Field) (h : ℕ) (odd : Bool)
    (a : strip w h) (c : cap w h odd) :
    walk w (4*h+7) 0 0 0 1 = some (dir (markedTurn w h odd)) := by
  rw [show 4*h+7 = 2*h+(2*h+1+6) by omega, ascent _ _ _ a]
  have h0 : ¬ (h:ℤ) < 0 := by omega
  have h1 : ¬ (h:ℤ)+1 < 0 := by omega
  have short (b : Bool) := descent w h 4 a b
  have long := descent w h 0 a false
  rw [show 2*h+4+1 = 2*h+1+4 by omega] at short
  generalize 2*h+1 = N at short long ⊢
  cases odd with
  | false =>
    simp [cap] at c
    obtain ⟨left,right⟩ := c
    rw [sub_eq_add_neg] at left
    cases t : w (middle h) h
    · have d := short false
      change walk w (N+4+2) _ _ _ _ = _
      generalize N+4 = M at d ⊢
      simp [walk,h0,left,dir,markedTurn,t,sub_eq_add_neg] at d ⊢
      exact d
    · have d := short true
      change walk w (N+4+2) _ _ _ _ = _
      generalize N+4 = M at d ⊢
      simp [walk,h0,right,dir,markedTurn,t] at d ⊢
      exact d
  | true =>
    simp [cap] at c
    obtain ⟨left,m,top,corner⟩ := c
    rw [sub_eq_add_neg] at left
    cases t : w (middle h+1) h
    · simp [walk,h0,h1,m,t,top,corner,left,dir,markedTurn,sub_eq_add_neg] at long ⊢
      exact long
    · have d := short true
      change walk w (N+4+2) _ _ _ _ = _
      generalize N+4 = M at d ⊢
      simp [walk,h0,m,t,dir,markedTurn] at d ⊢
      exact d

end
end TurmiteLean.Redraw.Probability.Rate

