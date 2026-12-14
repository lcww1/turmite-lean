import TurmiteLean.Highways.SingleRight.QuickMachine

/-! The continuation step implements exactly one grid advance. -/

namespace TurmiteLean.Highways.SingleRight.KernelMachine.Quick

local notation "L" => Parity.turnLeft
variable {m o : Nat} {z : Grid}

def feed (k : Cont) (z : Grid) (u : Nat) : Grid :=
  k z.x u z.h z.low z.high z.below z.above z.clock z.ok

def upwards : Side → Nat
  | .north | .west => 1
  | .south | .east => 0

noncomputable def send (k : Cont) (z : Grid) (u : Nat) : Out := fun a b c d dt h =>
  let v := unorder z.h ⟨a,b,c,d⟩
  move k z.x u (changeRow z.low z.x v.c v.d) (changeRow z.high z.x v.b v.a)
    z.below z.above (z.clock+dt) z.ok h

theorem arrange (k : Cont) (m u : Nat) (z : Grid) :
    let v := view m z
    feed (step m k) z u = choose (m+1) v.a v.b v.c (send k z u) z.h (L z.h) (L (L z.h)) := by
  cases z with
  | mk x y h => cases h <;> rfl

private theorem toIte (p : Bool) (x y : Grid) :
    Bool.rec y x p = if p = true then x else y := by cases p <;> rfl

private theorem choice (s a b c : Nat) (hc : c ≤ s) (f : Out) (h : Side) :
    let r := sweep s h ⟨a,b,c,s⟩
    choose s a b c f h (L h) (L (L h)) =
      f (a ^^^ r.vals.a) (b ^^^ r.vals.b) (c ^^^ r.vals.c) (s ^^^ r.vals.d)
        (r.moves+1) r.heading := by
  simp only [choose,toIte,Nat.ble_eq,fromThree s a b c h hc,template]
  by_cases p : a ≤ b
  · rw [ite_eq_left p]
    by_cases e : a ≤ c
    · rw [ite_eq_left e,ite_eq_left (And.intro p e)]; rfl
    · rw [ite_eq_right e,ite_eq_right (by omega),ite_eq_right (by omega)]; rfl
  rw [ite_eq_right p,ite_eq_right (show ¬(a ≤ b ∧ a ≤ c) by omega)]
  split <;> rfl

private theorem chooseView (s : Nat) (v : Four) (hc : v.c ≤ s) (hd : v.d = s)
    (f : Out) (h : Side) :
    let r := sweep s h v
    choose s v.a v.b v.c f h (L h) (L (L h)) =
      f (v.a ^^^ r.vals.a) (v.b ^^^ r.vals.b) (v.c ^^^ r.vals.c) (v.d ^^^ r.vals.d)
        (r.moves+1) r.heading := by
  cases v with
  | mk a b c d =>
    change d = s at hd
    subst d
    exact choice s a b c hc f h

private theorem send_eq (k : Cont) (u : Nat) (r : Result) (hm : m+1 < 4096)
    (hr : r.vals.bound m) :
    let v := view m z
    send k z u (v.a ^^^ r.vals.a) (v.b ^^^ r.vals.b) (v.c ^^^ r.vals.c)
      (v.d ^^^ r.vals.d) (r.moves+1) r.heading =
    feed k (hop (place m z r)) (u+upwards r.heading) := by
  obtain ⟨a,b,c,d⟩ := hr
  have h := changed m z.low z.x
  have hh := changed m z.high z.x
  have lt : m < 4096 := by omega
  cases e : z.h <;>
    simp only [view,order,corners,send,e,unorder,place] <;>
    rw [h _ _ lt (by omega) (by omega),hh _ _ lt (by omega) (by omega)]
  all_goals cases r with
  | mk head => cases head <;> rfl

def winner (m : Nat) (z : Grid) := (paint m (m+1) z).h

theorem one (k : Cont) (u : Nat) (hm : m+1 < 4096) (valid : Valid m o z)
    (last : (view m z).d = m+1) :
    feed (step m k) z u = feed k (advance m z) (u+upwards (winner m z)) := by
  rw [arrange,chooseView _ _ (view_bound valid).2.2.1 last]
  exact send_eq _ _ _ hm (sweep_bound (view_bound valid) true)

end TurmiteLean.Highways.SingleRight.KernelMachine.Quick
