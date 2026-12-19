import TurmiteLean.Highways.SingleRight.GridSound

/-! The last corner is precisely the previous winning site. A
three-distance key determines a local transition in any orientation
after the first right. The caller still owns the rest of the tape. -/

namespace TurmiteLean.Highways.SingleRight.KernelMachine.Quick

local notation "L" => Parity.turnLeft

variable {m o : Nat} {z : Grid}

private theorem resetAt (s : Nat) (h : Side) (v : Four) :
    let r := sweep s h v
    (order r.heading (unorder h r.vals)).a = s := by
  simp only [sweep,Bool.cond_eq_ite]
  split <;> (try split) <;> (try split) <;> cases h <;> rfl

private theorem back (w : Grid) (ok : (hop w).ok = true) :
    corner (hop w) o (L (L (L (hop w).h))) = corner w o w.h := by
  cases h : w.h <;> simp [corner,hop,h,Parity.turnLeft,Nat.ble_eq] at ok ⊢ <;> omega

/-- No shared past or shared global position is required. -/
theorem fourth (u : Valid m o z) (hm : m+1 < 4096) (ok : (advance m z).ok = true) :
    (view m (advance m z)).d = m+1 := by
  let r := sweep (m+1) z.h (view m z)
  let w := place m z r
  have b : r.vals.bound m := sweep_bound (view_bound u) true
  have old : corners m w = unorder z.h r.vals := by
    have eq := placed z hm b
    change order z.h (corners m w) = r.vals at eq
    rw [← eq]
    cases h : z.h <;> rfl
  change (view m (hop w)).d = _
  have e := (ordered m o (hop w) (hop w).h).2.2.2
  change dist _ _ _ _ = (view m (hop w)).d at e
  rw [← e,back w ok,hop_dist,(ordered m o w w.h).1,old]
  exact resetAt (m+1) z.h (view m z)

/-- The winning index is measured leftwards from the head. -/
structure Edit where
  index : Nat
  vals : Four
  elapsed : Nat

def Edit.atHeading (p : Edit) (h : Side) : Result :=
  ⟨if p.index = 0 then h else if p.index = 1 then L h else L (L h),p.vals,p.elapsed⟩

def template (s a b c : Nat) : Edit :=
  if a ≤ b ∧ a ≤ c then ⟨0,⟨s,b-a,c-a,s-a⟩,4*a⟩
  else if b ≤ c then ⟨1,⟨a-(b+1),s,c-b,s-b⟩,4*b+1⟩
  else ⟨2,⟨a-(c+1),b-(c+1),s,s-c⟩,4*c+2⟩

private theorem least (a b : Nat) : smaller a b = min a b := by
  simp only [smaller,Bool.cond_eq_ite,Nat.ble_eq,Nat.min_def]

theorem fromThree (s a b c : Nat) (h : Side) (hc : c ≤ s) :
    sweep s h ⟨a,b,c,s⟩ = (template s a b c).atHeading h := by
  simp only [sweep,least,Nat.sub_eq,Nat.add_eq,Nat.mul_eq,Nat.pred_eq_sub_one,
    Bool.cond_eq_ite,Nat.beq_eq,template]
  by_cases l : a ≤ b ∧ a ≤ c
  · rw [show min (min a b) (min c s) = a by omega,ite_eq_left l]
    simp [Edit.atHeading]
  rw [ite_eq_right l]
  by_cases p : b ≤ c
  · rw [show min (min a b) (min c s) = b by omega,ite_eq_left p]
    simp [Edit.atHeading,show a-b ≠ 0 by omega,show a-b-1 = a-(b+1) by omega]
  rw [show min (min a b) (min c s) = c by omega,ite_eq_right p]
  simp [Edit.atHeading,show a-c ≠ 0 by omega,show b-c ≠ 0 by omega,
    show a-c-1 = a-(c+1) by omega,show b-c-1 = b-(c+1) by omega]

def key (m : Nat) (w : Grid) : Nat × Nat × Nat :=
  let v := view m w
  (v.a,v.b,v.c)

/-- Reuse a computation from any other square with the same three
values. The lookup source need not itself be a reachable grid. -/
theorem reuse (u : Valid m o z) (hm : m+1 < 4096) (ok : (advance m z).ok = true)
    (w : Grid) (same : key m (advance m z) = key m w) :
    let y := advance m z
    let v := view m w
    sweep (m+1) y.h (view m y) = (template (m+1) v.a v.b v.c).atHeading y.h := by
  have hu : Valid m o (advance m z) := by
    intro p
    unfold advance
    rw [hop_dist]
    exact place_valid u hm (sweep_bound (view_bound u) true) p
  have d := fourth u hm ok
  have c := (view_bound hu).2.2.1
  simp only [key, Prod.mk.injEq] at same
  dsimp only
  rw [← same.1,← same.2.1,← same.2.2]
  generalize view m (advance m z) = v at d c ⊢
  cases v
  simp only at d c
  subst_vars
  exact fromThree _ _ _ _ _ c

end TurmiteLean.Highways.SingleRight.KernelMachine.Quick
