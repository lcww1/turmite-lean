import Fifth
namespace Fifth
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000
def play (p : Nat) (c : Count) : List Nat → Nat × Count
  | [] => (p,c)
  | i::w => play (group p i).p (add c (group p i)) w

def ok (w : List Nat) := w.all fun i => entries.contains i
theorem follow {p : Nat} {c : Count} {w : List Nat} (h : Path p c) (good : ok w = true) :
    Path (play p c w).1 (play p c w).2 := by
  induction w generalizing p c with
  | nil => exact h
  | cons i w ih =>
    simp only [ok,List.all_cons, Bool.and_eq_true,List.contains_iff_mem] at good
    exact ih (Path.snoc h good.1) good.2

def headW := [3,0,0,0,2,1,2,2]
def loopW := [2,3,1,0,1,1]
def tailW := [2,1,3,1,2,2,2,0,0,0,3,3]
def mid := play 0 zero headW
def last := play mid.1 mid.2 tailW

deriving instance DecidableEq for Count

def more (c : Count) (n : Nat) : Count :=
  ⟨c.age+n,c.hits+n,c.Q+2*n,c.q0+n,c.sides+n,c.m0+2*n,c.m1,c.m2⟩

theorem shift {p : Nat} {c : Count} (w : List Nat) (n : Nat) (h : 0 < c.age) :
    play p (more c n) w = ((play p c w).1,more (play p c w).2 n) := by
  induction w generalizing p c with
  | nil => rfl
  | cons i w ih =>
    have e : add (more c n) (group p i) = more (add c (group p i)) n := by
      simp only [add, more, tick, Count.mk.injEq]
      simp only [show c.age+n ≠ 0 by omega,show c.age ≠ 0 by omega,false_and,ite_false,and_true]
      omega
    have t : 0 < (add c (group p i)).age := by
      simp only [add,tick]
      split <;> omega
    simp only [play,e]
    exact ih t

theorem pump (n : Nat) : Path mid.1 (more mid.2 n) := by
  induction n with
  | zero => exact follow (w:=headW) Path.nil (by decide +kernel)
  | succ n ih =>
    have path := follow (w:=loopW) ih (by decide +kernel)
    rw [shift loopW n (by decide +kernel),
        show play mid.1 mid.2 loopW = (mid.1,more mid.2 1) by decide +kernel] at path
    have eq : more (more mid.2 1) n = more mid.2 (n+1) := by
      simp only [more,Count.mk.injEq]
      simp only [and_true]
      omega
    change Path mid.1 (more (more mid.2 1) n) at path
    exact eq ▸ path

theorem many (n : Nat) :
    ∃ c, Path finish c ∧ c.age = n+3 ∧ c.hits = n+3 ∧ c.Q = 2*(n+3)+4 := by
  have path := follow (w:=tailW) (pump n) (by decide +kernel)
  rw [shift tailW n (by decide +kernel)] at path
  have e : play mid.1 mid.2 tailW = (finish,⟨3,3,10,6,1,7,6,3⟩) := by decide +kernel
  rw [e] at path
  refine ⟨_,path,?_⟩
  simp only [more]
  omega

theorem sharp (i : Nat) (hi : 1 ≤ i) :
    ∃ c, Path finish c ∧ 2 ≤ c.age ∧ c.hits = i ∧ c.Q = max 8 (2*i+4) := by
  match i with
  | 0 => omega
  | 1 =>
    exact ⟨_,follow (w:=[0,0,0,0,1,1,3,0,0,0,0,0,0]) Path.nil (by decide +kernel),by decide +kernel⟩
  | 2 =>
    exact ⟨_,follow (w:=[0,0,0,0,3,2,0,0,0,3,3,3,3]) Path.nil (by decide +kernel),by decide +kernel⟩
  | n+3 =>
    obtain ⟨c,h,a,b,q⟩ := many n
    exact ⟨c,h,by omega,b,by omega⟩

theorem bestConstants :
    (∃ c, Path finish c ∧ 2 ≤ c.age ∧ 3*c.m0+4*c.m2 = 23) ∧
    (∃ c, Path finish c ∧ 3 ≤ c.age ∧ 2*c.m0+2*c.Q+c.q0+3*c.sides = 26) ∧
    (∃ c, Path finish c ∧ 2 ≤ c.hits ∧ 3*c.m0+2*c.m1+2*c.m2 = 26) := by
  exact ⟨⟨_,follow (w:=[0,0,0,0,1,1,3,0,0,0,0,0,0]) Path.nil (by decide +kernel),by decide +kernel⟩,
    ⟨_,follow (w:=[0,0,3,2,2,2,2,2,2,2,2,0,1,2,3,2,0,1,1,2,3,3,0,0]) Path.nil (by decide +kernel),by decide +kernel⟩,
    ⟨_,follow (w:=[1,0,0,0,0,1,1,1,1,0,1,1,2,3,3,0]) Path.nil (by decide +kernel),by decide +kernel⟩⟩

#print axioms sharp
#print axioms bestConstants
end Fifth
