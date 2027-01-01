import Opposite
namespace Corners

-- An entry list acts on the phase and tag. Its cost and hit increments
-- depend only on these two values, not on the previous visits or totals.
structure Effect where
  p : Nat
  tag : Nat
  h : Nat
  m : Nat
  deriving DecidableEq, Repr

def act : Nat → Nat → List Nat → Effect
  | p,t,[] => ⟨p,t,0,0⟩
  | p,t,i::is =>
    let s := run p i
    let e := act s.p (next t s) is
    ⟨e.p,e.tag,s.hits+e.h,s.x+s.y+e.m⟩

theorem append {p t h m a b u v : Nat} (w : List Nat)
    (ok : w.all (fun i => i ∈ entries) = true)
    (eq : act p t w = ⟨a,b,u,v⟩)
    (src : ∃ c, Path p c ∧ c.tag=t ∧ c.h=h ∧ c.x+c.y=m) :
    ∃ c, Path a c ∧ c.tag=b ∧ c.h=h+u ∧ c.x+c.y=m+v := by
  obtain ⟨c,g,rfl,rfl,rfl⟩ := src
  induction w generalizing p c u v with
  | nil =>
    simp only [act,Effect.mk.injEq] at eq
    obtain ⟨rfl,rfl,rfl,rfl⟩ := eq
    exact ⟨c,g,rfl,rfl,rfl⟩
  | cons i w ih =>
    simp only [List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at ok
    simp only [act,Effect.mk.injEq] at eq
    let s := run p i
    let e := act s.p (next c.tag s) w
    have tail : act s.p (add c s).tag w = ⟨a,b,e.h,e.m⟩ := by
      change e = _
      rw [← eq.1,← eq.2.1]
    obtain ⟨d,d1,d2,d3,d4⟩ := ih ok.2 (add c s) (Path.snoc g ok.1) tail
    refine ⟨d,d1,d2,?_,?_⟩
    · change d.h = c.h+s.hits+e.h at d3
      have z : s.hits+e.h=u := eq.2.2.1
      omega
    · change d.x+d.y = c.x+s.x+(c.y+s.y)+e.m at d4
      have z : s.x+s.y+e.m=v := eq.2.2.2
      omega

def Reach (p t h m : Nat) := ∃ c, Path p c ∧ c.tag=t ∧ c.h=h ∧ c.x+c.y=m
theorem empty : Reach 0 0 0 0 := ⟨{},.nil,rfl,rfl,rfl⟩

theorem cycleA (n : Nat) : Reach 505 13 (2+n) (5+2*n) := by
  induction n with
  | zero =>
    exact append (a:=505) (b:=13) (u:=2) (v:=5)
      [3,0,0,0,2,1,0,0,0,2,2,2] (by decide) (by decide +kernel) empty
  | succ n ih =>
    rw [show 5+2*(n+1)=5+2*n+2 by omega]
    exact append (a:=505) (b:=13) (u:=1) (v:=2) [0,0,1,2,3,1,2,3]
      (by decide) (by decide +kernel) ih

theorem cycleB (n : Nat) : Reach 543 13 (2+n) (6+2*n) := by
  induction n with
  | zero =>
    exact append (a:=543) (b:=13) (u:=2) (v:=6)
      [1,1,2,2,2,0,0,0,3,1,1,0,1,2,2] (by decide) (by decide +kernel) empty
  | succ n ih =>
    rw [show 6+2*(n+1)=6+2*n+2 by omega]
    exact append (a:=543) (b:=13) (u:=1) (v:=2) [3,1,1,0,1,2]
      (by decide) (by decide +kernel) ih

def minimum (early : Bool) (n : Nat) :=
  if n=0 then 2 else if early && n ≥ 2 then 2*n+6 else 2*n+4

theorem attain (early : Bool) (n : Nat) :
    ∃ c, Path finish c ∧ score early c = n ∧ c.x+c.y = minimum early n := by
  match n with
  | 0 =>
    obtain ⟨c,p,t,h,m⟩ := append (a:=finish) (b:=0) (u:=0) (v:=2) [0,2]
      (by decide) (by decide +kernel) empty
    exact ⟨c,p,by cases early <;> simp [score,Count.early,h],m⟩
  | 1 =>
    obtain ⟨c,p,t,h,m⟩ := append (a:=finish) (b:=4) (u:=1) (v:=6)
      [0,0,0,0,1,1,3,0,0,0,0,0,0] (by decide) (by decide +kernel) empty
    exact ⟨c,p,by cases early <;> simp [score,Count.early,h,t,recent],by cases early <;> exact m⟩
  | n+2 =>
    cases early with
    | false =>
      obtain ⟨c,p,t,h,m⟩ := append (a:=finish) (b:=13) (u:=0) (v:=3) [2,3]
        (by decide) (by decide +kernel) (cycleA n)
      exact ⟨c,p,by simp [score]; omega,by simp [minimum]; omega⟩
    | true =>
      obtain ⟨c,p,t,h,m⟩ := append (a:=finish) (b:=12) (u:=0) (v:=4) [1,3,0,3]
        (by decide) (by decide +kernel) (cycleB n)
      exact ⟨c,p,by simp [score,Count.early,t,recent]; omega,by simp [minimum]; omega⟩

theorem floorTwo {c} (p : Path finish c) : 2 ≤ c.x+c.y := by
  have a := safe p
  simp only [Safe] at a
  have test : (List.range 16).all (fun t => row finish t == 0 || 10 ≤ val (row finish t) 0) = true :=
    by decide +kernel
  have b := List.all_eq_true.mp test c.tag (List.mem_range.mpr a.2.1)
  simp only [Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq,a.2.2.1,false_or] at b
  omega

theorem sharp (early : Bool) (n : Nat) :
    (∀ c, Path finish c → score early c = n → minimum early n ≤ c.x+c.y) ∧
    (∃ c, Path finish c ∧ score early c = n ∧ c.x+c.y = minimum early n) := by
  refine ⟨?_,attain early n⟩
  intro c p eq
  have lo := floorTwo p
  have a := (opposite p).total
  have b := (opposite p).early
  have le : c.early ≤ c.h := Nat.sub_le _ _
  cases early <;> simp [score,minimum] at eq ⊢ <;> split <;> try omega
  split <;> omega

#print axioms sharp
end Corners
