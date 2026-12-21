import Sites
namespace Sweeper.Memory.Back
set_option maxRecDepth 300000
set_option maxHeartbeats 500000000

def bounded (s : List Site) (l u p m b v : Int) := s.all fun a =>
    decide (l ≤ a.2 ∧ a.2 ≤ u ∧ -18 ≤ a.1 ∧ a.1 ≤ 18 ∧
      a.1-a.2 ≤ p ∧ -a.1-a.2 ≤ m ∧ a.1+a.2 ≤ b ∧ -a.1+a.2 ≤ v)
theorem box {s l u p m b v x z h} (ok : bounded s l u p m b v) (mem : slab h s x z) :
    l ≤ z-h ∧ z-h ≤ u ∧ -18 ≤ x ∧ x ≤ 18 ∧
      x-(z-h) ≤ p ∧ -x-(z-h) ≤ m ∧ x+(z-h) ≤ b ∧ -x+(z-h) ≤ v :=
  of_decide_eq_true (List.all_eq_true.mp ok (x,z-h) mem)

def ends (q : Nat) := decide (northB q).Nodup &&
  bounded (northB q) (-31) 17 (northP q) 24 40 40 &&
  (northB q).any (fun a => decide (a.1-a.2=northP q)) &&
  (northB q).any (fun a => decide (-a.1-a.2=24)) &&
  bounded (northA q) (-31) 18 60 60 60 60 &&
  decide (((northC q).map (fun a => (a.1+3,a.2+1)))=northA ((q+1)%3))

theorem northCheck (q : Nat) (hq : q<3) : ends q := by
  rcases (show q=0 ∨ q=1 ∨ q=2 by omega) with rfl|rfl|rfl <;> decide +kernel

def north (q : Nat) := slab 0 (northB q)

theorem northOK {q : Nat} (hq : q<3) :
    Size (north q) (northB q).length ∧
    (∀ x z, north q x z → z<18 ∧ x-z≤northP q ∧ -x-z≤24 ∧ x+z≤40 ∧ -x+z≤40) ∧
    (∃ x z, north q x z ∧ x-z=northP q) ∧ (∃ x z, north q x z ∧ -x-z=24) ∧
    (∀ x z, slab 0 (northA q) x z → x≤18) ∧
    (∀ x z, slab 0 (northC q) x z ↔ slab 0 (northA ((q+1)%3)) (x+3) (z+1)) := by
  have g:=northCheck q hq
  simp only [ends,Bool.and_eq_true,decide_eq_true_eq,List.any_eq_true] at g
  obtain ⟨⟨⟨⟨⟨nd,h⟩,⟨⟨x,z⟩,s,u⟩⟩,⟨⟨y,w⟩,v,i⟩⟩,b⟩,e⟩:=g
  refine ⟨slabSize _ nd,?_,⟨x,z,by simpa [north,slab] using s,u⟩,⟨y,w,by simpa [north,slab] using v,i⟩,?_,?_⟩
  · intro a c r;have:=box h r;omega
  · intro a c r;have:=box b r;omega
  · intro a c
    rw [slab,slab,←e]
    simp

def lowCheck (s : List Site) (u p v : Int) (len : Nat) :=
   decide (s.Nodup ∧ s.length=len) && bounded s u 19 40 40 p v &&
     s.any (fun a => decide (a.1+a.2=p)) && s.any (fun a => decide (-a.1+a.2=v))

theorem south1 : lowCheck southA (-17) 19 15 69 := by decide +kernel
theorem south2 : lowCheck southB (-18) 17 19 73 := by decide +kernel

def bot (n : Nat) (s : List Site) := slab (2*n) s

theorem botOK {s u p v len} (n : Nat) (b : lowCheck s u p v len) :
    Size (bot n s) len ∧
    (∀ x z, bot n s x z → 2*(n:Int)+u≤z ∧ x≤18 ∧ x-z≤40-2*(n:Int) ∧ -x-z≤40-2*(n:Int) ∧
      x+z≤2*(n:Int)+p ∧ -x+z≤2*(n:Int)+v) ∧
    (∃ x z, bot n s x z ∧ x+z=2*(n:Int)+p) ∧ (∃ x z, bot n s x z ∧ -x+z=2*(n:Int)+v) := by
  simp only [lowCheck,Bool.and_eq_true,decide_eq_true_eq,List.any_eq_true] at b
  obtain ⟨⟨⟨⟨nd,rfl⟩,b⟩,⟨⟨x,z⟩,l,u⟩⟩,⟨⟨y,w⟩,r,t⟩⟩:=b
  refine ⟨slabSize _ nd,?_,⟨x,z+2*n,by simpa [bot,slab] using l,?_⟩,⟨y,w+2*n,by simpa [bot,slab] using r,?_⟩⟩
  · intro a c h;have:=box b h;omega
  · change x+z=_ at u;omega
  · change -y+w=_ at t;omega

theorem shiftFloor : (southB.map (fun a => (a.1+3,a.2-1))).Perm (rowR (-19)++rowR (-18)++southA) := by
  decide +kernel
end Sweeper.Memory.Back
