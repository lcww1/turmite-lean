import Examples
import Weighted
namespace Nine
open Role

-- Independent local histories, with none of the contacts imposed.
def Feasible (x y : Nat) :=
  ∃ f g l a b c, Complete F f a ∧ Complete G g b ∧ Complete H l c ∧
    central a 2 + central b 0 = x ∧ sides b + sides c = y

theorem attain {s h x y} (w : Complete G s h)
    (q : score G h = x + y) (r : score W h = 2*x + y) : Feasible x (y+3) := by
  obtain ⟨f,a,A,z,_⟩ := witnessf
  obtain ⟨l,c,C,v,_⟩ := witnessh
  obtain ⟨_,ra⟩ := A.1
  obtain ⟨_,rb⟩ := w.1
  obtain ⟨_,rc⟩ := C.1
  have ha := (pieces ra).1
  have hb := (pieces rb).2.1
  have hc := (pieces rc).2.2
  rw [decompose rb] at r
  refine ⟨f,s,l,a,h,c,A,w,C,?_⟩
  unfold central sides at *
  omega

theorem sharp45 : Feasible 4 5 := by
  obtain ⟨_,_,w,q,r⟩ := witnessg6
  exact attain (x:=4) (y:=2) w q r

theorem sharp53 : Feasible 5 3 := by
  obtain ⟨_,_,w,q,r⟩ := witnessg5
  exact attain (x:=5) (y:=0) w q r

-- With total group weight p+q, the largest possible separation is (p+q)/3.
theorem optimalWeights {p q gap : Nat}
    (bound : ∀ x y, Feasible x y → p*x + q*y + gap ≤ p*5 + q*4) :
    3*gap ≤ p+q ∧ (3*gap = p+q → p = 2*q) := by
  have a := bound _ _ sharp45
  have b := bound _ _ sharp53
  omega

theorem optimalGap {x y : Nat} (w : Feasible x y) : 2*x + y + 1 ≤ 2*5 + 4 := by
  obtain ⟨_,_,_,_,_,_,a,b,c,rfl,rfl⟩ := w
  have := thirteen a b c
  omega

#print axioms sharp45
#print axioms sharp53
#print axioms optimalWeights
#print axioms optimalGap
end Nine
