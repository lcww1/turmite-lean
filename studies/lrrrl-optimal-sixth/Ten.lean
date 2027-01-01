import Closing
import Individual
import ExtraProof
import CertB
namespace Nine
open Role

theorem hitSum (w : List Visit) (i : Nat) :
    early w i = hit w i 1 + hit w i 2 + hit w i 3 ∧
    exterior w i = hit w i 5 + hit w i 10 := by
  induction w with
  | nil => simp [early,hit,exterior]
  | cons v w ih =>
    by_cases h : v.i = i
    · by_cases r : v.r = 0 <;>
        rcases (show v.t = 1 ∨ v.t = 2 ∨ v.t = 3 ∨ v.t = 5 ∨ v.t = 10 ∨
          (v.t ≠ 1 ∧ v.t ≠ 2 ∧ v.t ≠ 3 ∧ v.t ≠ 5 ∧ v.t ≠ 10) by omega) with a|a|a|a|a|⟨a,b,c,d,e⟩ <;>
        simp_all [early,hit,exterior] <;> omega
    · simpa [early,hit,exterior,h] using ih

theorem extraIsHit (w : List Visit) : Extra.extra w = hit w 0 5 := by
  simp [Extra.extra,Extra.bonus,hit,Bool.and_assoc,Bool.and_left_comm,Bool.and_comm]

theorem sixth {g b} (B : Complete G g b) : score G b + hit b 0 5 ≤ 6 := by
  rw [←extraIsHit]
  exact Extra.certified checkedB (by decide +kernel) (by decide) B

theorem nineOfTen {z} (w : Possible z) : dot best z + 1 ≤ dot best need := by
  obtain ⟨_,_,_,a,b,c,A,B,C,rfl⟩ := w
  have x := capF A
  have y := sixth B
  have z := capH C
  unfold Verdict at z
  obtain ⟨_,ra⟩ := A.1
  obtain ⟨_,rb⟩ := B.1
  obtain ⟨_,rc⟩ := C.1
  have ha := (pieces ra).1
  have hb := (pieces rb).2.1
  have hc := (pieces rc).2.2
  have aa := hitSum a 2
  have bb := hitSum b 0
  have bc := hitSum b 1
  have bd := hitSum b 3
  have cb := hitSum c 1
  have cd := hitSum c 3
  simp only [dot,best,need,card]
  omega

theorem impossible : ¬ Possible need := by
  intro w
  have := nineOfTen w
  omega

#print axioms sixth
#print axioms nineOfTen
#print axioms impossible
end Nine
