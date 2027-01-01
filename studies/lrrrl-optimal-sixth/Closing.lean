import Balance
import CertF
import CertG
import CertH
namespace Nine
open Role

def exterior (h : List Visit) (i : Nat) :=
  (h.map fun v => if v.i == i && v.r == 0 && (v.t == 5 || v.t == 10) then 1 else 0).sum

def early (h : List Visit) (i : Nat) :=
  (h.map fun v => if v.i == i && v.r != 0 && (v.t == 1 || v.t == 2 || v.t == 3) then 1 else 0).sum

theorem pieces {s r j h} (w : Reach s r j h) :
    score F h = exterior h 2 + early h 2 ∧
    score G h = exterior h 0 + early h 0 + exterior h 1 + exterior h 3 ∧
    score H h = exterior h 1 + exterior h 3 := by
  induction w with
  | initial => simp [score,exterior,early]
  | @next s r j h i _ hi _ ih =>
    have cases4 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases cases4 with h0|h0|h0|h0 <;> subst i <;> by_cases hr : r = 0 <;>
      simp [score,exterior,early,pay,main,side,hr] at ih ⊢ <;> omega

theorem capF {s h} (c : Complete F s h) : score F h = 0 :=
  certified checkedF (by decide +kernel) (by decide) c
theorem capG {s h} (c : Complete G s h) : Verdict G s (score G h) :=
  certified checkedG (by decide +kernel) (by decide) c
theorem capH {s h} (c : Complete H s h) : Verdict H s (score H h) :=
  certified checkedH (by decide +kernel) (by decide) c

theorem rootG : Ready tabG 35209 zero 0 :=
  ⟨0,by decide,decode (s:=zero) (fun _ _ => ⟨rfl,rfl,rfl⟩) (by decide +kernel),Nat.zero_le _⟩
theorem rootH : Ready tabH 93107 zero 0 :=
  ⟨0,by decide,decode (s:=zero) (fun _ _ => ⟨rfl,rfl,rfl⟩) (by decide +kernel),Nat.zero_le _⟩

-- Only total incoming counts are needed at the two side contacts.
theorem neighbors {g l b c} (B : Complete G g b) (C : Complete H l c)
    (bc : incoming b 1 + incoming c 3 = (g 1).t)
    (cb : incoming b 3 + incoming c 1 = (g 3).t) :
    score G b + score H c ≤ 8 := by
  have x := capG B
  have y := capH C
  unfold Verdict at x y
  have a := atEnd checkedG rootG B 1 (by decide)
  have d := atEnd checkedG rootG B 3 (by decide)
  have p := (atEnd checkedH rootH C 1 (by decide)).1
  have q := (atEnd checkedH rootH C 3 (by decide)).1
  have n := B.2.2 1 (by decide)
  have m := B.2.2 3 (by decide)
  have u : predEdge 1 = 0 := rfl
  have v : predEdge 3 = 2 := rfl
  simp only [u,v] at a d p q
  omega

theorem eightOfNine {f g l a b c}
    (A : Complete F f a) (B : Complete G g b) (C : Complete H l c)
    (bc : incoming b 1 + incoming c 3 = (g 1).t)
    (cb : incoming b 3 + incoming c 1 = (g 3).t)
    (earlyMatch : early a 2 + early b 0 = 3)
    (first : exterior a 2 + exterior b 0 = 2)
    (second : exterior b 1 + exterior c 3 = 2)
    (third : exterior b 3 + exterior c 1 = 2) : False := by
  have x := capF A
  have z := neighbors B C bc cb
  obtain ⟨_,ra⟩ := A.1
  obtain ⟨_,rb⟩ := B.1
  obtain ⟨_,rc⟩ := C.1
  have ha := (pieces ra).1
  have hb := (pieces rb).2.1
  have hc := (pieces rc).2.2
  omega

#print axioms neighbors
#print axioms eightOfNine
end Nine
