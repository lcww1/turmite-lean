import Three
import DeletionWords
namespace Five
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

-- One Boolean per physical arrival comparison, visits 2,3,4,6,11 then 6,11 twice.
def tests (a b c : List Event) : List Bool :=
  let eqAt := fun (u v : Bits) (t : Nat) => hit u t + hit v t == 1
  [eqAt (trace 2 a) (trace 0 b) 1, eqAt (trace 2 a) (trace 0 b) 2,
   eqAt (trace 2 a) (trace 0 b) 3, eqAt (trace 2 a) (trace 0 b) 5,
   eqAt (trace 2 a) (trace 0 b) 10,
   eqAt (trace 1 b) (trace 3 c) 5, eqAt (trace 1 b) (trace 3 c) 10,
   eqAt (trace 3 b) (trace 1 c) 5, eqAt (trace 3 b) (trace 1 c) 10]

theorem allNine {a b c} (ha : History ff ff.root a) (hb : History fg fg.root b)
    (hc : History fh fh.root c) (ok : tests a b c = List.replicate 9 true) : False := by
  simp [tests,List.replicate_succ] at ok
  apply eightOfNine ha hb hc
  · unfold centerMatch sidesMatch
    omega
  · unfold sidesMatch
    omega
  · unfold sidesMatch
    omega

def Missing (i : Nat) := ∃ a b c, History ff ff.root a ∧ History fg fg.root b ∧
  History fh fh.root c ∧ tests a b c = (List.replicate 9 true).set i false

theorem minimal (i : Nat) (hi : i < 9) : Missing i := by
  have v : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 := by omega
  rcases v with h|h|h|h|h|h|h|h|h <;> subst i
  · exact ⟨replay ff.root dela0, replay fg.root delb0, replay fh.root delc0,
      sound (by decide +kernel), sound (by decide +kernel), sound (by decide +kernel),
      by decide +kernel⟩
  · exact ⟨replay ff.root dela1, replay fg.root delb1, replay fh.root delc1,
      sound (by decide +kernel), sound (by decide +kernel), sound (by decide +kernel),
      by decide +kernel⟩
  · exact ⟨replay ff.root dela2, replay fg.root delb2, replay fh.root delc2,
      sound (by decide +kernel), sound (by decide +kernel), sound (by decide +kernel),
      by decide +kernel⟩
  · exact ⟨replay ff.root dela3, replay fg.root delb3, replay fh.root delc3,
      sound (by decide +kernel), sound (by decide +kernel), sound (by decide +kernel),
      by decide +kernel⟩
  · exact ⟨replay ff.root dela4, replay fg.root delb4, replay fh.root delc4,
      sound (by decide +kernel), sound (by decide +kernel), sound (by decide +kernel),
      by decide +kernel⟩
  · exact ⟨replay ff.root dela5, replay fg.root delb5, replay fh.root delc5,
      sound (by decide +kernel), sound (by decide +kernel), sound (by decide +kernel),
      by decide +kernel⟩
  · exact ⟨replay ff.root dela6, replay fg.root delb6, replay fh.root delc6,
      sound (by decide +kernel), sound (by decide +kernel), sound (by decide +kernel),
      by decide +kernel⟩
  · exact ⟨replay ff.root dela7, replay fg.root delb7, replay fh.root delc7,
      sound (by decide +kernel), sound (by decide +kernel), sound (by decide +kernel),
      by decide +kernel⟩
  · exact ⟨replay ff.root dela8, replay fg.root delb8, replay fh.root delc8,
      sound (by decide +kernel), sound (by decide +kernel), sound (by decide +kernel),
      by decide +kernel⟩
#print axioms allNine
#print axioms minimal
end Five
