import Closing
import CertW
namespace Nine
open Role

def central (h : List Visit) (j : Nat) := early h j + exterior h j
def sides (h : List Visit) := exterior h 1 + exterior h 3

theorem decompose {s r j h} (w : Reach s r j h) :
    score W h = 2 * central h 0 + sides h := by
  induction w with
  | initial => simp [score,central,sides,exterior,early]
  | @next s r j h i _ hi _ ih =>
    have cases4 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases cases4 with h0|h0|h0|h0 <;> subst i <;> by_cases hr : r = 0 <;>
      simp [score,central,sides,exterior,early,pay,main,side,hr] at ih ⊢ <;>
      (first | omega | split <;> omega)

theorem doubleCenter {s h} (w : Complete G s h) :
    2 * central h 0 + sides h ≤ 10 := by
  have eq : Complete W s h := w
  have a : score W h ≤ 10 := certified checkedW (by decide +kernel) (by decide) eq
  obtain ⟨_,p⟩ := w.1
  rwa [decompose p] at a

theorem thirteen {f g l a b c} (A : Complete F f a) (B : Complete G g b)
    (C : Complete H l c) :
    2 * (central a 2 + central b 0) + (sides b + sides c) ≤ 13 := by
  have x := capF A
  have y := doubleCenter B
  have z := capH C
  unfold Verdict at z
  obtain ⟨_,ra⟩ := A.1
  obtain ⟨_,rc⟩ := C.1
  have ha := (pieces ra).1
  have hc := (pieces rc).2.2
  unfold central sides at *
  omega

-- The two aggregate demands alone are inconsistent, with no matching of totals.
theorem noMatch {f g l a b c} (A : Complete F f a) (B : Complete G g b)
    (C : Complete H l c)
    (middle : 5 ≤ central a 2 + central b 0) (outer : 4 ≤ sides b + sides c) : False := by
  have := thirteen A B C
  omega

#print axioms doubleCenter
#print axioms thirteen
#print axioms noMatch
end Nine
