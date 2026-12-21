import Traversals
namespace Sweeper.Memory.Back
open Shape

theorem lowerClock (n : Nat) : 922*n ≤ S n := by
  induction n with
  | zero => omega
  | succ n ih => have := (seedCap n).1;omega

theorem crossCycle {n : Nat} (hn : 60≤n) :
    (∀ X, holds n (S (n+1)) (exitSet n (n%3)) X → holds n (S n) (enter n (n%3)) X) ∧
    (present n (S (n+1))=exitSet n (n%3) →
      ∀ l r, hits (S n) (S (n+1)) l r ↔ profile (n%3) n l r) := by
  have q : n%3<3 := by omega
  have time : (schedule (n%3) n).length=clockQ (n%3) n := by
    simp only [schedule,List.length_append,rl,dl,ul,ol _ q,cl _ q,bl _ q,total _ _ q]
  have phys : follows n (S n) (schedule (n%3) n) := by
    intro i e r
    have := (List.getElem?_eq_some_iff.mp r).choose
    exact actual (by omega) r
  have v := traversal hn q (S n) (by have := lowerClock n;omega) phys
  rwa [time,← Sstep] at v

theorem frameShift (n t : Nat) (x z : Int) :
    present n t x z ↔ present (n+1) t (x+3) (z+1) := by
  have h : point (n+1) (x+3) (z+1)=point n x z := by simp only [point,Prod.mk.injEq];omega
  simp only [present,h]

theorem moveBack {n : Nat} (hn : 60≤n) {X : Int}
    (v : holds (n+1) (S (n+1)) (enter (n+1) ((n+1)%3)) (X+3)) :
    holds n (S (n+1)) (exitSet n (n%3)) X := by
  intro x z i
  rw [frameShift,turnAround hn (by omega),show (n%3+1)%3=(n+1)%3 by omega]
  exact v _ _ (by omega)

theorem noneRight {n : Nat} {X : Int} (h : 47<X) :
    holds n (S n) (enter n (n%3)) X := by
  intro x z i
  constructor
  · rintro ⟨d,_,e⟩
    obtain ⟨j,a,b⟩:=seedBracket (S n+d)
    have u : n≤j := by
      by_cases m : j+1≤n
      · have:=seedMono m;omega
      omega
    have l:=(seedSpan a b).2
    simp only [atSite,point,Prod.mk.injEq] at e;omega
  · intro v;have := inBound (by omega) x z v;omega

/-- At a fixed physical column, both descriptions are empty far enough in
the future. Propagate equality back to the chosen cycle one word at a time. -/
theorem fromFuture (m : Nat) {n : Nat} (hn : 60≤n) (X : Int) (h : 47<X+3*m) :
    holds n (S n) (enter n (n%3)) X := by
  induction m generalizing n X with
  | zero => exact noneRight (by omega)
  | succ m ih =>
    exact (crossCycle hn).1 X (moveBack hn (ih (by omega) (X+3) (by omega)))

theorem exitExact {n : Nat} (hn : 60≤n) : present n (S (n+1))=exitSet n (n%3) := by
  funext x z;apply propext
  exact moveBack hn (X:=x) (fromFuture ((48-x).toNat) (by omega) _ (by omega)) x z (by omega)

theorem modelPhysical {n : Nat} (hn : 60≤n) (l r : Nat) :
    inCycle prepared 0 n l r ↔ profile (n%3) n l r := by
  simpa only [inCycle,hits,Nat.zero_add] using (crossCycle hn).2 (exitExact hn) l r

end Sweeper.Memory.Back
#print axioms Sweeper.Memory.Back.modelPhysical
