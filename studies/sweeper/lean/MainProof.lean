import SharpCycle

/-  Quantitative memory theorem for the two sweeper initial conditions.
    The three statements below do not take table reductions as inputs. -/
namespace Sweeper.Memory
open Shape Affine
def ExactCycles (s : PSt) (offset start : Nat) : Prop :=
  ∀ n, start ≤ n →
    Extrema (inCycle s offset n) n (constants (n%3)) ∧
    ∀ j, j < clockQ (n%3) n →
      MaxGap s (offset+(S n+j)) (longest (n%3) n j)

theorem exactPrepared : ExactCycles prepared 0 60 := by
  intro n hn
  refine ⟨Back.preparedExtrema hn,?_⟩
  intro j hj
  rw [Nat.zero_add]
  exact Census.preparedGap hn hj

theorem exactBlank (e : Entry) : ExactCycles real D 124 := by
  intro n hn
  exact ⟨Back.blankExtrema e hn,fun _ hj => Census.blankGap e hn hj⟩

theorem exactBlankEarly (e : Entry) (p : Prefix) :
    (∀ t, SameFrom t ↔ 1864 ≤ t) ∧ ExactCycles real D 60 := by
  refine ⟨sharp e p,?_⟩
  intro n hn
  exact ⟨Back.blankExtremaWithPrefix e p hn,fun _ hj => Census.blankGapWithPrefix e p hn hj⟩

end Sweeper.Memory
#print Sweeper.Memory.ExactCycles
#check Sweeper.Memory.exactPrepared
#check Sweeper.Memory.exactBlank
#check Sweeper.Memory.exactBlankEarly
#print axioms Sweeper.Memory.exactPrepared
#print axioms Sweeper.Memory.exactBlank
#print axioms Sweeper.Memory.exactBlankEarly
