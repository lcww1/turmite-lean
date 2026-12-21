import Slots
import Piecewise
namespace Sweeper.Memory.Shape

def table (q : Nat) : Table := if q=0 then table0 else if q=1 then table1 else table2
def constants (q : Nat) := if q=0 then lim0 else if q=1 then lim1 else lim2
theorem checked (q : Nat) : cert (table q) (constants q) := by
  unfold table constants
  split
  · exact checked0
  split
  · exact checked1
  · exact checked2

def inCycle (s : PSt) (offset n l r : Nat) : Prop :=
  ∃ t, S n ≤ t ∧ t < S (n+1) ∧ Count s (offset+t) l ∧ MaxRadius s (offset+t) r

def SlotReduction (n : Nat) := Represents (table (n%3)) n (inCycle prepared 0 n)

theorem blankExtrema (e : Entry) (p : Prefix) (n : Nat) (hn : 60 ≤ n)
    (reduction : SlotReduction n) :
    Extrema (inCycle real D n) n (constants (n%3)) := by
  have h := seedMono (i:=2) (j:=n) (by omega)
  have z : S 2 = 2064 := by decide +kernel
  have common : inCycle real D n = inCycle prepared 0 n := by
    funext l r
    apply propext
    unfold inCycle
    constructor
    · rintro ⟨t,a,b,c,d⟩
      have m := sameMeasures e p t (by omega)
      rw [m.1] at c
      rw [m.2.1] at d
      exact ⟨t,a,b,by simpa using c,by simpa using d⟩
    · rintro ⟨t,a,b,c,d⟩
      have m := sameMeasures e p t (by omega)
      exact ⟨t,a,b,by rw [m.1];simpa using c,by rw [m.2.1];simpa using d⟩
  rw [common]
  exact limits (checked (n%3)) hn reduction
end Sweeper.Memory.Shape
#print axioms Sweeper.Memory.Shape.blankExtrema
#print axioms Sweeper.Memory.Affine.blankGap
#print axioms Sweeper.Memory.sharp
#print axioms Sweeper.Memory.sameMeasures
#print axioms Sweeper.Memory.noCensor
#print axioms Sweeper.Memory.seedEnd
