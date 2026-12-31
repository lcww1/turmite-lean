import Companion
open TurmiteLean.Highways TurmiteLean.EvenDilation TurmiteLean.EvenDilation.Corner
namespace ReviewExample

/-- RRLL has two legal short diagonals and one legal long diagonal. -/
def short : Flags := ⟨false,true,false⟩
def long : Flags := ⟨true,true,true⟩
def north (i j : Nat) (f : Flags) :=
  [row 2 2 i j 0 f .right .left .north,row 2 2 i j 1 f .right .left .north]
def first := north 0 2 short ++ north 1 3 short
def more := north 0 2 long

theorem admissible :
    legal .right .left 0 2 short ∧ legal .right .left 1 3 short ∧
    legal .right .left 0 2 long ∧
    (short.x, short.y) = (1,1) ∧ (long.x, long.y) = (2,2) := by decide

theorem same_support (r : Row) : r ∈ first ++ more ↔ r ∈ first := by
  rw [List.mem_append]
  constructor
  · rintro (a | a)
    · exact a
    · simp only [more,north,List.mem_cons,List.not_mem_nil,or_false] at a
      rcases a with rfl|rfl <;> decide
  · exact Or.inl

theorem more_copies : first.length = 4 ∧ (first ++ more).length = 6 := by decide

theorem different_south :
    short.south .left = false ∧ long.south .left = true := by decide
#print axioms admissible
#print axioms same_support
#print axioms more_copies
#print axioms different_south
end ReviewExample
