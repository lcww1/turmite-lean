import Fast
namespace TurmiteLean.Highways.GrowingStrips.West
def Moves (n : Nat) (p q : Checkpoint) := steps n p.i p.d p.tape=some q
theorem checked {n p q} (h : check n p q=true) : Moves n p q := by unfold Moves; exact of_decide_eq_true h
theorem join {n p q m r} (a : Moves n p q) (b : Moves m q r) : Moves (n+m) p r := by
  unfold Moves at *
  induction n generalizing p with
  | zero =>
    cases p
    simp [steps] at a
    subst q
    simpa using b
  | succ n ih =>
    rw [Nat.succ_add,steps]
    rw [steps] at a
    split at a
    · contradiction
    · rename_i h
      rw [ite_eq_right h]
      exact ih (p := ⟨_,_,_⟩) a
end TurmiteLean.Highways.GrowingStrips.West
