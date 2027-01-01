import Profile
namespace Corners

-- Both extremal splits in the one-early-hit exception really occur.
theorem exceptionalSharp :
    ∀ x y : Nat, ((x=1 ∧ y=5) ∨ (x=5 ∧ y=1)) ↔
    (x+y=6 ∧ ∃ c, Path finish c ∧ c.x=x ∧ c.y=y ∧ 0<c.early) := by
  intro x y
  constructor
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · let w := [0,0,0,0,1,1,3,0,0,0,0,0,0].reverse
      have p := replay_ok w (by intro i hi; exact of_decide_eq_true (List.all_eq_true.mp (show w.all (fun j => decide (j ∈ entries)) = true by decide +kernel) i hi))
      rw [show (replay w).1 = finish by decide +kernel] at p
      exact ⟨rfl,_,p,by decide +kernel⟩
    · let w := [2,2,2,2,3,3,1,2,2,2,2,2,2].reverse
      have p := replay_ok w (by intro i hi; exact of_decide_eq_true (List.all_eq_true.mp (show w.all (fun j => decide (j ∈ entries)) = true by decide +kernel) i hi))
      rw [show (replay w).1 = finish by decide +kernel] at p
      exact ⟨rfl,_,p,by decide +kernel⟩
  · rintro ⟨h,c,p,rfl,rfl,e⟩
    exact (opposite p).exceptional e h

theorem singleSharp :
    ∃ c, Path finish c ∧ c.u.sum = 2 ∧ 21+c.u.length = fee c := by
  let w := [0,0,0,0,3,2,0,0,0,3,3,3,3].reverse
  have p := replay_ok w (by intro i hi; exact of_decide_eq_true (List.all_eq_true.mp (show w.all (fun j => decide (j ∈ entries)) = true by decide +kernel) i hi))
  rw [show (replay w).1 = finish by decide +kernel] at p
  exact ⟨_,p,by decide +kernel⟩

#print axioms exceptionalSharp
#print axioms singleSharp
end Corners
