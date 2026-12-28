import Margin

/-! Inventory constraints at a putative first loss. -/
set_option autoImplicit false
namespace TurmiteLean.Highways.PhaseOne.Margin
open Memory Short MillerMirror
open Ant hiding norm step run face
open Window hiding walk

theorem own (t : ℕ) : value (color t) =
    5 * (turnsOf world t (here t) : ℤ) - 2 * (readsOf world t (here t) : ℤ) := by
  have h := value_eq (here t) t
  rw [here,twice] at h
  exact h

theorem present {d t : ℕ} (h : d < shell (here t)) (a : color t = 2 ∨ color t = 3) :
    here t ∈ band d t := by
  refine Finset.mem_filter.mpr ⟨?_,h⟩
  by_contra e
  obtain ⟨u,v⟩ := not_seen _ _ e
  have f := own t
  rw [u,v] at f
  rcases a with k|k <;> rw [k] at f <;> norm_num [value] at f

theorem first_safe {d t : ℕ} (c : C d t = 0) (h : d < shell (here t))
    (a : color t = 2 ∨ color t = 3) :
    color t = 2 ∧ snapshot d t ≤ -4 ∧ snapshot d (t+1) ≤ -1 := by
  have m := present h a
  have u : turnsOf world t (here t) ≤ C d t :=
    Finset.single_le_sum (f:=turnsOf world t) (fun _ _ => Nat.zero_le _) m
  have w : readsOf world t (here t) ≤ I d t :=
    Finset.single_le_sum (f:=readsOf world t) (fun _ _ => Nat.zero_le _) m
  have e := own t
  rw [increment,ite_eq_left h,ite_eq_left a,snapshot_eq]
  rcases a with k|k <;> rw [k] at e <;> norm_num [value] at e <;> omega

theorem not_first {d t : ℕ} (safe : snapshot d t ≤ 0) (loss : 0 < snapshot d (t+1)) :
    0 < C d t := by
  obtain ⟨h,a,_⟩ := (danger safe).mp loss
  by_contra! b
  have := (first_safe (by omega : C d t = 0) h a).2.2
  omega

/-- A read of 2 alone is worth -4. A failing read of 2 must have at
least one other site in state 4 beyond the same cut. -/
theorem other_four {d t : ℕ} (safe : snapshot d t ≤ 0) (loss : 0 < snapshot d (t+1))
    (two : color t = 2) :
    ∃ z ∈ band d t, z ≠ here t ∧ (walk LLRRL blank t).symbols (mirror z) = 4 := by
  obtain ⟨h,a,small⟩ := (danger safe).mp loss
  have m := present h a
  rw [padded d t (band d t) (Finset.Subset.refl _) (fun z hz => (Finset.mem_filter.mp hz).2),
    ← Finset.add_sum_erase _ _ m] at small
  have k : value ((walk LLRRL blank t).symbols (mirror (here t))) = -4 := by
    rw [here,twice]
    change value (color t) = _
    rw [two];rfl
  rw [k] at small
  by_contra! b
  apply (by decide : ¬ (-2:ℤ) ≤ -4 + 0)
  refine small.trans (add_le_add (le_refl _) ?_)
  · apply Finset.sum_nonpos
    intro z hz
    obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hz
    have v := b z mem ne
    unfold value
    split <;> omega
end TurmiteLean.Highways.PhaseOne.Margin
