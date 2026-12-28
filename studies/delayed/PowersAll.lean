import TransferAll
namespace TurmiteLean.Highways.Delayed

theorem zero_append {u v : List Nat} (hu : zeroHead u) (hv : zeroHead v) :
    zeroHead (u ++ v) := by
  have at0 (xs : List Nat) : atOrZero (xs ++ v) 0 = atOrZero xs 0 := by
    cases xs with
    | nil => exact hv.1
    | cons => rfl
  refine ⟨(at0 _).trans hu.1, ?_⟩
  have extend (xs : List Nat) (h : chain xs) : chain (xs ++ v) := by
    induction xs with
    | nil => exact hv.2
    | cons a xs ih =>
      rw [chain] at h
      rw [List.cons_append, chain, at0]
      exact ⟨h.1, h.2.1, ih h.2.2⟩
  exact extend u hu.2

namespace Code
variable (x : Code)

def repeatCode (n : Nat) (hn : 0 < n) : Code where
  data := (List.replicate n x.data).flatten
  ok := by
    clear hn
    induction n with
    | zero => exact ⟨rfl, trivial⟩
    | succ n ih => rw [List.replicate_succ, List.flatten_cons]; exact zero_append x.ok ih
  zero := List.mem_flatten.mpr ⟨x.data, List.mem_replicate.mpr ⟨Nat.ne_of_gt hn,rfl⟩, x.zero⟩
  three := List.mem_flatten.mpr ⟨x.data, List.mem_replicate.mpr ⟨Nat.ne_of_gt hn,rfl⟩, x.three⟩

theorem power_eq (b : Bool) (n : Nat) (hn : 0 < n) :
    (x.repeatCode n hn).word b = Short.power (x.word b) n hn := by
  simp [word, repeatCode, Short.power, Short.blocks, List.map_flatten]

end Code
end TurmiteLean.Highways.Delayed
