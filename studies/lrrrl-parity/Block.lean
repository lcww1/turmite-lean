import Rules
namespace Parity
def Segment (lo len : Nat) : Prop :=
  ∀ m, lo ≤ m → m < lo + len → checkRow m = true

theorem segment {lo len : Nat}
    (h : (List.range' lo len).all checkRow = true) : Segment lo len := by
  intro m a b
  exact List.all_eq_true.mp h m (by simp only [List.mem_range']; exact ⟨m-lo, by omega, by omega⟩)

theorem merge {lo a b : Nat} (l : Segment lo a) (r : Segment (lo+a) b) :
    Segment lo (a+b) := by
  intro m u v
  by_cases w : m < lo+a
  · exact l m u w
  · exact r m (by omega) (by omega)
end Parity
