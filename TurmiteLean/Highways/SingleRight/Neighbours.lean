import TurmiteLean.Highways.SingleRight.CommonPrefix
import TurmiteLean.Highways.SingleRight.BatchIndex

/-!
# It suffices to test neighbouring unresolved lengths

The right-turn budget may vary arbitrarily with length. If two endpoints
share the entire prefix through the earlier target, a pair of neighbours
between them must do so too. This is a structural theorem. The observed
split depths in the survey are separate numerical evidence.
-/

namespace TurmiteLean.Highways.SingleRight.KernelMachine.Interval

/-- Here m and n are word parameters, i.e. the lengths minus two. -/
def Separate (o : Nat) (budget : Nat → Nat) (m n : Nat) : Prop :=
  ¬ Common o (min (budget m) (budget n)) m n

def Neighbours (P : Nat → Prop) (m n : Nat) : Prop :=
  P m ∧ P n ∧ m < n ∧ ∀ k, m < k → k < n → ¬ P k

theorem neighbour_test (P : Nat → Prop) (o : Nat) (budget : Nat → Nat)
    (valid : ∀ n, P n → n+1 < 4096) :
    (∀ m n, P m → P n → m < n → Separate o budget m n) ↔
    (∀ m n, Neighbours P m n → Separate o budget m n) := by
  constructor
  · intro all m n h
    exact all m n h.1 h.2.1 h.2.2.1
  intro neighbours
  suffices aux : ∀ d m n, n-m ≤ d → P m → P n → m < n → Separate o budget m n from
    fun m n => aux (n-m) m n (Nat.le_refl _)
  intro d
  induction d with
  | zero =>
    intro m n bound _ _ lt
    omega
  | succ d ih =>
    intro m n bound left right lt
    by_cases mid : ∃ k, m < k ∧ k < n ∧ P k
    · obtain ⟨k,mk,kn,hk⟩ := mid
      intro shared
      have first := shared.between (valid n right) (by omega : m ≤ k) (by omega)
      by_cases early : budget m ≤ budget n
      · apply ih m k (by omega) left hk mk
        exact first.shorten (by omega)
      · apply ih k n (by omega) hk right kn
        exact (first.symm.trans shared).shorten (by omega)
    · exact neighbours m n ⟨left,right,lt,fun k a b h => mid ⟨k,a,b,h⟩⟩

end TurmiteLean.Highways.SingleRight.KernelMachine.Interval

namespace TurmiteLean.Highways.SingleRight.Blank.Finite

open KernelMachine.Interval

def unresolved (m : Nat) : Prop := m+2 ∈ outstanding

/-- Specialisation to the exact outstanding list. No computation of
the hundreds of numerical split depths is assumed in this equivalence. -/
theorem neighbours_suffice (o : Nat) (budget : Nat → Nat) :
    (∀ m n, unresolved m → unresolved n → m < n → Separate o budget m n) ↔
    (∀ m n, Neighbours unresolved m n → Separate o budget m n) := by
  apply neighbour_test
  intro n h
  have a := (mem.mp h).1
  unfold remaining at a
  rw [(lengths Compression.Ledger.checked).1,List.mem_filter,List.mem_range'_1] at a
  omega

end TurmiteLean.Highways.SingleRight.Blank.Finite
