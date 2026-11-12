import TurmiteLean.Parity.ConfinedDuration
import TurmiteLean.Parity.BoundedReturns
import TurmiteLean.Parity.CriterionFinite
import TurmiteLean.Parity.ContactIndex

/-!
# The duration between two blank returns with one visited set (item 4)

Item 4 of the m6-confined-duration commission (`docs/m6_confined_duration_instruction_verbatim.md`). Notation: T_k
is `returnTime blank blank_blockAligned.finiteRotorSupport k` and V_k is `visitedIter k blank emptyVisited`; a list L
presents V_i exactly when `∀ x, visitedIter i blank emptyVisited x = true ↔ x ∈ L`.

* `blank_head_visited_upto_return`: for 0 < j and every n ≤ T_j the head cell at time n lies in V_j
  (`head_visited_upto_return`, `W_returnTime_visited`); the closing arrival n = T_j is included.
* `equal_visited_returns_index_pos`: i < j and V_i = V_j force 0 < i; at i = 0 the head cell at time 0 would lie
  in V_j = V_0, which is empty (`not_visited_at_zero`). The zero return is handled through these existing
  visitedness facts, not by a hypothesis.
* `equal_visited_returns_confined`: confinement to L throughout the CLOSED interval [T_i, T_j] is derived.
* `equal_visited_returns_duration_lt`: T_j − T_i < 2 * L.length * 4 ^ L.length for every duplicate-free L presenting
  the common set (`confined_interval_duration_lt` at the blank start); `equal_visited_returns_duration_bound`: such
  an L exists, from the reviewed visited-finiteness result `exists_nodup_visited_list`.

No rotor equality, oddness or stored-record equality is assumed. This bounds the actual duration T_j − T_i of a
hypothetical interval between two returns with one visited set; it does not bound T_i, T_j or the return indices,
and it says nothing about whether such i < j exist. It is not the older bounded-representative theorem
(`bounded_representative`, `BoundedReturns.lean`), which bounds the time of a REPRESENTATIVE return below
m * 2 ^ (7 * m + 2) + 1 through the projection with visited bits and crossing counters. Nothing is evaluated.
-/

namespace TurmiteLean.Parity

/-- **The head stays in V_j up to a positive return**: for 0 < j and n ≤ T_j the head cell at time n is visited at
T_j; the closing arrival n = T_j is included. -/
theorem blank_head_visited_upto_return : ∀ (j : Nat), 0 < j → ∀ (n : Nat), n ≤ returnTime blank blank_blockAligned.finiteRotorSupport j →
    visitedIter j blank emptyVisited (W blank n).cell = true := by
  intro j hj n hn
  have h := head_visited_upto_return blank blank_blockAligned j
    ((returnTime_pos_iff blank blank_blockAligned.finiteRotorSupport j).mpr hj) n hn
  rw [W_returnTime_visited blank blank_blockAligned j] at h
  exact h

/-- **The zero-return issue**: i < j with V_i = V_j forces 0 < i (nothing is visited at T_0, while the head cell at
time 0 is visited at T_j). -/
theorem equal_visited_returns_index_pos : ∀ (i j : Nat), i < j → visitedIter i blank emptyVisited = visitedIter j blank emptyVisited → 0 < i := by
  intro i j hij hV
  rcases Nat.eq_zero_or_pos i with h0 | hpos
  · have h := blank_head_visited_upto_return j (by omega) 0 (Nat.zero_le _)
    rw [← hV, h0] at h
    exact absurd h (not_visited_at_zero blank (W blank 0).cell)
  · exact hpos

/-- **Confinement, derived**: for i < j with V_i = V_j and L presenting V_i, the head lies in L at every time of the
closed interval [T_i, T_j]. -/
theorem equal_visited_returns_confined : ∀ (i j : Nat), i < j → visitedIter i blank emptyVisited = visitedIter j blank emptyVisited →
    ∀ (L : List Cell), (∀ x, visitedIter i blank emptyVisited x = true ↔ x ∈ L) →
    ∀ (n : Nat), returnTime blank blank_blockAligned.finiteRotorSupport i ≤ n →
      n ≤ returnTime blank blank_blockAligned.finiteRotorSupport j → (W blank n).cell ∈ L := by
  intro i j hij hV L hL n _ hn
  have h := blank_head_visited_upto_return j (by omega) n hn
  rw [← hV] at h
  exact (hL _).mp h

/-- **The duration bound for equal visited sets**: T_j − T_i < 2 * m * 4 ^ m for every duplicate-free L presenting
the common visited set, m = L.length. No rotor equality, oddness or record equality. -/
theorem equal_visited_returns_duration_lt : ∀ (i j : Nat), i < j → visitedIter i blank emptyVisited = visitedIter j blank emptyVisited →
    ∀ (L : List Cell), L.Nodup → (∀ x, visitedIter i blank emptyVisited x = true ↔ x ∈ L) →
      returnTime blank blank_blockAligned.finiteRotorSupport j -
          returnTime blank blank_blockAligned.finiteRotorSupport i < 2 * L.length * 4 ^ L.length := by
  intro i j hij hV L hnd hL
  exact confined_interval_duration_lt blank (returnTime blank blank_blockAligned.finiteRotorSupport i)
    (returnTime blank blank_blockAligned.finiteRotorSupport j) L
    (Nat.le_of_lt (returnTime_lt_of_lt blank blank_blockAligned.finiteRotorSupport hij)) hnd
    (equal_visited_returns_confined i j hij hV L hL)

/-- **The existence form**: a duplicate-free list presenting V_i exists (`exists_nodup_visited_list`), and the
duration bound holds for it. -/
theorem equal_visited_returns_duration_bound : ∀ (i j : Nat), i < j → visitedIter i blank emptyVisited = visitedIter j blank emptyVisited →
    ∃ L : List Cell, L.Nodup ∧ (∀ x, visitedIter i blank emptyVisited x = true ↔ x ∈ L) ∧
      returnTime blank blank_blockAligned.finiteRotorSupport j -
          returnTime blank blank_blockAligned.finiteRotorSupport i < 2 * L.length * 4 ^ L.length := by
  intro i j hij hV
  obtain ⟨L, hnd, hL⟩ := exists_nodup_visited_list i
  exact ⟨L, hnd, hL, equal_visited_returns_duration_lt i j hij hV L hnd hL⟩

end TurmiteLean.Parity
