import TurmiteLean.Parity.BlankReturnCorners
import TurmiteLean.Parity.BoundedReturns
import TurmiteLean.Parity.ReturnDataBridge

/-!
# Convex-corner avoidance between compatible blank returns

Items 5 and 6 of the m6-corner-avoidance commission (`docs/m6_corner_avoidance_instruction_verbatim.md`). Notation
as in `BlankReturnCorners.lean`: T_k is the return time `returnTime blank blank_blockAligned.finiteRotorSupport k`
and V_k is `visitedIter k blank emptyVisited`.

* `blank_return_count_decomposition`: for i < j, the prefix departure count up to T_j is the prefix count up to
  T_i plus the count of the departures at the times T_i, …, T_j − 1 — an EXACT identity of natural numbers,
  derived from the departure-count definition through `departureCount_add`; nothing is inferred from an equality
  modulo 4.
* `corner_prefix_counts_agree`: assuming only V_i = V_j and equality of the full rotor fields at the two returns,
  the two prefix counts at every corner of V_i are equal natural numbers: both lie in {1, 2}
  (`blank_corner_departureCount`), blankness identifies the endpoint symbols with the counts modulo 4
  (`blank_return_symbol_eq_increment`), and equal rotors distinguish 1 from 2.
* `corner_avoidance`: for i < j, under ONLY those two hypotheses, at every corner c of the common visited set the
  endpoint symbols at c agree, `departureCount blank T_i (T_j - T_i) c = 0`, and `(W blank n).cell ≠ c` for every
  n with T_i ≤ n < T_j. The interval convention: departures in [T_i, T_j) — the time T_i, at which the head is at
  the origin, is INCLUDED; the closing arrival at T_j is EXCLUDED. No oddness and no stored-record equality.
* `corner_avoidance_of_blankReturnDataEq`: the corollary for i < j and `BlankReturnDataEq i j` (its stored-record
  conjunct is not used).
* `origin_not_corner_of_common_visited`: the left-endpoint special case of `corner_avoidance` (n = T_i, where the
  head is at the origin): under the same two hypotheses the origin is not a corner of the common visited set. It
  makes the closed left endpoint visible in a printed statement; it is not an additional target.

What the result does and does not exclude. It excludes visits to CORNERS of the common visited set during a
hypothetical collision interval [T_i, T_j). It does not exclude every collision, nor a visit to a boundary cell
that is not a corner, nor any visit to an interior cell. Corner deletion is NOT iterated: the set that remains
after the corners are removed is not an authentic visited set, and no theorem here applies to it. Neither
`OddBlankReturnDataInjective` nor its negation is inferred; the existing determination and recovery equivalences
are unchanged; no return index is recovered; no M6/M7 residual input is eliminated; no collision is constructed
and none is excluded. The corner condition is local; nothing is evaluated; duration bounds are not formalised;
U1 is unresolved; the C2 and replay budgets are unchanged.
-/

namespace TurmiteLean.Parity

/-- **The exact interval-count decomposition**: for i < j, the departures at the times 0, …, T_j − 1 are those at
0, …, T_i − 1 plus those at T_i, …, T_j − 1 (natural numbers, from `departureCount_add`). -/
theorem blank_return_count_decomposition : ∀ (i j : Nat), i < j → ∀ (c : Cell),
    departureCount blank 0 (returnTime blank blank_blockAligned.finiteRotorSupport j) c =
      departureCount blank 0 (returnTime blank blank_blockAligned.finiteRotorSupport i) c +
      departureCount blank (returnTime blank blank_blockAligned.finiteRotorSupport i)
        (returnTime blank blank_blockAligned.finiteRotorSupport j -
          returnTime blank blank_blockAligned.finiteRotorSupport i) c := by
  intro i j hij c
  have hlt := returnTime_lt_of_lt blank blank_blockAligned.finiteRotorSupport hij
  have e : returnTime blank blank_blockAligned.finiteRotorSupport i +
      (returnTime blank blank_blockAligned.finiteRotorSupport j -
        returnTime blank blank_blockAligned.finiteRotorSupport i) =
      returnTime blank blank_blockAligned.finiteRotorSupport j := by omega
  have d := departureCount_add blank 0 (returnTime blank blank_blockAligned.finiteRotorSupport i)
    (returnTime blank blank_blockAligned.finiteRotorSupport j -
      returnTime blank blank_blockAligned.finiteRotorSupport i) c
  rw [e, Nat.zero_add] at d
  exact d

/-- **Equal prefix counts at a common corner**: with V_i = V_j and equal rotor fields only, the prefix departure
counts of a corner of V_i at T_i and at T_j are equal natural numbers (both are 1 or 2, and the rotors of the
symbols 1 and 2 differ). -/
theorem corner_prefix_counts_agree : ∀ (i j : Nat), visitedIter i blank emptyVisited = visitedIter j blank emptyVisited →
    (∀ x, rotorOf (lapIter j blank x) = rotorOf (lapIter i blank x)) →
    ∀ c : Cell, IsCornerCell (visitedIter i blank emptyVisited) c →
      departureCount blank 0 (returnTime blank blank_blockAligned.finiteRotorSupport i) c =
        departureCount blank 0 (returnTime blank blank_blockAligned.finiteRotorSupport j) c := by
  intro i j hV hrot c hc
  have hcj : IsCornerCell (visitedIter j blank emptyVisited) c := hV ▸ hc
  have hr := hrot c
  rw [blank_return_symbol_eq_increment j c, blank_return_symbol_eq_increment i c] at hr
  rcases blank_corner_departureCount i c hc with hi | hi <;>
    rcases blank_corner_departureCount j c hcj with hj | hj
  · rw [hi, hj]
  · rw [hi, hj] at hr
    exact absurd hr (by decide)
  · rw [hi, hj] at hr
    exact absurd hr (by decide)
  · rw [hi, hj]

/-- **Convex-corner avoidance**: for i < j with V_i = V_j and equal rotor fields (and nothing else), at every
corner c of the common visited set the endpoint symbols agree, no departure from c occurs at the times
T_i, …, T_j − 1, and the head is not at c at any time n with T_i ≤ n < T_j (the closing arrival at T_j is
excluded). -/
theorem corner_avoidance : ∀ (i j : Nat), i < j → visitedIter i blank emptyVisited = visitedIter j blank emptyVisited →
    (∀ x, rotorOf (lapIter j blank x) = rotorOf (lapIter i blank x)) →
    ∀ c : Cell, IsCornerCell (visitedIter i blank emptyVisited) c →
      lapIter i blank c = lapIter j blank c ∧
      departureCount blank (returnTime blank blank_blockAligned.finiteRotorSupport i)
        (returnTime blank blank_blockAligned.finiteRotorSupport j -
          returnTime blank blank_blockAligned.finiteRotorSupport i) c = 0 ∧
      ∀ n, returnTime blank blank_blockAligned.finiteRotorSupport i ≤ n →
        n < returnTime blank blank_blockAligned.finiteRotorSupport j → (W blank n).cell ≠ c := by
  intro i j hij hV hrot c hc
  have hagree := corner_prefix_counts_agree i j hV hrot c hc
  have hdec := blank_return_count_decomposition i j hij c
  have hzero : departureCount blank (returnTime blank blank_blockAligned.finiteRotorSupport i)
      (returnTime blank blank_blockAligned.finiteRotorSupport j -
        returnTime blank blank_blockAligned.finiteRotorSupport i) c = 0 := by omega
  refine ⟨?_, hzero, ?_⟩
  · rw [blank_return_symbol_eq_increment i c, blank_return_symbol_eq_increment j c, hagree]
  · intro n hn1 hn2 hcn
    have e : returnTime blank blank_blockAligned.finiteRotorSupport i +
        (n - returnTime blank blank_blockAligned.finiteRotorSupport i) = n := by omega
    have hcell : (W blank (returnTime blank blank_blockAligned.finiteRotorSupport i +
        (n - returnTime blank blank_blockAligned.finiteRotorSupport i))).cell = c := by
      rw [e]
      exact hcn
    have hpos := departureCount_pos blank (returnTime blank blank_blockAligned.finiteRotorSupport i)
      (returnTime blank blank_blockAligned.finiteRotorSupport j -
        returnTime blank blank_blockAligned.finiteRotorSupport i) c
      (n - returnTime blank blank_blockAligned.finiteRotorSupport i) (by omega) hcell
    omega

/-- **The corollary for equal permitted return data**: for i < j and `BlankReturnDataEq i j` the conclusion of
`corner_avoidance` holds (its stored-record conjunct is not used). -/
theorem corner_avoidance_of_blankReturnDataEq : ∀ (i j : Nat), i < j → BlankReturnDataEq i j →
    ∀ c : Cell, IsCornerCell (visitedIter i blank emptyVisited) c →
      lapIter i blank c = lapIter j blank c ∧
      departureCount blank (returnTime blank blank_blockAligned.finiteRotorSupport i)
        (returnTime blank blank_blockAligned.finiteRotorSupport j -
          returnTime blank blank_blockAligned.finiteRotorSupport i) c = 0 ∧
      ∀ n, returnTime blank blank_blockAligned.finiteRotorSupport i ≤ n →
        n < returnTime blank blank_blockAligned.finiteRotorSupport j → (W blank n).cell ≠ c := by
  intro i j hij h
  obtain ⟨hV, hrot, _⟩ := h
  exact corner_avoidance i j hij hV hrot

/-- **The left endpoint, visibly**: under the two hypotheses of `corner_avoidance`, the origin — where the head is
at T_i — is not a corner of the common visited set (the special case n = T_i). -/
theorem origin_not_corner_of_common_visited : ∀ (i j : Nat), i < j → visitedIter i blank emptyVisited = visitedIter j blank emptyVisited →
    (∀ x, rotorOf (lapIter j blank x) = rotorOf (lapIter i blank x)) →
    ¬ IsCornerCell (visitedIter i blank emptyVisited) (0, 0) := by
  intro i j hij hV hrot hc
  have hT := returnTime_lt_of_lt blank blank_blockAligned.finiteRotorSupport hij
  exact (corner_avoidance i j hij hV hrot (0, 0) hc).2.2 (returnTime blank blank_blockAligned.finiteRotorSupport i)
    (Nat.le_refl _) hT (atOrigin_W_returnTime blank blank_blockAligned i).1

end TurmiteLean.Parity
