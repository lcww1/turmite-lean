import TurmiteLean.Parity.EqualVisitedDuration
import TurmiteLean.Parity.CornerAvoidance

/-!
# The corner-excluded carrier between compatible blank returns (item 5)

Item 5 of the m6-confined-duration commission (`docs/m6_confined_duration_instruction_verbatim.md`). Notation as in
`EqualVisitedDuration.lean`; throughout, i < j, V_i = V_j and the full rotor fields at the two returns are equal.

* `CornerExcludedCarrier D`: a SEMANTIC predicate, the members of D that are not corners of D (`IsCornerCell`,
  `CornerCells.lean`); the carrier is A := `CornerExcludedCarrier (visitedIter i blank emptyVisited)`.
  `cornerExcludedCarrier_iff` unfolds it.
* `collision_head_mem_carrier`: every head position throughout the CLOSED interval [T_i, T_j] lies in A. It lies in
  V_i by `blank_head_visited_upto_return` and the visited-set equality; for n < T_j it is not a corner of V_i by the
  reviewed `corner_avoidance`; n = T_j is handled separately, through the common return pose (`atOrigin_W_returnTime`
  at i and at j: the head cell at T_j is the head cell at T_i) and the already-covered time T_i. The closing arrival
  is included in this state-counting result although it stays excluded from departure counts.
* `exists_cornerExcludedCarrier_presentation`: a duplicate-free finite list K presenting A exists (classical
  existence through `exists_nodup_visited_list`, `exists_exact_list_of_cover` and `exists_nodup_presentation`);
  `corner_excluded_carrier_nonempty`: K is nonempty under these hypotheses.
* `corner_excluded_duration_lt` and `corner_excluded_duration_bound`: T_j − T_i < 2 * K.length * 4 ^ K.length;
  `corner_excluded_duration_of_blankReturnDataEq`: the corollary for i < j and `BlankReturnDataEq i j` (its
  stored-record conjunct is not used).

A is a finite confinement carrier, not an asserted authentic visited set. Corners are deleted once: no statement
nests the predicate and corner deletion is not iterated; no blank-return corner-symbol theorem is applied to A.
These are semantic existence and duration theorems, not an executable carrier generator, an index-recovery
procedure or a modification of the oracle interface. `OddBlankReturnDataInjective` is neither proved nor refuted;
no collision is constructed or excluded; no return index is recovered; no residual input is eliminated; nothing is
evaluated; the C2 and replay budgets are unchanged; U1 is unresolved.
-/

namespace TurmiteLean.Parity

/-- **The corner-excluded carrier** of a Boolean cell set `D`: a member of `D` that is not a corner of `D`. A
semantic predicate, applied once; not a list and not a membership procedure. -/
def CornerExcludedCarrier (D : Cell → Bool) (c : Cell) : Prop :=
  D c = true ∧ ¬ IsCornerCell D c

/-- The carrier, unfolded. -/
theorem cornerExcludedCarrier_iff : ∀ (D : Cell → Bool) (c : Cell), CornerExcludedCarrier D c ↔ (D c = true ∧ ¬ IsCornerCell D c) :=
  fun _ _ => Iff.rfl

/-- **Confinement to the corner-excluded carrier, derived**: for i < j with V_i = V_j and equal rotor fields, every
head position throughout [T_i, T_j] lies in A — by `corner_avoidance` before T_j, and at T_j through the common
return pose and the time T_i. -/
theorem collision_head_mem_carrier : ∀ (i j : Nat), i < j → visitedIter i blank emptyVisited = visitedIter j blank emptyVisited →
    (∀ x, rotorOf (lapIter j blank x) = rotorOf (lapIter i blank x)) →
    ∀ (n : Nat), returnTime blank blank_blockAligned.finiteRotorSupport i ≤ n →
      n ≤ returnTime blank blank_blockAligned.finiteRotorSupport j →
      CornerExcludedCarrier (visitedIter i blank emptyVisited) (W blank n).cell := by
  intro i j hij hV hrot n hn1 hn2
  have hT : returnTime blank blank_blockAligned.finiteRotorSupport i <
      returnTime blank blank_blockAligned.finiteRotorSupport j :=
    returnTime_lt_of_lt blank blank_blockAligned.finiteRotorSupport hij
  have hbefore : ∀ m, returnTime blank blank_blockAligned.finiteRotorSupport i ≤ m →
      m < returnTime blank blank_blockAligned.finiteRotorSupport j →
      ¬ IsCornerCell (visitedIter i blank emptyVisited) (W blank m).cell := by
    intro m hm1 hm2 hc
    exact (corner_avoidance i j hij hV hrot (W blank m).cell hc).2.2 m hm1 hm2 rfl
  have hvis : visitedIter i blank emptyVisited (W blank n).cell = true := by
    have h := blank_head_visited_upto_return j (by omega) n hn2
    rw [← hV] at h
    exact h
  refine ⟨hvis, ?_⟩
  rcases Nat.lt_or_eq_of_le hn2 with hlt | heq
  · exact hbefore n hn1 hlt
  · have hsame : (W blank n).cell = (W blank (returnTime blank blank_blockAligned.finiteRotorSupport i)).cell := by
      rw [heq, (atOrigin_W_returnTime blank blank_blockAligned j).1,
        (atOrigin_W_returnTime blank blank_blockAligned i).1]
    rw [hsame]
    exact hbefore (returnTime blank blank_blockAligned.finiteRotorSupport i) (Nat.le_refl _) hT

/-- **A duplicate-free presentation of A exists** for every i: a classical existence proof through the reviewed
finite-list results, not a carrier generator. -/
theorem exists_cornerExcludedCarrier_presentation : ∀ (i : Nat), ∃ K : List Cell, K.Nodup ∧
    ∀ x, CornerExcludedCarrier (visitedIter i blank emptyVisited) x ↔ x ∈ K := by
  intro i
  obtain ⟨L, _, hL⟩ := exists_nodup_visited_list i
  obtain ⟨K0, hK0⟩ := exists_exact_list_of_cover (P := CornerExcludedCarrier (visitedIter i blank emptyVisited)) L
    (fun x hx => (hL x).mp hx.1)
  obtain ⟨K, hnd, _, hmem⟩ := exists_nodup_presentation K0
  exact ⟨K, hnd, fun x => (hK0 x).trans (hmem x).symm⟩

/-- **The presentation is nonempty** under the collision hypotheses: the head cell at T_i lies in A. -/
theorem corner_excluded_carrier_nonempty : ∀ (i j : Nat), i < j → visitedIter i blank emptyVisited = visitedIter j blank emptyVisited →
    (∀ x, rotorOf (lapIter j blank x) = rotorOf (lapIter i blank x)) →
    ∀ (K : List Cell), (∀ x, CornerExcludedCarrier (visitedIter i blank emptyVisited) x ↔ x ∈ K) → K ≠ [] := by
  intro i j hij hV hrot K hK hnil
  have hT := returnTime_lt_of_lt blank blank_blockAligned.finiteRotorSupport hij
  have hA := collision_head_mem_carrier i j hij hV hrot (returnTime blank blank_blockAligned.finiteRotorSupport i)
    (Nat.le_refl _) (Nat.le_of_lt hT)
  have hmem := (hK _).mp hA
  rw [hnil] at hmem
  exact absurd hmem List.not_mem_nil

/-- **The duration bound with the corner-excluded carrier**: T_j − T_i < 2 * K.length * 4 ^ K.length for every
duplicate-free K presenting A. -/
theorem corner_excluded_duration_lt : ∀ (i j : Nat), i < j → visitedIter i blank emptyVisited = visitedIter j blank emptyVisited →
    (∀ x, rotorOf (lapIter j blank x) = rotorOf (lapIter i blank x)) →
    ∀ (K : List Cell), K.Nodup → (∀ x, CornerExcludedCarrier (visitedIter i blank emptyVisited) x ↔ x ∈ K) →
      returnTime blank blank_blockAligned.finiteRotorSupport j -
          returnTime blank blank_blockAligned.finiteRotorSupport i < 2 * K.length * 4 ^ K.length := by
  intro i j hij hV hrot K hnd hK
  exact confined_interval_duration_lt blank (returnTime blank blank_blockAligned.finiteRotorSupport i)
    (returnTime blank blank_blockAligned.finiteRotorSupport j) K
    (Nat.le_of_lt (returnTime_lt_of_lt blank blank_blockAligned.finiteRotorSupport hij)) hnd
    (fun n hn1 hn2 => (hK _).mp (collision_head_mem_carrier i j hij hV hrot n hn1 hn2))

/-- **The existence form**: a duplicate-free, nonempty presentation K of A with the duration bound. -/
theorem corner_excluded_duration_bound : ∀ (i j : Nat), i < j → visitedIter i blank emptyVisited = visitedIter j blank emptyVisited →
    (∀ x, rotorOf (lapIter j blank x) = rotorOf (lapIter i blank x)) →
    ∃ K : List Cell, K.Nodup ∧ (∀ x, CornerExcludedCarrier (visitedIter i blank emptyVisited) x ↔ x ∈ K) ∧ K ≠ [] ∧
      returnTime blank blank_blockAligned.finiteRotorSupport j -
          returnTime blank blank_blockAligned.finiteRotorSupport i < 2 * K.length * 4 ^ K.length := by
  intro i j hij hV hrot
  obtain ⟨K, hnd, hK⟩ := exists_cornerExcludedCarrier_presentation i
  exact ⟨K, hnd, hK, corner_excluded_carrier_nonempty i j hij hV hrot K hK,
    corner_excluded_duration_lt i j hij hV hrot K hnd hK⟩

/-- **The corollary for equal permitted return data**: for i < j and `BlankReturnDataEq i j`, every duplicate-free
presentation K of A is nonempty and bounds the duration (the stored-record conjunct is not used). -/
theorem corner_excluded_duration_of_blankReturnDataEq : ∀ (i j : Nat), i < j → BlankReturnDataEq i j →
    ∀ (K : List Cell), K.Nodup → (∀ x, CornerExcludedCarrier (visitedIter i blank emptyVisited) x ↔ x ∈ K) →
      K ≠ [] ∧ returnTime blank blank_blockAligned.finiteRotorSupport j -
          returnTime blank blank_blockAligned.finiteRotorSupport i < 2 * K.length * 4 ^ K.length := by
  intro i j hij h K hnd hK
  obtain ⟨hV, hrot, _⟩ := h
  exact ⟨corner_excluded_carrier_nonempty i j hij hV hrot K hK, corner_excluded_duration_lt i j hij hV hrot K hnd hK⟩

end TurmiteLean.Parity
