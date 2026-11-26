import TurmiteLean.Highways.PlateauSeparation.Shadow
import TurmiteLean.Highways.Plateau.Geometry
import TurmiteLean.Highways.TourStarts

/-!
# Endpoint parity, end-strip separation and the isolation of the terminal odd returns (new module)

New in the M2 plateau end-strip milestone of 2026-11-26; it is not one of the M5 sources, and it changes no existing
module, definition or theorem statement.

**What is proved.** For a rank `m ≥ 1`, with a_m = `firstReturn m` and b_m = `lastReturn m`:
* `same_plateau_visited_eq`: the returns of one plateau have one stored visited set;
* `firstReturn_odd`, `lastReturn_even` (for every `m`), `firstReturn_ne_lastReturn` and `nonempty_proper`: a_m is
  odd, b_m is even, a_m ≠ b_m, and a nonempty plateau interval is a proper interval;
* `end_strip_records_ne` (Theorem E): odd returns `i < j` of the plateau with equal rotor fields and b_m < j + 4 have
  different complete stored records;
* `collision_margin`, `collision_margin_odd` and `collision_margin_exists`: two odd returns `i < j` of the plateau with
  equal data have j + 4 ≤ b_m, hence j + 5 ≤ b_m and j ≤ b_m − 5;
* `equal_visited_mem_plateau`, `end_strip_isolated` and the corollaries for b_m − 1 and b_m − 3: an odd return `k` of
  the plateau with b_m < k + 4 shares its data with no other odd return, earlier or later.

**What Theorem E is.** It restricts the POSITION of a collision in its plateau, not the observability of its witness:
no observability premise, and no record or label hypothesis, enters it. Its proof follows the commissioned route:
assume the records equal; plateau membership gives positivity and common visitedness (`same_plateau_visited_eq`), hence
`BlankReturnDataEq i j`; with q = `lastReturn m + 1 - j`, 1 ≤ q ≤ 4 and j + q = b_m + 1; i + q lies in the plateau;
the visited-set shadow at q (`visited_shadow`) and the converse plateau correspondence then put j + q = b_m + 1 in the
plateau, which is false.

**The isolation is among odd returns only.** `end_strip_isolated` quantifies over every odd `l`, earlier or later than
`k`; that such an `l` lies in the same plateau is derived (`equal_visited_mem_plateau`), not assumed. Nothing is
claimed about even returns.

**Inherited, not reproved.** `plateau_correspondence`, `odd_collision_same_plateau` and the definitions `firstReturn`
and `lastReturn` (plateau geometry); `discovery_tour_even` (tour starts, used as `Footprint.discovery_tour_even`);
`blankReturnDataEq_iff` and `blankReturnDataEq_symm` (return-data bridge); `visited_shadow` (the shadow module).

**Still open.** Whether any collision exists, and determination on R: nothing here decides either. No discovery time,
tour index or return is evaluated.
-/

namespace TurmiteLean.Highways.PlateauSeparation
open TurmiteLean.Parity GrowthClock AreaClock ZeroTours Plateau

/-- The returns of one plateau have one stored visited set: for `m ≥ 1` and `i`, `j` between `firstReturn m` and
`lastReturn m`, both are positive and the plateau correspondence presents both visited sets by `footprint m`. -/
theorem same_plateau_visited_eq (m i j : Nat) (pos : 0 < m) (li : firstReturn m ≤ i) (ui : i ≤ lastReturn m)
    (lj : firstReturn m ≤ j) (uj : j ≤ lastReturn m) :
    visitedIter i Parity.blank emptyVisited = visitedIter j Parity.blank emptyVisited := by
  have fpos : 0 < firstReturn m := by
    show 0 < tour (H4 m) + 1
    omega
  have pi := (plateau_correspondence m i pos (by omega)).2.2.mp ⟨li, ui⟩
  have pj := (plateau_correspondence m j pos (by omega)).2.2.mp ⟨lj, uj⟩
  funext x
  exact Bool.eq_iff_iff.mpr ((pi x).trans (pj x).symm)

/-- For `m ≥ 1` the first return of the plateau is odd: `firstReturn m` is `tour (H4 m) + 1`, and the tour of the
`m`-th discovery is even (`discovery_tour_even` at `m`). -/
theorem firstReturn_odd (m : Nat) (pos : 0 < m) : firstReturn m % 2 = 1 := by
  have even := Footprint.discovery_tour_even m pos
  show (tour (H4 m) + 1) % 2 = 1
  omega

/-- For every `m` the last return of the plateau is even: `lastReturn m` is `tour (H4 (m + 1))`, and the tour of the
`(m + 1)`-st discovery is even (`discovery_tour_even` at `m + 1`). The commission lists this for `m > 0`; no positivity
of `m` is needed, so the statement is given for every `m`. -/
theorem lastReturn_even (m : Nat) : lastReturn m % 2 = 0 :=
  Footprint.discovery_tour_even (m + 1) (Nat.succ_pos m)

/-- For `m ≥ 1` the two ends of the plateau differ: one is odd and the other even. -/
theorem firstReturn_ne_lastReturn (m : Nat) (pos : 0 < m) : firstReturn m ≠ lastReturn m := by
  intro e
  have odd := firstReturn_odd m pos
  have even := lastReturn_even m
  rw [e] at odd
  omega

/-- For `m ≥ 1` a nonempty plateau interval is a proper interval. -/
theorem nonempty_proper (m : Nat) (pos : 0 < m) (h : firstReturn m ≤ lastReturn m) :
    firstReturn m < lastReturn m :=
  Nat.lt_of_le_of_ne h (firstReturn_ne_lastReturn m pos)

/-- **Theorem E.** Odd returns `i < j` of the plateau of rank `m ≥ 1` with equal rotor fields and
`lastReturn m < j + 4` have different complete stored records. The hypotheses are a rank, two odd indices in order in
its plateau, the strip condition and equal rotor fields; no observability, record or label hypothesis. -/
theorem end_strip_records_ne (m i j : Nat) (pos : 0 < m) (hi : i % 2 = 1) (hj : j % 2 = 1) (hij : i < j)
    (lo : firstReturn m ≤ i) (up : j ≤ lastReturn m) (strip : lastReturn m < j + 4)
    (hrot : ∀ x, rotorOf (lapIter j Parity.blank x) = rotorOf (lapIter i Parity.blank x)) :
    stageRecord (lapIter i Parity.blank) (visitedIter i Parity.blank emptyVisited) ≠
      stageRecord (lapIter j Parity.blank) (visitedIter j Parity.blank emptyVisited) := by
  -- assume the records equal
  intro hrec
  -- positivity and common visitedness from plateau membership
  have fpos : 0 < firstReturn m := by
    show 0 < tour (H4 m) + 1
    omega
  have hV : visitedIter i Parity.blank emptyVisited = visitedIter j Parity.blank emptyVisited :=
    same_plateau_visited_eq m i j pos lo (by omega) (by omega) up
  have h : BlankReturnDataEq i j := (blankReturnDataEq_iff i j).mpr ⟨hV, hrot, hrec⟩
  -- the offset q = lastReturn m + 1 - j
  obtain ⟨q, hq⟩ : ∃ q : Nat, q = lastReturn m + 1 - j := ⟨_, rfl⟩
  have q1 : 1 ≤ q := by omega
  have q4 : q ≤ 4 := by omega
  have jq : j + q = lastReturn m + 1 := by omega
  -- i + q lies inside the same plateau
  have iq_lo : firstReturn m ≤ i + q := by omega
  have iq_up : i + q ≤ lastReturn m := by omega
  -- the visited-set shadow at q
  have sh := visited_shadow i j hi hj h q q4
  have presI := (plateau_correspondence m (i + q) pos (by omega)).2.2.mp ⟨iq_lo, iq_up⟩
  have presJ : ∀ x, visitedIter (j + q) Parity.blank emptyVisited x = true ↔ x ∈ footprint m := by
    intro x
    rw [sh]
    exact presI x
  -- the converse plateau correspondence puts j + q inside the plateau, against its index
  obtain ⟨_, inside⟩ := (plateau_correspondence m (j + q) pos (by omega)).2.2.mpr presJ
  omega

/-- The collision margin: two odd returns `i < j` of the plateau of rank `m ≥ 1` with equal data have
`j + 4 ≤ lastReturn m` (the contrapositive of Theorem E with the record conjunct of the data). -/
theorem collision_margin (m i j : Nat) (pos : 0 < m) (hi : i % 2 = 1) (hj : j % 2 = 1) (hij : i < j)
    (lo : firstReturn m ≤ i) (up : j ≤ lastReturn m) (h : BlankReturnDataEq i j) : j + 4 ≤ lastReturn m := by
  obtain ⟨_, hrot, hrec⟩ := (blankReturnDataEq_iff i j).mp h
  apply Nat.le_of_not_gt
  intro strip
  exact end_strip_records_ne m i j pos hi hj hij lo up strip hrot hrec

/-- The collision margin in its odd/even form: with `j` odd and `lastReturn m` even, `j + 4 ≤ lastReturn m` gives
`j + 5 ≤ lastReturn m`; hence `5 ≤ lastReturn m` and, in natural subtraction, `j ≤ lastReturn m - 5`. -/
theorem collision_margin_odd (m i j : Nat) (pos : 0 < m) (hi : i % 2 = 1) (hj : j % 2 = 1) (hij : i < j)
    (lo : firstReturn m ≤ i) (up : j ≤ lastReturn m) (h : BlankReturnDataEq i j) :
    j + 5 ≤ lastReturn m ∧ 5 ≤ lastReturn m ∧ j ≤ lastReturn m - 5 := by
  have margin := collision_margin m i j pos hi hj hij lo up h
  have even := lastReturn_even m
  refine ⟨by omega, by omega, by omega⟩

/-- The collision margin with the rank derived, not given: two odd returns `i < j` with equal data lie in the plateau
of some rank `m ≥ 1` (`odd_collision_same_plateau`), and `j + 5 ≤ lastReturn m` there. -/
theorem collision_margin_exists (i j : Nat) (hi : i % 2 = 1) (hj : j % 2 = 1) (hij : i < j)
    (h : BlankReturnDataEq i j) : ∃ m : Nat, 0 < m ∧ firstReturn m ≤ i ∧ j + 5 ≤ lastReturn m := by
  obtain ⟨m, mpos, _, _, _, _, li, _, _, uj, _⟩ := odd_collision_same_plateau i j hi hj (Nat.ne_of_lt hij) h
  exact ⟨m, mpos, li, (collision_margin_odd m i j mpos hi hj hij li uj h).1⟩

/-- A competitor with the same visited set lies in the same plateau: for `m ≥ 1`, a return `k` of the plateau and a
positive return `l` with the same stored visited set, `l` lies between `firstReturn m` and `lastReturn m` (the plateau
correspondence forwards at `k` and backwards at `l`). -/
theorem equal_visited_mem_plateau (m k l : Nat) (pos : 0 < m) (lk : firstReturn m ≤ k) (uk : k ≤ lastReturn m)
    (lpos : 0 < l)
    (hV : visitedIter k Parity.blank emptyVisited = visitedIter l Parity.blank emptyVisited) :
    firstReturn m ≤ l ∧ l ≤ lastReturn m := by
  have fpos : 0 < firstReturn m := by
    show 0 < tour (H4 m) + 1
    omega
  have pk := (plateau_correspondence m k pos (by omega)).2.2.mp ⟨lk, uk⟩
  apply (plateau_correspondence m l pos lpos).2.2.mpr
  intro x
  rw [← hV]
  exact pk x

/-- **The isolation of an end-strip odd return.** For `m ≥ 1` and an odd return `k` of the plateau with
`lastReturn m < k + 4`, every odd `l` with the same data is `k`: earlier and later `l` alike, in any plateau. That `l`
lies in the same plateau is derived from the equal visited sets; nothing is claimed about even returns. -/
theorem end_strip_isolated (m k : Nat) (pos : 0 < m) (lk : firstReturn m ≤ k) (uk : k ≤ lastReturn m)
    (hk : k % 2 = 1) (strip : lastReturn m < k + 4) :
    ∀ l : Nat, l % 2 = 1 → BlankReturnDataEq k l → l = k := by
  intro l hl h
  have hV := ((blankReturnDataEq_iff k l).mp h).1
  obtain ⟨ll, ul⟩ := equal_visited_mem_plateau m k l pos lk uk (by omega) hV
  rcases Nat.lt_or_ge l k with lt | ge
  · -- an earlier competitor: the pair (l, k) would need k + 4 ≤ lastReturn m
    exfalso
    have margin := collision_margin m l k pos hl hk lt ll uk (blankReturnDataEq_symm k l h)
    omega
  · rcases Nat.lt_or_ge k l with gt | le
    · -- a later competitor: the pair (k, l) would need l + 4 ≤ lastReturn m
      exfalso
      have margin := collision_margin m k l pos hk hl gt lk ul h
      omega
    · omega

/-- Membership, parity and strip for `k = lastReturn m - 1`: for `m ≥ 1` and a nonempty plateau, `lastReturn m - 1`
lies in the plateau, is odd and satisfies `lastReturn m < (lastReturn m - 1) + 4`. -/
theorem last_odd_return_mem (m : Nat) (pos : 0 < m) (ne : firstReturn m ≤ lastReturn m) :
    firstReturn m ≤ lastReturn m - 1 ∧ lastReturn m - 1 ≤ lastReturn m ∧ (lastReturn m - 1) % 2 = 1 ∧
      lastReturn m < (lastReturn m - 1) + 4 := by
  have proper := nonempty_proper m pos ne
  have even := lastReturn_even m
  refine ⟨by omega, by omega, by omega, by omega⟩

/-- The last odd return of a nonempty plateau is isolated among all odd returns: for `m ≥ 1` with
`firstReturn m ≤ lastReturn m`, every odd `l` with the data of `lastReturn m - 1` is `lastReturn m - 1`. -/
theorem last_odd_return_isolated (m : Nat) (pos : 0 < m) (ne : firstReturn m ≤ lastReturn m) :
    ∀ l : Nat, l % 2 = 1 → BlankReturnDataEq (lastReturn m - 1) l → l = lastReturn m - 1 := by
  obtain ⟨lo, up, odd, strip⟩ := last_odd_return_mem m pos ne
  exact end_strip_isolated m (lastReturn m - 1) pos lo up odd strip

/-- Membership, parity and strip for `k = lastReturn m - 3`, which needs `firstReturn m + 3 ≤ lastReturn m` (the index
need not belong to a short plateau). The rank hypothesis `0 < m` is kept to match the fixed statement; this proof does
not use it. -/
theorem third_last_odd_return_mem (m : Nat) (_pos : 0 < m) (h3 : firstReturn m + 3 ≤ lastReturn m) :
    firstReturn m ≤ lastReturn m - 3 ∧ lastReturn m - 3 ≤ lastReturn m ∧ (lastReturn m - 3) % 2 = 1 ∧
      lastReturn m < (lastReturn m - 3) + 4 := by
  have even := lastReturn_even m
  refine ⟨by omega, by omega, by omega, by omega⟩

/-- The third-last odd return is isolated among all odd returns: for `m ≥ 1` with
`firstReturn m + 3 ≤ lastReturn m`, every odd `l` with the data of `lastReturn m - 3` is `lastReturn m - 3`. -/
theorem third_last_odd_return_isolated (m : Nat) (pos : 0 < m) (h3 : firstReturn m + 3 ≤ lastReturn m) :
    ∀ l : Nat, l % 2 = 1 → BlankReturnDataEq (lastReturn m - 3) l → l = lastReturn m - 3 := by
  obtain ⟨lo, up, odd, strip⟩ := third_last_odd_return_mem m pos h3
  exact end_strip_isolated m (lastReturn m - 3) pos lo up odd strip

#print axioms same_plateau_visited_eq
#print axioms firstReturn_odd
#print axioms lastReturn_even
#print axioms firstReturn_ne_lastReturn
#print axioms nonempty_proper
#print axioms end_strip_records_ne
#print axioms collision_margin
#print axioms collision_margin_odd
#print axioms collision_margin_exists
#print axioms equal_visited_mem_plateau
#print axioms end_strip_isolated
#print axioms last_odd_return_mem
#print axioms last_odd_return_isolated
#print axioms third_last_odd_return_mem
#print axioms third_last_odd_return_isolated

end TurmiteLean.Highways.PlateauSeparation
