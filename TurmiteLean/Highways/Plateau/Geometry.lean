import TurmiteLean.Highways.ZeroTours
import TurmiteLean.Highways.VisitedBridge
import TurmiteLean.Parity.EqualVisitedDuration
import TurmiteLean.Parity.ReturnDataBridge

/-!
# Plateau geometry and visitedness (new module)

New in the M2 plateau-reduction milestone of 2026-11-25; it is not one of the M5 sources, and it changes no existing
module, definition or theorem statement.

**Names.** For a rank `m` the module names the run of blank LLRR returns between the discovery of the `m`-th and of
the `(m+1)`-st cell of the inclusive four-colour footprint: `firstReturn m = tour (H4 m) + 1` (a_m),
`lastReturn m = tour (H4 (m+1))` (b_m) and `footprint m = sites llrr (H4 m)` (D_m). The endpoint identities
`finish (H4 m) = T (firstReturn m)` and `start (H4 (m+1)) = T (lastReturn m)` are proved, not assumed, and give
`zeroGap m = T (lastReturn m) - T (firstReturn m)` in natural subtraction.

**The canonical footprint.** `footprint m` is a mathematical canonical presentation of a set of cells: the
duplicate-free list of the cells occupied at the times `0, …, H4 m`. It is not an additional M6 input and not an
executable construction from stored data. For `m ≥ 1` it has exactly `m` entries.

**What is proved.** For `m ≥ 1` and every POSITIVE return `i`, three conditions are equivalent:
`firstReturn m ≤ i ≤ lastReturn m`; `area llrr (T i) = m`; and "the stored visited set
`visitedIter i Parity.blank emptyVisited` is exactly the set of `footprint m`". The inclusive footprint (`Seen`,
`sites`, `area`) and the strict stored history (`visitedIter`) are kept distinct; they are related only through
`VisitedBridge.seen_at_return`, whose hypothesis `0 < i` is carried here (at `i = 0` the area is already one while the
stored visited set does not contain the origin). Set equalities are derived from the growth of the footprint together
with the exact lengths of duplicate-free lists, never from equal cardinalities alone.

The three cases of a rank `m ≥ 1`:
* empty, `lastReturn m < firstReturn m`: the two discoveries lie in one tour, and no positive return has area `m`;
* singleton, `firstReturn m = lastReturn m`: exactly one return, contributing zero duration;
* proper interval, `firstReturn m < lastReturn m`: distinct returns with one stored visited set, and `0 < zeroGap m`.

Warning: `zeroGap m = 0` holds exactly when `lastReturn m ≤ firstReturn m`, that is in the singleton case as well as in
the empty one. `zeroGap m = 0` does not mean that the interval of returns is empty.

Every pair of returns `i < j` with equal stored visited sets lies in the run of the rank `m = area llrr (T i)`, with
`T j - T i ≤ zeroGap m`; the positivity of `i` is derived from the library's `equal_visited_returns_index_pos`, not
assumed. The corollary for distinct odd returns satisfying `BlankReturnDataEq` is conditional only.

**Inherited, not reproved.** The integrated clock and footprint results `bracket`, `rank_rises`, `zero_gap_flat`,
`hit_spec`, `hit_exact`, `hit4_first`, `attainable`, `mono`, `mem_sites`, `distinct`, `fast_parity` and
`VisitedBridge.seen_at_return`; the library's `returnTime_lt_of_lt`, `returnTime_ge`, `atOrigin_W_returnTime` and
`equal_visited_returns_index_pos`.

**Still open.** Every polynomial bound on the plateau durations, and determination on R: nothing here decides either.
No proof in this module evaluates the trajectory beyond its initial state.
-/

namespace TurmiteLean.Highways.Plateau
open TurmiteLean.Parity GrowthClock AreaClock ZeroTours

/-- a_m: the first return after the tour in which the `m`-th cell is discovered. -/
noncomputable def firstReturn (m : Nat) : Nat := tour (H4 m) + 1
/-- b_m: the return that opens the tour in which the `(m+1)`-st cell is discovered. -/
noncomputable def lastReturn (m : Nat) : Nat := tour (H4 (m+1))
/-- D_m: the cells occupied at the times `0, …, H4 m`, as the integrated duplicate-free list `sites`. A mathematical
canonical presentation, not an M6 input and not an executable construction from stored data. -/
noncomputable def footprint (m : Nat) : List Cell := sites llrr (H4 m)

/-! ## Helpers: return times, tours and the inclusive footprint -/

/-- Helper: return times are monotone in the index (from the library's `returnTime_lt_of_lt`). -/
theorem T_le_of_le {i j : Nat} (h : i ≤ j) : T i ≤ T j := by
  rcases Nat.lt_or_ge i j with lt | ge
  · exact Nat.le_of_lt (returnTime_lt_of_lt Parity.blank blank_blockAligned.finiteRotorSupport lt)
  · rw [Nat.le_antisymm h ge]
    exact Nat.le_refl _

/-- Helper: return times order the indices strictly. -/
theorem T_lt_iff {i j : Nat} : T i < T j ↔ i < j := by
  constructor
  · intro h
    apply Nat.lt_of_not_ge
    intro ge
    exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le h (T_le_of_le ge))
  · intro h
    exact returnTime_lt_of_lt Parity.blank blank_blockAligned.finiteRotorSupport h

/-- Helper: return times order the indices, non-strict form. -/
theorem T_le_iff {i j : Nat} : T i ≤ T j ↔ i ≤ j := by
  constructor
  · intro h
    apply Nat.le_of_not_gt
    intro gt
    exact Nat.lt_irrefl _ (Nat.lt_of_le_of_lt h (T_lt_iff.mpr gt))
  · exact T_le_of_le

/-- Helper: the tour containing the time `t` has index at least `i` exactly when the return `i` lies at or before `t`
(from `bracket` and the strict growth of return times). -/
theorem le_tour_iff (i t : Nat) : i ≤ tour t ↔ T i ≤ t := by
  have lo : T (tour t) ≤ t := (bracket t).1
  have hi : t < T (tour t) + L (tour t) := (bracket t).2
  have next : T (tour t + 1) = T (tour t) + L (tour t) := rfl
  constructor
  · intro h
    exact Nat.le_trans (T_le_of_le h) lo
  · intro h
    have lt : T i < T (tour t + 1) := by omega
    exact Nat.le_of_lt_succ (T_lt_iff.mp lt)

/-- Helper: the tour index is monotone in time. -/
theorem tour_mono {t u : Nat} (h : t ≤ u) : tour t ≤ tour u :=
  (le_tour_iff (tour t) u).mpr (Nat.le_trans (bracket t).1 h)

/-- Helper: the inclusive footprint of a literal word is never empty: the cell occupied at time `0` belongs to it at
every time. -/
theorem area_pos (w : Word) (t : Nat) : 0 < area w t :=
  List.length_pos_of_mem ((mem_sites w t (orbit w 0).cell).mpr ⟨0, Nat.zero_le t, rfl⟩)

/-- Helper: the first hit of a rank lies at or before every time at which the area has reached that rank. -/
theorem H4_le_of_le_area {m t : Nat} (h : m ≤ area llrr t) : H4 m ≤ t := by
  apply Nat.le_of_not_gt
  intro lt
  have below := (hit_spec llrr m (attainable m).1).2 t lt
  omega

/-- Helper: a time at which the area is still below a rank lies strictly before the first hit of that rank. -/
theorem lt_H4_of_area_lt {m t : Nat} (h : area llrr t < m) : t < H4 m := by
  apply Nat.lt_of_not_ge
  intro ge
  have up := (hit_spec llrr m (attainable m).1).1
  have grown := mono llrr ge
  change m ≤ area llrr (H4 m) at up
  omega

/-- Helper: for a rank `m ≥ 1` the first hit `H4 m` is never a positive return time: at a positive return the head is
at the origin, which it occupied at time `0`, so the cell is not new. -/
theorem H4_ne_T (m i : Nat) (pos : 0 < m) (ipos : 0 < i) : H4 m ≠ T i := by
  intro eqn
  have first := hit4_first m pos
  have home : (W Parity.blank (T i)).cell = (0,0) :=
    (atOrigin_W_returnTime Parity.blank blank_blockAligned i).1
  have atOrigin : (fast (H4 m)).cell = (0,0) := by
    rw [eqn, fast_parity]
    exact home
  have initial : (fast 0).cell = (0,0) := rfl
  have later : 0 < H4 m := by
    rw [eqn]
    exact Nat.lt_of_lt_of_le ipos (returnTime_ge _ _ i)
  exact first.2 0 later (initial.trans atOrigin.symm)

/-- Helper (list reasoning): a duplicate-free list contained in a list that is not longer contains that list. -/
private theorem subset_of_length_le {l₁ l₂ : List Cell} (nd : l₁.Nodup) (sub : l₁ ⊆ l₂)
    (len : l₂.length ≤ l₁.length) : l₂ ⊆ l₁ := by
  intro y hy
  apply Classical.byContradiction
  intro hny
  have nd' : (y :: l₁).Nodup := List.nodup_cons.mpr ⟨hny, nd⟩
  have sub' : (y :: l₁) ⊆ l₂ := by
    intro x hx
    rcases List.mem_cons.mp hx with eqn | hx
    · rw [eqn]
      exact hy
    · exact sub hx
  have le := nd'.length_le_of_subset sub'
  simp only [List.length_cons] at le
  omega

/-- Helper (list reasoning): two duplicate-free lists with the same members have the same length. -/
private theorem same_members_length {l₁ l₂ : List Cell} (n₁ : l₁.Nodup) (n₂ : l₂.Nodup)
    (h : ∀ x, x ∈ l₁ ↔ x ∈ l₂) : l₁.length = l₂.length :=
  Nat.le_antisymm (n₁.length_le_of_subset (fun x hx => (h x).1 hx))
    (n₂.length_le_of_subset (fun x hx => (h x).2 hx))

/-- Helper: at a positive return the stored visited set is presented by the integrated list `sites llrr (T i)`
(through `VisitedBridge.seen_at_return`, used with its hypothesis `0 < i`). -/
theorem presented_by_sites (i : Nat) (ipos : 0 < i) :
    ∀ x, visitedIter i Parity.blank emptyVisited x = true ↔ x ∈ sites llrr (T i) :=
  fun x => (VisitedBridge.seen_at_return i ipos x).symm.trans (mem_sites llrr (T i) x).symm

/-! ## Endpoint identities -/

/-- The end of the tour of the `m`-th discovery is the return `firstReturn m`, for every `m`. -/
theorem finish_eq_T_firstReturn (m : Nat) : finish (H4 m) = T (firstReturn m) := rfl

/-- The start of the tour of the `(m+1)`-st discovery is the return `lastReturn m`, for every `m`. -/
theorem start_eq_T_lastReturn (m : Nat) : start (H4 (m+1)) = T (lastReturn m) := rfl

/-- The zero gap of rank `m` is the time from the return `firstReturn m` to the return `lastReturn m`, in natural
subtraction, for every `m`. -/
theorem zeroGap_eq (m : Nat) : zeroGap m = T (lastReturn m) - T (firstReturn m) := by
  show start (H4 (m+1)) - finish (H4 m) = T (lastReturn m) - T (firstReturn m)
  rw [finish_eq_T_firstReturn, start_eq_T_lastReturn]

/-! ## A. The canonical footprint -/

/-- `footprint m` has no repeated cell, for every `m`. -/
theorem footprint_nodup (m : Nat) : (footprint m).Nodup := distinct llrr (H4 m)

/-- For `m ≥ 1`, `footprint m` has exactly `m` entries (the area at the first hit of rank `m` is `m`). -/
theorem footprint_length (m : Nat) (pos : 0 < m) : (footprint m).length = m :=
  hit_exact llrr m pos (attainable m).1

/-- A cell belongs to `footprint m` exactly when it is in the inclusive footprint at `H4 m`, for every `m`. -/
theorem mem_footprint (m : Nat) (x : Cell) : x ∈ footprint m ↔ Seen llrr (H4 m) x :=
  mem_sites llrr (H4 m) x

/-! ## B. The exact interval of positive returns -/

/-- For `m ≥ 1`, every return `i` with `firstReturn m ≤ i ≤ lastReturn m` has area `m`; no positivity of `i` is needed
(such an `i` is at least `firstReturn m ≥ 1`). -/
theorem area_of_mem_interval (m i : Nat) (pos : 0 < m) (lo : firstReturn m ≤ i) (hi : i ≤ lastReturn m) :
    area llrr (T i) = m :=
  zero_gap_flat m (T i) pos
    (Nat.le_trans (Nat.le_of_eq (finish_eq_T_firstReturn m)) (T_le_of_le lo))
    (Nat.le_trans (T_le_of_le hi) (Nat.le_of_eq (start_eq_T_lastReturn m).symm))

/-- For `m ≥ 1` and a positive return `i`: the area at `T i` is `m` exactly when `i` lies in the run
`firstReturn m … lastReturn m`. -/
theorem area_eq_iff_mem_interval (m i : Nat) (pos : 0 < m) (ipos : 0 < i) :
    (area llrr (T i) = m ↔ firstReturn m ≤ i ∧ i ≤ lastReturn m) := by
  constructor
  · intro h
    have reached : H4 m ≤ T i := H4_le_of_le_area (Nat.le_of_eq h.symm)
    have strict : H4 m < T i := Nat.lt_of_le_of_ne reached (H4_ne_T m i pos ipos)
    have below : T i < H4 (m+1) := lt_H4_of_area_lt (by omega)
    have notLe : ¬ i ≤ tour (H4 m) := fun hle =>
      Nat.lt_irrefl _ (Nat.lt_of_lt_of_le strict ((le_tour_iff i (H4 m)).mp hle))
    constructor
    · show tour (H4 m) + 1 ≤ i
      omega
    · show i ≤ tour (H4 (m+1))
      exact (le_tour_iff i (H4 (m+1))).mpr (Nat.le_of_lt below)
  · intro ⟨lo, hi⟩
    exact area_of_mem_interval m i pos lo hi

/-- For `m ≥ 1` and a positive return `i`: the area at `T i` is `m` exactly when `footprint m` presents the stored
visited set at return `i`. The inclusion of `footprint m` in the footprint at `T i` comes from the growth of the
footprint; the reverse inclusion from the exact length `m` of both duplicate-free lists. -/
theorem area_eq_iff_presented (m i : Nat) (pos : 0 < m) (ipos : 0 < i) :
    (area llrr (T i) = m ↔ ∀ x, visitedIter i Parity.blank emptyVisited x = true ↔ x ∈ footprint m) := by
  have stored := presented_by_sites i ipos
  constructor
  · intro h
    have reached : H4 m ≤ T i := H4_le_of_le_area (Nat.le_of_eq h.symm)
    have sub : footprint m ⊆ sites llrr (T i) := by
      intro x hx
      obtain ⟨u, hu, eqn⟩ := (mem_footprint m x).mp hx
      exact (mem_sites llrr (T i) x).mpr ⟨u, Nat.le_trans hu reached, eqn⟩
    have len : (sites llrr (T i)).length ≤ (footprint m).length := by
      rw [footprint_length m pos]
      exact Nat.le_of_eq h
    have back := subset_of_length_le (footprint_nodup m) sub len
    intro x
    rw [stored x]
    exact ⟨fun hx => back hx, fun hx => sub hx⟩
  · intro h
    have members : ∀ x, x ∈ sites llrr (T i) ↔ x ∈ footprint m := fun x => (stored x).symm.trans (h x)
    have eq := same_members_length (distinct llrr (T i)) (footprint_nodup m) members
    rw [footprint_length m pos] at eq
    exact eq

/-- The plateau correspondence, all three conclusions together: for `m ≥ 1` and every positive return `i`, the
conditions `firstReturn m ≤ i ≤ lastReturn m`, `area llrr (T i) = m` and "`footprint m` presents the stored visited
set at return `i`" are pairwise equivalent. -/
theorem plateau_correspondence (m i : Nat) (pos : 0 < m) (ipos : 0 < i) :
    ((firstReturn m ≤ i ∧ i ≤ lastReturn m) ↔ area llrr (T i) = m) ∧
    (area llrr (T i) = m ↔ ∀ x, visitedIter i Parity.blank emptyVisited x = true ↔ x ∈ footprint m) ∧
    ((firstReturn m ≤ i ∧ i ≤ lastReturn m) ↔
      ∀ x, visitedIter i Parity.blank emptyVisited x = true ↔ x ∈ footprint m) :=
  ⟨(area_eq_iff_mem_interval m i pos ipos).symm, area_eq_iff_presented m i pos ipos,
    (area_eq_iff_mem_interval m i pos ipos).symm.trans (area_eq_iff_presented m i pos ipos)⟩

/-! ## The three cases and the zero-gap warning -/

/-- For `m ≥ 1`, `firstReturn m ≤ lastReturn m + 1`: the run of a rank is never "more than empty", because the tour
index does not decrease from one discovery to the next. -/
theorem firstReturn_le_lastReturn_succ (m : Nat) (pos : 0 < m) : firstReturn m ≤ lastReturn m + 1 := by
  have h := tour_mono (Nat.le_of_lt (rank_rises m pos))
  show tour (H4 m) + 1 ≤ tour (H4 (m+1)) + 1
  omega

/-- The empty case. For `m ≥ 1`, `lastReturn m < firstReturn m` exactly when the `m`-th and the `(m+1)`-st discoveries
lie in one tour. -/
theorem empty_iff_same_tour (m : Nat) (pos : 0 < m) :
    (lastReturn m < firstReturn m ↔ tour (H4 (m+1)) = tour (H4 m)) := by
  have h := tour_mono (Nat.le_of_lt (rank_rises m pos))
  show tour (H4 (m+1)) < tour (H4 m) + 1 ↔ tour (H4 (m+1)) = tour (H4 m)
  constructor
  · intro lt
    omega
  · intro eqn
    omega

/-- The empty case. For `m ≥ 1` with `lastReturn m < firstReturn m`, no positive return has area `m`. -/
theorem empty_no_return (m : Nat) (pos : 0 < m) (empty : lastReturn m < firstReturn m) :
    ∀ i : Nat, 0 < i → area llrr (T i) ≠ m := by
  intro i ipos h
  obtain ⟨lo, hi⟩ := (area_eq_iff_mem_interval m i pos ipos).mp h
  omega

/-- The singleton case. For `m ≥ 1` with `firstReturn m = lastReturn m`, the zero gap is `0` and the only positive
return of area `m` is `firstReturn m`: one return, zero duration. -/
theorem singleton_return (m : Nat) (pos : 0 < m) (single : firstReturn m = lastReturn m) :
    zeroGap m = 0 ∧ ∀ i : Nat, 0 < i → (area llrr (T i) = m ↔ i = firstReturn m) := by
  refine ⟨?_, ?_⟩
  · rw [zeroGap_eq, single]
    exact Nat.sub_self _
  · intro i ipos
    rw [area_eq_iff_mem_interval m i pos ipos]
    constructor
    · intro ⟨lo, hi⟩
      omega
    · intro eqn
      exact ⟨by omega, by omega⟩

/-- The proper-interval case. For `m ≥ 1` with `firstReturn m < lastReturn m`, the two end returns are distinct
returns of area `m` with one stored visited set, and the zero gap is positive. -/
theorem proper_interval (m : Nat) (pos : 0 < m) (proper : firstReturn m < lastReturn m) :
    0 < zeroGap m ∧ T (firstReturn m) < T (lastReturn m) ∧
    area llrr (T (firstReturn m)) = m ∧ area llrr (T (lastReturn m)) = m ∧
    visitedIter (firstReturn m) Parity.blank emptyVisited = visitedIter (lastReturn m) Parity.blank emptyVisited := by
  have lt : T (firstReturn m) < T (lastReturn m) := T_lt_iff.mpr proper
  have fpos : 0 < firstReturn m := by
    show 0 < tour (H4 m) + 1
    omega
  have lpos : 0 < lastReturn m := Nat.lt_of_le_of_lt (Nat.zero_le _) proper
  have a1 : area llrr (T (firstReturn m)) = m :=
    area_of_mem_interval m _ pos (Nat.le_refl _) (Nat.le_of_lt proper)
  have a2 : area llrr (T (lastReturn m)) = m :=
    area_of_mem_interval m _ pos (Nat.le_of_lt proper) (Nat.le_refl _)
  have p1 := (area_eq_iff_presented m _ pos fpos).mp a1
  have p2 := (area_eq_iff_presented m _ pos lpos).mp a2
  refine ⟨?_, lt, a1, a2, ?_⟩
  · rw [zeroGap_eq]
    omega
  · funext x
    exact Bool.eq_iff_iff.mpr ((p1 x).trans (p2 x).symm)

/-- The zero-gap warning, for every `m`: `zeroGap m = 0` exactly when `lastReturn m ≤ firstReturn m`. This covers the
singleton case as well as the empty one, so `zeroGap m = 0` does not mean that the interval of returns is empty. -/
theorem zeroGap_eq_zero_iff (m : Nat) : zeroGap m = 0 ↔ lastReturn m ≤ firstReturn m := by
  rw [zeroGap_eq, Nat.sub_eq_zero_iff_le]
  exact T_le_iff

/-! ## C. Every equal-visited pair lies in one plateau -/

/-- Every duplicate-free list presenting the stored visited set at a positive return `i` has length `area llrr (T i)`
(it has the same members as the integrated list `sites llrr (T i)`). -/
theorem presenting_length (i : Nat) (ipos : 0 < i) (D : List Cell) (nd : D.Nodup)
    (pres : ∀ x, visitedIter i Parity.blank emptyVisited x = true ↔ x ∈ D) : D.length = area llrr (T i) :=
  same_members_length nd (distinct llrr (T i)) (fun x => (pres x).symm.trans (presented_by_sites i ipos x))

/-- Every pair of returns `i < j` with equal stored visited sets lies in one plateau. With `m = area llrr (T i)`:
`0 < i` (derived from the library's `equal_visited_returns_index_pos`, not assumed), `m ≥ 1`, `area llrr (T j) = m`,
both returns lie in the run `firstReturn m … lastReturn m`, `footprint m` presents their common stored visited set, and
`T j - T i ≤ zeroGap m`. -/
theorem equal_visited_same_plateau (i j : Nat) (hij : i < j)
    (hV : visitedIter i Parity.blank emptyVisited = visitedIter j Parity.blank emptyVisited) :
    ∃ m : Nat, m = area llrr (T i) ∧ 0 < i ∧ 1 ≤ m ∧ area llrr (T j) = m ∧
      firstReturn m ≤ i ∧ i ≤ lastReturn m ∧ firstReturn m ≤ j ∧ j ≤ lastReturn m ∧
      (∀ x, visitedIter i Parity.blank emptyVisited x = true ↔ x ∈ footprint m) ∧
      (∀ x, visitedIter j Parity.blank emptyVisited x = true ↔ x ∈ footprint m) ∧
      T j - T i ≤ zeroGap m := by
  have ipos : 0 < i := equal_visited_returns_index_pos i j hij hV
  have jpos : 0 < j := Nat.lt_trans ipos hij
  have mpos : 0 < area llrr (T i) := area_pos llrr (T i)
  have presJ : ∀ x, visitedIter j Parity.blank emptyVisited x = true ↔ x ∈ sites llrr (T i) := by
    intro x
    rw [← hV]
    exact presented_by_sites i ipos x
  have areaJ : area llrr (T j) = area llrr (T i) :=
    (presenting_length j jpos (sites llrr (T i)) (distinct llrr (T i)) presJ).symm
  obtain ⟨li, ui⟩ := (area_eq_iff_mem_interval _ i mpos ipos).mp rfl
  obtain ⟨lj, uj⟩ := (area_eq_iff_mem_interval _ j mpos jpos).mp areaJ
  refine ⟨area llrr (T i), rfl, ipos, mpos, areaJ, li, ui, lj, uj,
    (area_eq_iff_presented _ i mpos ipos).mp rfl, (area_eq_iff_presented _ j mpos jpos).mp areaJ, ?_⟩
  rw [zeroGap_eq]
  have a := T_le_of_le li
  have b := T_le_of_le uj
  have c := T_lt_iff.mpr hij
  omega

/-- The conditional corollary for collisions. This corollary is conditional only: given distinct odd returns
satisfying `BlankReturnDataEq`, it proves that they lie in one zero gap with the stated duration bound, both returns in
the run `firstReturn m … lastReturn m` of `m = area llrr (T i)`, `footprint m` presenting both stored visited sets,
and `T j - T i ≤ zeroGap m ∧ T i - T j ≤ zeroGap m`. It establishes neither the existence nor the absence of such a
collision, and it neither proves nor refutes determination on R. Only the first conjunct of `BlankReturnDataEq`, the
equality of the stored visited sets, enters the proof; the two oddness hypotheses match the determination target and
are not used, so (as the unused-variables linter reports) their binders carry a leading underscore. -/
theorem odd_collision_same_plateau (i j : Nat) (_iodd : i % 2 = 1) (_jodd : j % 2 = 1) (hne : i ≠ j)
    (h : BlankReturnDataEq i j) :
    ∃ m : Nat, 1 ≤ m ∧ 0 < i ∧ 0 < j ∧ area llrr (T i) = m ∧ area llrr (T j) = m ∧
      firstReturn m ≤ i ∧ i ≤ lastReturn m ∧ firstReturn m ≤ j ∧ j ≤ lastReturn m ∧
      (∀ x, visitedIter i Parity.blank emptyVisited x = true ↔ x ∈ footprint m) ∧
      (∀ x, visitedIter j Parity.blank emptyVisited x = true ↔ x ∈ footprint m) ∧
      T j - T i ≤ zeroGap m ∧ T i - T j ≤ zeroGap m := by
  have hV : visitedIter i Parity.blank emptyVisited = visitedIter j Parity.blank emptyVisited :=
    ((blankReturnDataEq_iff i j).mp h).1
  rcases Nat.lt_or_gt_of_ne hne with lt | gt
  · obtain ⟨m, hm, ipos, mpos, areaJ, li, ui, lj, uj, pi, pj, dur⟩ := equal_visited_same_plateau i j lt hV
    have back : T i - T j ≤ zeroGap m := by
      have order := T_lt_iff.mpr lt
      omega
    exact ⟨m, mpos, ipos, Nat.lt_trans ipos lt, hm.symm, areaJ, li, ui, lj, uj, pi, pj, dur, back⟩
  · obtain ⟨m, hm, jpos, mpos, areaI, lj, uj, li, ui, pj, pi, dur⟩ := equal_visited_same_plateau j i gt hV.symm
    have back : T j - T i ≤ zeroGap m := by
      have order := T_lt_iff.mpr gt
      omega
    exact ⟨m, mpos, Nat.lt_trans jpos gt, jpos, areaI, hm.symm, li, ui, lj, uj, pi, pj, back, dur⟩

#print axioms T_le_of_le
#print axioms T_lt_iff
#print axioms T_le_iff
#print axioms le_tour_iff
#print axioms tour_mono
#print axioms area_pos
#print axioms H4_le_of_le_area
#print axioms lt_H4_of_area_lt
#print axioms H4_ne_T
#print axioms presented_by_sites
#print axioms finish_eq_T_firstReturn
#print axioms start_eq_T_lastReturn
#print axioms zeroGap_eq
#print axioms footprint_nodup
#print axioms footprint_length
#print axioms mem_footprint
#print axioms area_of_mem_interval
#print axioms area_eq_iff_mem_interval
#print axioms area_eq_iff_presented
#print axioms plateau_correspondence
#print axioms firstReturn_le_lastReturn_succ
#print axioms empty_iff_same_tour
#print axioms empty_no_return
#print axioms singleton_return
#print axioms proper_interval
#print axioms zeroGap_eq_zero_iff
#print axioms presenting_length
#print axioms equal_visited_same_plateau
#print axioms odd_collision_same_plateau

end TurmiteLean.Highways.Plateau
