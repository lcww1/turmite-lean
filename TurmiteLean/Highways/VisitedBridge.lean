import TurmiteLean.Highways.GrowthClock

/-!
# Visited-set conventions of the growth clock (new module)

This module is new in the M2 growth-clock integration of 2026-11-24; it is not one of the M5 sources.

`GrowthClock.Seen w t x` is the inclusive footprint: `x` is the head cell at some time `u ≤ t`.
The parity walker's `visited` flag marks a cell during the step that leaves it, so
`(W Parity.blank t).visited` is the strict footprint of the times `u < t` (`Parity.W_visited_iff`).
Hence the inclusive footprint at time `t` is the walker's visited set at time `t+1` ([V1], [V2]).
At a return `T i` with `0 < i` the head is back at the origin, which it already left at time `0`;
there the inclusive footprint equals the stored visited set `visitedIter i Parity.blank emptyVisited`
([V3], through `Parity.W_returnTime_visited`). At the start the two differ at the origin ([V4]):
it is seen at time `0` but not yet visited.
-/

namespace TurmiteLean.Highways.VisitedBridge
open TurmiteLean.Parity GrowthClock

/-- Helper: the word walker's cell is the parity walker's cell (from `GrowthClock.fast_parity`). -/
private theorem fast_cell_eq (u : Nat) : (fast u).cell = (W Parity.blank u).cell := by
  rw [fast_parity]; rfl

/-- [V1] The inclusive footprint at time t is the walker's visited set one step later. -/
theorem seen_iff_visited_succ (t : Nat) (x : Cell) :
    Seen llrr t x ↔ (W Parity.blank (t+1)).visited x = true := by
  rw [W_visited_iff]
  constructor
  · rintro ⟨u, hu, hx⟩
    exact ⟨u, Nat.lt_succ_of_le hu, (fast_cell_eq u).symm.trans hx⟩
  · rintro ⟨u, hu, hx⟩
    exact ⟨u, Nat.le_of_lt_succ hu, (fast_cell_eq u).trans hx⟩

/-- [V2] The walker's visited set is the strict footprint. -/
theorem visited_iff_before (t : Nat) (x : Cell) :
    (W Parity.blank t).visited x = true ↔ ∃ u, u < t ∧ (fast u).cell = x := by
  rw [W_visited_iff]
  constructor
  · rintro ⟨u, hu, hx⟩
    exact ⟨u, hu, (fast_cell_eq u).trans hx⟩
  · rintro ⟨u, hu, hx⟩
    exact ⟨u, hu, (fast_cell_eq u).symm.trans hx⟩

/-- [V3] At every return after the start the inclusive footprint is the stored visited set. -/
theorem seen_at_return (i : Nat) (pos : 0 < i) (x : Cell) :
    Seen llrr (T i) x ↔ visitedIter i Parity.blank emptyVisited x = true := by
  have stored : (W Parity.blank (T i)).visited = visitedIter i Parity.blank emptyVisited :=
    W_returnTime_visited Parity.blank blank_blockAligned i
  rw [← stored, visited_iff_before]
  have start : 0 < T i := Nat.lt_of_lt_of_le pos (returnTime_ge _ _ i)
  constructor
  · rintro ⟨u, hu, hx⟩
    by_cases early : u < T i
    · exact ⟨u, early, hx⟩
    · have eqn : u = T i := by omega
      have home : (W Parity.blank (T i)).cell = (0,0) :=
        (atOrigin_W_returnTime Parity.blank blank_blockAligned i).1
      subst eqn
      exact ⟨0, start, (show (fast 0).cell = (0,0) from rfl).trans
        (home.symm.trans ((fast_cell_eq (T i)).symm.trans hx))⟩
  · rintro ⟨u, hu, hx⟩
    exact ⟨u, Nat.le_of_lt hu, hx⟩

/-- [V4] At the start they differ at the origin. -/
theorem seen_at_start :
    Seen llrr (T 0) (0,0) ∧ visitedIter 0 Parity.blank emptyVisited (0,0) = false :=
  ⟨⟨0, Nat.zero_le _, rfl⟩, rfl⟩

#print axioms seen_iff_visited_succ
#print axioms visited_iff_before
#print axioms seen_at_return
#print axioms seen_at_start

end TurmiteLean.Highways.VisitedBridge
