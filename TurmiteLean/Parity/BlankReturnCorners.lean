import TurmiteLean.Parity.CornerCells
import TurmiteLean.Parity.CornerVisits
import TurmiteLean.Parity.History

/-!
# Corner symbols at the blank returns

Item 4 of the m6-corner-avoidance commission (`docs/m6_corner_avoidance_instruction_verbatim.md`). Write T_k for
the existing return time `returnTime blank blank_blockAligned.finiteRotorSupport k` of the blank start and V_k for
`visitedIter k blank emptyVisited`.

* `blank_return_closedPose`: [0, T_k] is a closed-pose interval (`atOrigin_W_returnTime`; the start state is at
  the origin heading north by definition).
* `visitedIter_blank_iff_walkFootprint`: V_k is EXACTLY the footprint of the times 0, …, T_k − 1, through
  `W_returnTime_visited` and the exact visited-set theorem `W_visited_iff`. This separates visitedness from the
  pending arrival: a cell is in V_k because a step was taken AT it at a time m < T_k (a departure); the arrival of
  the head at the origin at time T_k is not a departure and contributes nothing.
* `no_corner_at_zero_return`: the zero return, through the impossibility of membership in its empty visited set
  (V_0 = `emptyVisited`).
* `blank_corner_footprint`: for a corner c of V_k, footprint membership of c and absence of its two adjacent
  neighbours from the footprint, DERIVED from the exact visited-set theorem; membership supplies an earlier
  departure from c, it is not assumed separately.
* `blank_start_symbol`, `blank_return_symbol_eq_increment`: the blank initial symbol 0, used explicitly; at every
  return the symbol of every cell is its prefix departure count reduced modulo 4 (`W_symbols_interval`).
* `blank_corner_departureCount`, `blank_corner_symbol`: for every k and every corner c of V_k,
  `departureCount blank 0 T_k c` is 1 or 2 and `lapIter k blank c` is 1 or 2 (the prescribed-corner visit lemma
  `corner_visit_count` on [0, T_k]). No oddness hypothesis and no case split on k: a corner of V_0 cannot exist.
* `corner_symbol_table`, `blank_corner_symbol_of_rotor`, `blank_corner_parity_of_rotor`: at such a corner the
  symbol is 1 when its rotor is left and 2 when its rotor is right; consequently its parity is 1 for left and 0
  for right.

These are semantic theorems about actual blank returns, not an implemented recovery interface and not an
integrated M7 anchor: no `Query`, no oracle, no `StoredArcState`, no anchor. Nothing is evaluated.
-/

namespace TurmiteLean.Parity

/-- **[0, T_k] is a closed-pose interval**: at time 0 and at the return time T_k the head is at the origin
heading north. -/
theorem blank_return_closedPose : ∀ (k : Nat), (W blank 0).cell = (W blank (returnTime blank blank_blockAligned.finiteRotorSupport k)).cell ∧
    (W blank 0).heading = (W blank (returnTime blank blank_blockAligned.finiteRotorSupport k)).heading := by
  intro k
  obtain ⟨hc, hh⟩ := atOrigin_W_returnTime blank blank_blockAligned k
  exact ⟨hc.symm, hh.symm⟩

/-- **The visited set at a blank return is exactly the footprint of [0, T_k)**: a cell is visited at T_k exactly
when a step was taken at it at a time m < T_k (the exact visited-set theorem); the pending arrival at T_k does
not count. -/
theorem visitedIter_blank_iff_walkFootprint : ∀ (k : Nat) (x : Cell), visitedIter k blank emptyVisited x = true ↔
    x ∈ walkFootprint blank 0 (returnTime blank blank_blockAligned.finiteRotorSupport k) := by
  intro k x
  rw [← W_returnTime_visited blank blank_blockAligned k, W_visited_iff blank _ x, mem_walkFootprint blank 0 _ x]
  constructor
  · rintro ⟨m, hm, he⟩
    refine ⟨m, by omega, ?_⟩
    rw [Nat.zero_add]
    exact he
  · rintro ⟨m, hm, he⟩
    refine ⟨m, by omega, ?_⟩
    rw [Nat.zero_add] at he
    exact he

/-- **The zero return has no corner**: its visited set is empty, so no cell is a member of it. -/
theorem no_corner_at_zero_return : ∀ (c : Cell), ¬ IsCornerCell (visitedIter 0 blank emptyVisited) c := by
  intro _ h
  exact Bool.false_ne_true (show false = true from h.1)

/-- **Footprint membership and neighbour absence, derived**: a corner c of V_k is in the footprint of [0, T_k)
(an earlier departure from c exists) and two adjacent neighbours of c are not. -/
theorem blank_corner_footprint : ∀ (k : Nat) (c : Cell), IsCornerCell (visitedIter k blank emptyVisited) c →
    c ∈ walkFootprint blank 0 (returnTime blank blank_blockAligned.finiteRotorSupport k) ∧
    ∃ s t : Side, s ≠ t ∧ s ≠ t.opposite ∧
      neighbour c s ∉ walkFootprint blank 0 (returnTime blank blank_blockAligned.finiteRotorSupport k) ∧
      neighbour c t ∉ walkFootprint blank 0 (returnTime blank blank_blockAligned.finiteRotorSupport k) := by
  intro k c h
  obtain ⟨hc, s, t, hst, hso, hs, ht⟩ := h
  refine ⟨(visitedIter_blank_iff_walkFootprint k c).mp hc, s, t, hst, hso, ?_, ?_⟩
  · intro hm
    have hv := (visitedIter_blank_iff_walkFootprint k (neighbour c s)).mpr hm
    rw [hs] at hv
    exact Bool.false_ne_true hv
  · intro hm
    have hv := (visitedIter_blank_iff_walkFootprint k (neighbour c t)).mpr hm
    rw [ht] at hv
    exact Bool.false_ne_true hv

/-- **The blank initial symbol**: every cell carries the symbol 0 at time 0. -/
theorem blank_start_symbol : ∀ (x : Cell), (W blank 0).symbols x = 0 :=
  fun _ => rfl

/-- **Blankness identifies the symbol at a return with the prefix departure count modulo 4**, for every cell. -/
theorem blank_return_symbol_eq_increment : ∀ (k : Nat) (x : Cell), lapIter k blank x =
    increment (departureCount blank 0 (returnTime blank blank_blockAligned.finiteRotorSupport k) x) := by
  intro k x
  have hz : ∀ s : Symbol, (0 : Symbol) + s = s := by decide
  have v := W_symbols_interval blank 0 (returnTime blank blank_blockAligned.finiteRotorSupport k) x
  change (W blank (0 + returnTime blank blank_blockAligned.finiteRotorSupport k)).symbols x =
      (W blank 0).symbols x +
        increment (departureCount blank 0 (returnTime blank blank_blockAligned.finiteRotorSupport k) x) at v
  rw [Nat.zero_add, W_returnTime_symbols blank blank_blockAligned k, blank_start_symbol x, hz] at v
  exact v

/-- **The departure count of a corner of V_k is 1 or 2**, for every k: the prescribed-corner visit lemma on the
closed-pose interval [0, T_k], with membership and absence derived from the exact visited-set theorem. -/
theorem blank_corner_departureCount : ∀ (k : Nat) (c : Cell), IsCornerCell (visitedIter k blank emptyVisited) c →
    departureCount blank 0 (returnTime blank blank_blockAligned.finiteRotorSupport k) c = 1 ∨
    departureCount blank 0 (returnTime blank blank_blockAligned.finiteRotorSupport k) c = 2 := by
  intro k c h
  obtain ⟨hmem, s, t, hst, hso, hs, ht⟩ := blank_corner_footprint k c h
  obtain ⟨hcell, hhead⟩ := blank_return_closedPose k
  exact corner_visit_count blank 0 (returnTime blank blank_blockAligned.finiteRotorSupport k) hcell hhead c s t
    hst hso hmem hs ht

/-- **The symbol of a corner of V_k is 1 or 2**, for every k. -/
theorem blank_corner_symbol : ∀ (k : Nat) (c : Cell), IsCornerCell (visitedIter k blank emptyVisited) c →
    lapIter k blank c = 1 ∨ lapIter k blank c = 2 := by
  intro k c h
  have h2 : (increment 2 : Symbol) = 2 := by decide
  have e := blank_return_symbol_eq_increment k c
  rcases blank_corner_departureCount k c h with h1 | h1
  · rw [h1, increment_one] at e
    exact Or.inl e
  · rw [h1, h2] at e
    exact Or.inr e

/-- **The finite table** (checked by `decide`): a symbol that is 1 or 2 is 1, of parity 1, when its rotor is left,
and 2, of parity 0, when its rotor is right. -/
theorem corner_symbol_table : ∀ (s : Symbol), s = 1 ∨ s = 2 →
    (rotorOf s = Rotor.left → s = 1 ∧ parity s = 1) ∧
    (rotorOf s = Rotor.right → s = 2 ∧ parity s = 0) := by
  decide

/-- **The symbol of a corner of V_k by its rotor**: 1 when the rotor is left, 2 when it is right. -/
theorem blank_corner_symbol_of_rotor : ∀ (k : Nat) (c : Cell), IsCornerCell (visitedIter k blank emptyVisited) c →
    (rotorOf (lapIter k blank c) = Rotor.left → lapIter k blank c = 1) ∧
    (rotorOf (lapIter k blank c) = Rotor.right → lapIter k blank c = 2) := by
  intro k c h
  have T := corner_symbol_table (lapIter k blank c) (blank_corner_symbol k c h)
  exact ⟨fun hl => (T.1 hl).1, fun hr => (T.2 hr).1⟩

/-- **The parity of a corner of V_k by its rotor**: 1 when the rotor is left, 0 when it is right. -/
theorem blank_corner_parity_of_rotor : ∀ (k : Nat) (c : Cell), IsCornerCell (visitedIter k blank emptyVisited) c →
    (rotorOf (lapIter k blank c) = Rotor.left → parity (lapIter k blank c) = 1) ∧
    (rotorOf (lapIter k blank c) = Rotor.right → parity (lapIter k blank c) = 0) := by
  intro k c h
  have T := corner_symbol_table (lapIter k blank c) (blank_corner_symbol k c h)
  exact ⟨fun hl => (T.1 hl).2, fun hr => (T.2 hr).2⟩

end TurmiteLean.Parity
