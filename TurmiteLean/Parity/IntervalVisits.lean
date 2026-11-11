import TurmiteLean.Parity.Returns

/-!
# Interval visit counts on the actual walk (VISITS)

Item 2 of the m6-return-separation commission (`docs/m6_return_separation_instruction_verbatim.md`): the symbol
of a cell after an interval of the actual walk `W σ₀` (`Returns.lean`), derived from the genuine step rule
`step` (`Walker.lean`) and nothing else, for an ARBITRARY start field `σ₀` — no block-alignment, finiteness or
visited-set hypothesis.

Convention. A step taken AT the cell `c` (the head is at `c` at time t and has moved on at time t + 1) is a
DEPARTURE from `c`; `step` adds 1 modulo 4 to the symbol of the cell being left and to no other symbol.
`departureCount σ₀ a n c` counts the departures from `c` at the times a, a + 1, …, a + n − 1, that is
`(List.range n).countP (fun k => decide ((W σ₀ (a + k)).cell = c))`; the arrival at time a + n is NOT counted
(its own departure lies outside the interval).

* `W_symbols_interval` (VISITS, the commissioned statement, verbatim from Appendix B of
  `docs/m6_actual_return_collisions_report.md`): the symbol of `c` at time a + n is its symbol at time a plus
  the number of departures from `c` in between, reduced modulo 4 by `increment`. Induction on n through the
  definitional one-step identity of `step`, `increment_succ` and `symbol_add_assoc` (`Realisation.lean`).
* `W_symbols_of_no_departure`: unchanged symbols between successive visits — with no departure from `c` in
  the interval, the symbol of `c` is unchanged.
* `departureCount_succ_of_eq`, `departureCount_succ_of_ne` (the count rises by exactly one at a departure and
  is constant otherwise), `departureCount_pos` and the intermediate-value lemma `exists_departure_with_count`
  (every count below the total is the number of earlier departures at some departure time).

Nothing here evaluates the walk: every statement quantifies over the start field and the times.
-/

namespace TurmiteLean.Parity

/-- The number of departures from `c` at the times `a, …, a + n − 1` of the actual walk from `σ₀` (a step
taken AT `c`; the arrival at time `a + n` is not counted). -/
def departureCount (σ₀ : SymbolField) (a n : Nat) (c : Cell) : Nat :=
  (List.range n).countP (fun k => decide ((W σ₀ (a + k)).cell = c))

/-- One more index of `List.range`: the count gains the indicator of the new index. -/
theorem countP_range_succ (p : Nat → Bool) (n : Nat) :
    (List.range (n + 1)).countP p = (List.range n).countP p + (if p n = true then 1 else 0) := by
  rw [List.range_succ, List.countP_append, List.countP_cons, List.countP_nil, Nat.zero_add]

/-- No departure in an empty interval. -/
theorem departureCount_zero (σ₀ : SymbolField) (a : Nat) (c : Cell) : departureCount σ₀ a 0 c = 0 := rfl

/-- A departure from `c` at time `a + n` raises the count by one. -/
theorem departureCount_succ_of_eq (σ₀ : SymbolField) (a n : Nat) (c : Cell)
    (h : (W σ₀ (a + n)).cell = c) : departureCount σ₀ a (n + 1) c = departureCount σ₀ a n c + 1 := by
  have e := countP_range_succ (fun k => decide ((W σ₀ (a + k)).cell = c)) n
  have hp : decide ((W σ₀ (a + n)).cell = c) = true := decide_eq_true h
  rw [ite_eq_left hp] at e
  exact e

/-- A step taken elsewhere at time `a + n` leaves the count unchanged. -/
theorem departureCount_succ_of_ne (σ₀ : SymbolField) (a n : Nat) (c : Cell)
    (h : (W σ₀ (a + n)).cell ≠ c) : departureCount σ₀ a (n + 1) c = departureCount σ₀ a n c := by
  have e := countP_range_succ (fun k => decide ((W σ₀ (a + k)).cell = c)) n
  have hp : ¬ (decide ((W σ₀ (a + n)).cell = c) = true) := fun hc => h (of_decide_eq_true hc)
  rw [ite_eq_right hp, Nat.add_zero] at e
  exact e

/-- A departure at some time `a + k`, `k < n`, makes the count positive. -/
theorem departureCount_pos (σ₀ : SymbolField) (a n : Nat) (c : Cell) (k : Nat) (hk : k < n)
    (hc : (W σ₀ (a + k)).cell = c) : 0 < departureCount σ₀ a n c := by
  induction n with
  | zero => exact absurd hk (Nat.not_lt_zero k)
  | succ n ih =>
    by_cases h : (W σ₀ (a + n)).cell = c
    · rw [departureCount_succ_of_eq σ₀ a n c h]
      exact Nat.succ_pos _
    · rw [departureCount_succ_of_ne σ₀ a n c h]
      rcases Nat.lt_or_ge k n with hkn | hkn
      · exact ih hkn
      · have hkn' : k = n := by omega
        rw [hkn'] at hc
        exact absurd hc h

/-- The intermediate-value property of the count: for every `j` below the number of departures from `c` at
times `a, …, a + n − 1` there is a departure time `a + k`, `k < n`, with exactly `j` earlier departures. -/
theorem exists_departure_with_count : ∀ (σ₀ : SymbolField) (a : Nat) (c : Cell) (n j : Nat),
    j < departureCount σ₀ a n c →
      ∃ k, k < n ∧ (W σ₀ (a + k)).cell = c ∧ departureCount σ₀ a k c = j := by
  intro σ₀ a c n
  induction n with
  | zero =>
    intro j hj
    rw [departureCount_zero] at hj
    exact absurd hj (Nat.not_lt_zero j)
  | succ n ih =>
    intro j hj
    by_cases h : (W σ₀ (a + n)).cell = c
    · rw [departureCount_succ_of_eq σ₀ a n c h] at hj
      rcases Nat.lt_or_ge j (departureCount σ₀ a n c) with hlt | hge
      · obtain ⟨k, hk, hck, hd⟩ := ih j hlt
        exact ⟨k, by omega, hck, hd⟩
      · exact ⟨n, by omega, h, by omega⟩
    · rw [departureCount_succ_of_ne σ₀ a n c h] at hj
      obtain ⟨k, hk, hck, hd⟩ := ih j hj
      exact ⟨k, by omega, hck, hd⟩

/-- **VISITS.** The symbol of `c` at time `a + n` of the actual walk is its symbol at time `a` plus the number
of departures from `c` at the times `a, …, a + n − 1` (the closing arrival excluded), modulo 4. Any start field;
derived from the actual step rule. -/
theorem W_symbols_interval : ∀ (σ₀ : SymbolField) (a n : Nat) (c : Cell),
    (W σ₀ (a + n)).symbols c =
      (W σ₀ a).symbols c +
        increment ((List.range n).countP
          (fun k => decide ((W σ₀ (a + k)).cell = c))) := by
  intro σ₀ a n c
  induction n with
  | zero => exact (add_increment_zero ((W σ₀ a).symbols c)).symm
  | succ n ih =>
    change (W σ₀ (a + n)).symbols c = (W σ₀ a).symbols c + increment (departureCount σ₀ a n c) at ih
    show (if c = (W σ₀ (a + n)).cell then (W σ₀ (a + n)).symbols c + 1 else (W σ₀ (a + n)).symbols c) =
      (W σ₀ a).symbols c + increment (departureCount σ₀ a (n + 1) c)
    by_cases h : (W σ₀ (a + n)).cell = c
    · rw [ite_eq_left h.symm, departureCount_succ_of_eq σ₀ a n c h, increment_succ, ih, symbol_add_assoc]
    · rw [ite_eq_right (fun e => h e.symm), departureCount_succ_of_ne σ₀ a n c h, ih]

/-- Unchanged symbols between successive visits: with no departure from `c` at the times `a, …, a + n − 1`,
the symbol of `c` at time `a + n` is its symbol at time `a`. -/
theorem W_symbols_of_no_departure (σ₀ : SymbolField) (a n : Nat) (c : Cell)
    (h : ∀ k, k < n → (W σ₀ (a + k)).cell ≠ c) : (W σ₀ (a + n)).symbols c = (W σ₀ a).symbols c := by
  have hz : departureCount σ₀ a n c = 0 := by
    rcases Nat.eq_zero_or_pos (departureCount σ₀ a n c) with h0 | hpos
    · exact h0
    · obtain ⟨k, hk, hc, -⟩ := exists_departure_with_count σ₀ a c n 0 hpos
      exact absurd hc (h k hk)
  have v := W_symbols_interval σ₀ a n c
  change (W σ₀ (a + n)).symbols c = (W σ₀ a).symbols c + increment (departureCount σ₀ a n c) at v
  rw [hz, add_increment_zero] at v
  exact v

end TurmiteLean.Parity
