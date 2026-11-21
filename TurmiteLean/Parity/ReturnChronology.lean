import TurmiteLean.Parity.NonRepetition
import TurmiteLean.Parity.BoundedReturns
import TurmiteLean.Parity.Returns

/-!
# The chronological obstruction between two returns with equal rotor fields

The general part of the reachability-exclusion milestone (the commission's fourth section, recorded verbatim in
this milestone's instruction record under `docs/`). For an arbitrary block-aligned start σ₀ and return indices
i < j, the stage fields `lapIter i σ₀` and `lapIter j σ₀` are the actual symbols at the return times
(`W_returnTime_symbols`); these times are in the order of the indices (`returnTime_lt_of_lt`); both return states
are at the origin heading north (`atOrigin_W_returnTime`).
If the two rotor fields agree, the reviewed `extremal_single_visit` at the two return times gives a cell that is
even at the earlier return and one higher at the later one.

* `returns_even_cell_raised`: that cell, with the later symbol equal to the earlier symbol plus one;
* `returns_changed_even_cell`: some cell changes between the two returns and was even at the earlier one;
* `not_later_return_of_changed_odd`: hence a field τ with the rotor field of the base return, all of whose cells
  that differ from the base field are odd there, is the field of no later return of the same history.

The first two take the block alignment of the start, the order of the indices and the equal rotor fields; the third
takes the block alignment, a field τ with the rotor field of return i whose changed cells are odd there, and i < j.
The time order, the common head cell and heading and the field identities are derived from the reviewed return-time
theorems. No oddness of an index and no reflection, visited-set, admissibility or certificate hypothesis enters.
-/

namespace TurmiteLean.Parity
open Classical

/-- A symbol is never its own successor modulo four (a closed four-case table over the variable symbol). -/
theorem symbol_add_one_ne_self : ∀ a : Symbol, a + 1 ≠ a := by
  decide

/-- A parity is not both 0 and 1 (a closed two-case table over the variable parity). -/
theorem parity_not_zero_and_one : ∀ p : Parity, p = 0 → p = 1 → False := by
  decide

/-- **The extremal cell between two returns with equal rotor fields.** For a block-aligned start σ₀ and return
indices i < j whose stage fields have equal rotor fields, some cell is even at return i and one higher at return j.
The reviewed `extremal_single_visit` is applied at the two return times: their order is `returnTime_lt_of_lt`,
their common head cell and heading come from `atOrigin_W_returnTime` at both indices, and the actual symbols at the
two times are the stage fields by `W_returnTime_symbols`. -/
theorem returns_even_cell_raised : ∀ (σ₀ : SymbolField), BlockAligned σ₀ → ∀ (i j : Nat), i < j → (∀ x, rotorOf (lapIter j σ₀ x) = rotorOf (lapIter i σ₀ x)) → ∃ x : Cell, lapIter j σ₀ x = lapIter i σ₀ x + 1 ∧ parity (lapIter i σ₀ x) = 0 := by
  intro σ₀ hb i j hij hrot
  have hab : returnTime σ₀ hb.finiteRotorSupport i < returnTime σ₀ hb.finiteRotorSupport j :=
    returnTime_lt_of_lt σ₀ hb.finiteRotorSupport hij
  have hcell : (W σ₀ (returnTime σ₀ hb.finiteRotorSupport i)).cell =
      (W σ₀ (returnTime σ₀ hb.finiteRotorSupport j)).cell :=
    (atOrigin_W_returnTime σ₀ hb i).1.trans (atOrigin_W_returnTime σ₀ hb j).1.symm
  have hhead : (W σ₀ (returnTime σ₀ hb.finiteRotorSupport i)).heading =
      (W σ₀ (returnTime σ₀ hb.finiteRotorSupport j)).heading :=
    (atOrigin_W_returnTime σ₀ hb i).2.trans (atOrigin_W_returnTime σ₀ hb j).2.symm
  have hrotW : ∀ x, rotorOf ((W σ₀ (returnTime σ₀ hb.finiteRotorSupport j)).symbols x) =
      rotorOf ((W σ₀ (returnTime σ₀ hb.finiteRotorSupport i)).symbols x) := by
    rewrite [W_returnTime_symbols σ₀ hb j, W_returnTime_symbols σ₀ hb i]
    exact hrot
  obtain ⟨c, hc, hpar, _⟩ := extremal_single_visit σ₀ _ _ hab hcell hhead hrotW
  rewrite [W_returnTime_symbols σ₀ hb j, W_returnTime_symbols σ₀ hb i] at hc
  rewrite [W_returnTime_symbols σ₀ hb i] at hpar
  exact ⟨c, hc, hpar⟩

/-- **The general chronological obstruction.** For a block-aligned start σ₀ and return indices i < j whose stage
fields have equal rotor fields, some cell changes between the two returns and was even at return i (from
`returns_even_cell_raised`: a symbol is never its own successor). -/
theorem returns_changed_even_cell : ∀ (σ₀ : SymbolField), BlockAligned σ₀ → ∀ (i j : Nat), i < j → (∀ x, rotorOf (lapIter j σ₀ x) = rotorOf (lapIter i σ₀ x)) → ∃ x : Cell, lapIter j σ₀ x ≠ lapIter i σ₀ x ∧ parity (lapIter i σ₀ x) = 0 := by
  intro σ₀ hb i j hij hrot
  obtain ⟨x, hx, hpar⟩ := returns_even_cell_raised σ₀ hb i j hij hrot
  exact ⟨x, fun h => symbol_add_one_ne_self (lapIter i σ₀ x) (hx.symm.trans h), hpar⟩

/-- **The general corollary.** A field τ with the rotor field of return i of a block-aligned start, all of whose
cells that differ from the stage field there are odd in it, is the field of no later return j > i of the same
history: a later return with field τ would have equal rotor fields, so `returns_changed_even_cell` would give a
changed cell that is even at return i. -/
theorem not_later_return_of_changed_odd : ∀ (σ₀ : SymbolField), BlockAligned σ₀ → ∀ (i : Nat) (τ : SymbolField), (∀ x, rotorOf (τ x) = rotorOf (lapIter i σ₀ x)) → (∀ x, τ x ≠ lapIter i σ₀ x → parity (lapIter i σ₀ x) = 1) → ∀ j : Nat, i < j → lapIter j σ₀ ≠ τ := by
  intro σ₀ hb i τ hrot hodd j hij heq
  have hrotj : ∀ x, rotorOf (lapIter j σ₀ x) = rotorOf (lapIter i σ₀ x) := by
    rewrite [heq]
    exact hrot
  obtain ⟨x, hne, hpar⟩ := returns_changed_even_cell σ₀ hb i j hij hrotj
  have hne' : τ x ≠ lapIter i σ₀ x := by
    rewrite [← heq]
    exact hne
  exact parity_not_zero_and_one (parity (lapIter i σ₀ x)) hpar (hodd x hne')

end TurmiteLean.Parity
