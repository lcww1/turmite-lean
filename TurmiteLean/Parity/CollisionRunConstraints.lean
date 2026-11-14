import TurmiteLean.Parity.ChangeParityCount
import TurmiteLean.Parity.ReflectionReturns
import TurmiteLean.Parity.ReturnDataBridge
import TurmiteLean.Parity.VisitFluxHistory

/-!
# The run-wise collision-difference constraint at actual blank returns and the conditional exclusion (items 6, 7)

Items 6 and 7 of the m6-collision-constraints commission (`docs/m6_collision_constraints_instruction_verbatim.md`).
Prose notation: σ_r = `lapIter r blank`, V_r = `visitedIter r blank emptyVisited`, T_r =
`returnTime blank blank_blockAligned.finiteRotorSupport r`. Both absolute return indices are kept in every
statement; no walk is restarted at σ_r.

* `blankReturnChange r s` is δ(q) = `historyParity blank blank_blockAligned r q` +
  `historyParity blank blank_blockAligned s q`, the sum of the actual crossing parities at the two returns
  (`blankReturnChange_apply` unfolds it).
* `column_run_change_balance_of_returns`, `row_run_change_balance_of_returns` (helpers; any r and s, any δ — no
  ordering, no oddness, no admissibility): if V_s = V_r and σ_s = `changedField` σ_r δ, then on every maximal run
  of V_r the signed change sum of σ_r and δ is ≡ 0 modulo 4. Proof: the reviewed symbol run balance
  (`column_run_symbol_balance`, `row_run_symbol_balance`) at r and at s, the run transported along V_s = V_r, and
  the exact symbol difference of `ChangeSymbols.lean`.
* `collision_change_data` (item 6, the derived facts): for odd r, s with `BlankReturnDataEq r s`, the equality of
  the visited sets, of the full rotor fields and of the complete stored records (the reviewed
  `blankReturnDataEq_iff`), `AdmissibleChange` σ_r V_r δ and σ_s = `changedField` σ_r δ (the reviewed
  `blank_returns_classification`). No ordering of r and s is needed.
* `collision_column_run_constraint`, `collision_row_run_constraint` (the public collision corollary, in the
  reviewed collision interface r < s, odd r, odd s, `BlankReturnDataEq r s`): on every maximal run of V_r the
  signed change sum is ≡ 0 modulo 4, q_H = 0 and Q_H is even. The five derived facts are DERIVED inside the proof,
  never premises; the hypothesis r < s belongs to the interface and is not used.
  `collision_column_run_constraint_at_returns`, `collision_row_run_constraint_at_returns` restate them with the
  actual walker state at T_r through the reviewed `W_returnTime_visited` and `W_returnTime_symbols`.
* The conditional exclusion (item 7): `column_run_excludes_changed_return_of_sum`,
  `row_run_excludes_changed_return_of_sum` (signed sum ≢ 0 modulo 4, no admissibility needed) and
  `column_run_excludes_changed_return`, `row_run_excludes_changed_return` (q_H = 1, for an admissible δ): no
  return s has σ_s = `changedField` σ_r δ together with V_s = V_r. Neither return index needs to be odd and no
  ordering is assumed.

Scope. The exclusion concerns alternatives WITH THE SAME VISITED SET only: it says nothing about the changed field
occurring with a different visited set. No theorem here refutes `BlankReturnDataEq r s` from an arbitrary δ: the
only δ tied to s is `blankReturnChange r s`, through the field identity of `collision_change_data`. Not claimed:
that some admissible change at an actual return has q_H = 1; that a request, twin or collision exists; that every
nonzero admissible change violates the criterion; that every alternative satisfying the run constraints is
reachable; determination or non-determination on R. No lap visit is identified with a departure count.
-/

namespace TurmiteLean.Parity
open Classical

/-- **The label change of two blank returns**: the sum of the actual crossing parities at the returns r and s. -/
noncomputable def blankReturnChange (r s : Nat) : Labels :=
  fun q => historyParity blank blank_blockAligned r q + historyParity blank blank_blockAligned s q

/-- The label change of two blank returns, unfolded. -/
theorem blankReturnChange_apply : ∀ (r s : Nat) (q : LatticeHalfEdge), blankReturnChange r s q = historyParity blank blank_blockAligned r q + historyParity blank blank_blockAligned s q :=
  fun _ _ _ => rfl

/-- **Run balance of a changed return, along a column** (a helper; no ordering, oddness or admissibility): the
reviewed symbol run balance at BOTH returns r and s, the run transported along the actual visited-set equality,
and the exact symbol difference. -/
theorem column_run_change_balance_of_returns : ∀ (r s : Nat) (δ : Labels) (L : Nat) (j y₀ : Int), visitedIter s blank emptyVisited = visitedIter r blank emptyVisited → lapIter s blank = changedField (lapIter r blank) δ → MaximalColumnRun (visitedIter r blank emptyVisited) j y₀ L → alternatingSum L (fun a => changeContribution (lapIter r blank) δ (j, y₀ + (a : Int))) % 4 = 0 := by
  intro r s δ L j y₀ hV hf hrun
  have hr := column_run_symbol_balance r L j y₀ hrun
  have hruns : MaximalColumnRun (visitedIter s blank emptyVisited) j y₀ L := by
    rw [hV]
    exact hrun
  have hs := column_run_symbol_balance s L j y₀ hruns
  rw [hf] at hs
  have hd := column_changedField_sum_sub (lapIter r blank) δ L j y₀
  omega

/-- **Run balance of a changed return, along a row** (a helper; no ordering, oddness or admissibility): the reviewed
symbol run balance at BOTH returns r and s, the run transported along the actual visited-set equality, and the
exact symbol difference. -/
theorem row_run_change_balance_of_returns : ∀ (r s : Nat) (δ : Labels) (L : Nat) (x₀ y : Int), visitedIter s blank emptyVisited = visitedIter r blank emptyVisited → lapIter s blank = changedField (lapIter r blank) δ → MaximalRowRun (visitedIter r blank emptyVisited) x₀ y L → alternatingSum L (fun a => changeContribution (lapIter r blank) δ (x₀ + (a : Int), y)) % 4 = 0 := by
  intro r s δ L x₀ y hV hf hrun
  have hr := row_run_symbol_balance r L x₀ y hrun
  have hruns : MaximalRowRun (visitedIter s blank emptyVisited) x₀ y L := by
    rw [hV]
    exact hrun
  have hs := row_run_symbol_balance s L x₀ y hruns
  rw [hf] at hs
  have hd := row_changedField_sum_sub (lapIter r blank) δ L x₀ y
  omega

/-- **Item 6, the derived collision data**: for odd r and s with `BlankReturnDataEq r s`, the three equalities of
the relation (the reviewed `blankReturnDataEq_iff`), the admissibility of the label change and the field identity
(the reviewed `blank_returns_classification`). -/
theorem collision_change_data : ∀ (r s : Nat), r % 2 = 1 → s % 2 = 1 → BlankReturnDataEq r s → visitedIter r blank emptyVisited = visitedIter s blank emptyVisited ∧ (∀ x, rotorOf (lapIter s blank x) = rotorOf (lapIter r blank x)) ∧ stageRecord (lapIter r blank) (visitedIter r blank emptyVisited) = stageRecord (lapIter s blank) (visitedIter s blank emptyVisited) ∧ AdmissibleChange (lapIter r blank) (visitedIter r blank emptyVisited) (blankReturnChange r s) ∧ lapIter s blank = changedField (lapIter r blank) (blankReturnChange r s) := by
  intro r s hr hs h
  obtain ⟨hV, hrot, hrec⟩ := (blankReturnDataEq_iff r s).mp h
  have hc := blank_returns_classification r s hr hs hV hrot hrec
  exact ⟨hV, hrot, hrec, hc.1, hc.2.1⟩

/-- **Item 6, the public collision corollary along columns**: in the reviewed collision interface, every maximal
column run of V_r carries signed change sum ≡ 0 modulo 4, q_H = 0 and an even Q_H. The derived facts come from
`collision_change_data`; the hypothesis r < s is part of the interface and is not used. -/
theorem collision_column_run_constraint : ∀ (r s : Nat), r < s → r % 2 = 1 → s % 2 = 1 → BlankReturnDataEq r s → ∀ (L : Nat) (j y₀ : Int), MaximalColumnRun (visitedIter r blank emptyVisited) j y₀ L → alternatingSum L (fun a => changeContribution (lapIter r blank) (blankReturnChange r s) (j, y₀ + (a : Int))) % 4 = 0 ∧ columnChangeParity (lapIter r blank) (blankReturnChange r s) j y₀ L = 0 ∧ columnChangeCount (lapIter r blank) (blankReturnChange r s) j y₀ L % 2 = 0 := by
  intro r s _ hr hs h L j y₀ hrun
  obtain ⟨hV, _, _, hδ, hf⟩ := collision_change_data r s hr hs h
  have hsum := column_run_change_balance_of_returns r s (blankReturnChange r s) L j y₀ hV.symm hf hrun
  have hq := (column_run_change_sum_zero_iff (lapIter r blank) (visitedIter r blank emptyVisited)
    (blankReturnChange r s) L j y₀ hδ hrun).mp hsum
  exact ⟨hsum, hq, (columnChangeParity_eq_zero_iff (lapIter r blank) (blankReturnChange r s) j y₀ L).mp hq⟩

/-- **Item 6, the public collision corollary along rows**: in the reviewed collision interface, every maximal row
run of V_r carries signed change sum ≡ 0 modulo 4, q_H = 0 and an even Q_H. The derived facts come from
`collision_change_data`; the hypothesis r < s is part of the interface and is not used. -/
theorem collision_row_run_constraint : ∀ (r s : Nat), r < s → r % 2 = 1 → s % 2 = 1 → BlankReturnDataEq r s → ∀ (L : Nat) (x₀ y : Int), MaximalRowRun (visitedIter r blank emptyVisited) x₀ y L → alternatingSum L (fun a => changeContribution (lapIter r blank) (blankReturnChange r s) (x₀ + (a : Int), y)) % 4 = 0 ∧ rowChangeParity (lapIter r blank) (blankReturnChange r s) x₀ y L = 0 ∧ rowChangeCount (lapIter r blank) (blankReturnChange r s) x₀ y L % 2 = 0 := by
  intro r s _ hr hs h L x₀ y hrun
  obtain ⟨hV, _, _, hδ, hf⟩ := collision_change_data r s hr hs h
  have hsum := row_run_change_balance_of_returns r s (blankReturnChange r s) L x₀ y hV.symm hf hrun
  have hq := (row_run_change_sum_zero_iff (lapIter r blank) (visitedIter r blank emptyVisited)
    (blankReturnChange r s) L x₀ y hδ hrun).mp hsum
  exact ⟨hsum, hq, (rowChangeParity_eq_zero_iff (lapIter r blank) (blankReturnChange r s) x₀ y L).mp hq⟩

/-- **Item 6, the actual-walker restatement along columns**: the corollary with the visited set and the symbols of
the actual walker state at T_r of the original blank start. -/
theorem collision_column_run_constraint_at_returns : ∀ (r s : Nat), r < s → r % 2 = 1 → s % 2 = 1 → BlankReturnDataEq r s → ∀ (L : Nat) (j y₀ : Int), MaximalColumnRun (W blank (returnTime blank blank_blockAligned.finiteRotorSupport r)).visited j y₀ L → alternatingSum L (fun a => changeContribution (W blank (returnTime blank blank_blockAligned.finiteRotorSupport r)).symbols (blankReturnChange r s) (j, y₀ + (a : Int))) % 4 = 0 ∧ columnChangeParity (W blank (returnTime blank blank_blockAligned.finiteRotorSupport r)).symbols (blankReturnChange r s) j y₀ L = 0 ∧ columnChangeCount (W blank (returnTime blank blank_blockAligned.finiteRotorSupport r)).symbols (blankReturnChange r s) j y₀ L % 2 = 0 := by
  intro r s hrs hr hs h L j y₀
  rw [W_returnTime_visited blank blank_blockAligned r, W_returnTime_symbols blank blank_blockAligned r]
  exact collision_column_run_constraint r s hrs hr hs h L j y₀

/-- **Item 6, the actual-walker restatement along rows**: the corollary with the visited set and the symbols of the
actual walker state at T_r of the original blank start. -/
theorem collision_row_run_constraint_at_returns : ∀ (r s : Nat), r < s → r % 2 = 1 → s % 2 = 1 → BlankReturnDataEq r s → ∀ (L : Nat) (x₀ y : Int), MaximalRowRun (W blank (returnTime blank blank_blockAligned.finiteRotorSupport r)).visited x₀ y L → alternatingSum L (fun a => changeContribution (W blank (returnTime blank blank_blockAligned.finiteRotorSupport r)).symbols (blankReturnChange r s) (x₀ + (a : Int), y)) % 4 = 0 ∧ rowChangeParity (W blank (returnTime blank blank_blockAligned.finiteRotorSupport r)).symbols (blankReturnChange r s) x₀ y L = 0 ∧ rowChangeCount (W blank (returnTime blank blank_blockAligned.finiteRotorSupport r)).symbols (blankReturnChange r s) x₀ y L % 2 = 0 := by
  intro r s hrs hr hs h L x₀ y
  rw [W_returnTime_visited blank blank_blockAligned r, W_returnTime_symbols blank blank_blockAligned r]
  exact collision_row_run_constraint r s hrs hr hs h L x₀ y

/-- **Item 7, the signed-congruence failure form along a column**: if the signed change sum of σ_r and δ on a
maximal column run of V_r is not ≡ 0 modulo 4, no return s has the changed field together with the visited set
V_r (by contradiction with `column_run_change_balance_of_returns`; no admissibility, oddness or ordering). -/
theorem column_run_excludes_changed_return_of_sum : ∀ (r : Nat) (δ : Labels) (L : Nat) (j y₀ : Int), MaximalColumnRun (visitedIter r blank emptyVisited) j y₀ L → alternatingSum L (fun a => changeContribution (lapIter r blank) δ (j, y₀ + (a : Int))) % 4 ≠ 0 → ¬ ∃ s : Nat, lapIter s blank = changedField (lapIter r blank) δ ∧ visitedIter s blank emptyVisited = visitedIter r blank emptyVisited := by
  intro r δ L j y₀ hrun hne hex
  obtain ⟨s, hf, hV⟩ := hex
  exact hne (column_run_change_balance_of_returns r s δ L j y₀ hV hf hrun)

/-- **Item 7, the signed-congruence failure form along a row**: if the signed change sum of σ_r and δ on a maximal
row run of V_r is not ≡ 0 modulo 4, no return s has the changed field together with the visited set V_r. -/
theorem row_run_excludes_changed_return_of_sum : ∀ (r : Nat) (δ : Labels) (L : Nat) (x₀ y : Int), MaximalRowRun (visitedIter r blank emptyVisited) x₀ y L → alternatingSum L (fun a => changeContribution (lapIter r blank) δ (x₀ + (a : Int), y)) % 4 ≠ 0 → ¬ ∃ s : Nat, lapIter s blank = changedField (lapIter r blank) δ ∧ visitedIter s blank emptyVisited = visitedIter r blank emptyVisited := by
  intro r δ L x₀ y hrun hne hex
  obtain ⟨s, hf, hV⟩ := hex
  exact hne (row_run_change_balance_of_returns r s δ L x₀ y hV hf hrun)

/-- **Item 7, the conditional exclusion along a column**: for an admissible δ at the return r and a maximal column
run of V_r with q_H = 1, no return s has σ_s = `changedField` σ_r δ together with V_s = V_r (q_H = 1 makes the
signed sum ≡ 2 modulo 4). Only alternatives with the same visited set are excluded. -/
theorem column_run_excludes_changed_return : ∀ (r : Nat) (δ : Labels) (L : Nat) (j y₀ : Int), AdmissibleChange (lapIter r blank) (visitedIter r blank emptyVisited) δ → MaximalColumnRun (visitedIter r blank emptyVisited) j y₀ L → columnChangeParity (lapIter r blank) δ j y₀ L = 1 → ¬ ∃ s : Nat, lapIter s blank = changedField (lapIter r blank) δ ∧ visitedIter s blank emptyVisited = visitedIter r blank emptyVisited := by
  intro r δ L j y₀ hδ hrun hq
  have h2 := column_run_change_sum_of_parity_one (lapIter r blank) (visitedIter r blank emptyVisited) δ L j y₀
    hδ hrun hq
  exact column_run_excludes_changed_return_of_sum r δ L j y₀ hrun (by omega)

/-- **Item 7, the conditional exclusion along a row**: for an admissible δ at the return r and a maximal row run of
V_r with q_H = 1, no return s has σ_s = `changedField` σ_r δ together with V_s = V_r. Only alternatives with the
same visited set are excluded. -/
theorem row_run_excludes_changed_return : ∀ (r : Nat) (δ : Labels) (L : Nat) (x₀ y : Int), AdmissibleChange (lapIter r blank) (visitedIter r blank emptyVisited) δ → MaximalRowRun (visitedIter r blank emptyVisited) x₀ y L → rowChangeParity (lapIter r blank) δ x₀ y L = 1 → ¬ ∃ s : Nat, lapIter s blank = changedField (lapIter r blank) δ ∧ visitedIter s blank emptyVisited = visitedIter r blank emptyVisited := by
  intro r δ L x₀ y hδ hrun hq
  have h2 := row_run_change_sum_of_parity_one (lapIter r blank) (visitedIter r blank emptyVisited) δ L x₀ y
    hδ hrun hq
  exact row_run_excludes_changed_return_of_sum r δ L x₀ y hrun (by omega)

end TurmiteLean.Parity
