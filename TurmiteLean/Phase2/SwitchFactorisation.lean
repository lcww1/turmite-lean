import TurmiteLean.Phase2.CurrentPermutation

namespace TurmiteLean.Phase2
open SegmentExtraction SequentialRepairing

/-- Disjoint cell supports, checked on ports before transporting interval labels. -/
theorem cell_opposite_commute (F : ExchangedCells) (x y : F.CellIn) (p : F.Port) :
    cellOpposite F x (cellOpposite F y p) = cellOpposite F y (cellOpposite F x p) := by
  by_cases he : x.val = y.val
  · have hs : x = y := Subtype.ext he
    subst y; rfl
  obtain ⟨c,a⟩ := p
  by_cases hx : c.val = x.val <;> by_cases hy : c.val = y.val <;>
    simp [cellOpposite, oppositePort, hx, hy, he, Ne.symm he]
  all_goals rfl

theorem cell_entry_switch_commute (F : ExchangedCells) (x y : F.CellIn) (p : EntryPort F) :
    cellEntryMap F x (cellEntryMap F y p) = cellEntryMap F y (cellEntryMap F x p) :=
  Subtype.ext (cell_opposite_commute F x y p.val)

theorem cell_exit_switch_commute (F : ExchangedCells) (x y : F.CellIn) (p : ExitPort F) :
    cellExitMap F x (cellExitMap F y p) = cellExitMap F y (cellExitMap F x p) :=
  Subtype.ext (cell_opposite_commute F x y p.val)

theorem interval_end_switch_commute (T : Configuration) (F : ExchangedCells) (h : Terminates T F)
    (x y : F.CellIn) (I : Interval T F h) :
    intervalEndSwitch T F h x (intervalEndSwitch T F h y I) =
      intervalEndSwitch T F h y (intervalEndSwitch T F h x I) := by
  apply bijection_injective (intervalEntryBijection T F h)
  change intervalEnd T F h (intervalEndSwitch T F h x (intervalEndSwitch T F h y I)) =
    intervalEnd T F h (intervalEndSwitch T F h y (intervalEndSwitch T F h x I))
  rw [interval_end_switch_end, interval_end_switch_end, interval_end_switch_end, interval_end_switch_end]
  exact cell_entry_switch_commute F x y _

theorem interval_start_switch_commute (T : Configuration) (F : ExchangedCells) (h : Terminates T F)
    (x y : F.CellIn) (I : Interval T F h) :
    intervalStartSwitch T F h x (intervalStartSwitch T F h y I) =
      intervalStartSwitch T F h y (intervalStartSwitch T F h x I) := by
  apply bijection_injective (intervalStartBijection T F h)
  change intervalStart T F h (intervalStartSwitch T F h x (intervalStartSwitch T F h y I)) =
    intervalStart T F h (intervalStartSwitch T F h y (intervalStartSwitch T F h x I))
  rw [interval_start_switch_start, interval_start_switch_start, interval_start_switch_start, interval_start_switch_start]
  exact cell_exit_switch_commute F x y _

theorem end_supports_disjoint (T : Configuration) (F : ExchangedCells) (h : Terminates T F)
    (x y : F.CellIn) (distinct : x.val ≠ y.val) (I : Interval T F h)
    (moved : intervalEndSwitch T F h x I ≠ I) : intervalEndSwitch T F h y I = I := by
  apply Classical.byContradiction
  intro hn
  exact distinct (((interval_end_switch_support T F h x I).mp moved).symm.trans
    ((interval_end_switch_support T F h y I).mp hn))

theorem start_supports_disjoint (T : Configuration) (F : ExchangedCells) (h : Terminates T F)
    (x y : F.CellIn) (distinct : x.val ≠ y.val) (I : Interval T F h)
    (moved : intervalStartSwitch T F h x I ≠ I) : intervalStartSwitch T F h y I = I := by
  apply Classical.byContradiction
  intro hn
  exact distinct (((interval_start_switch_support T F h x I).mp moved).symm.trans
    ((interval_start_switch_support T F h y I).mp hn))

/-- Extension by identity merely permits products over existing Cell lists.
Every cell of an Order lies in F, so its factor is the physical interval switch. -/
noncomputable def endSwitchAt (T : Configuration) (F : ExchangedCells) (h : Terminates T F)
    (x : Cell) (I : Interval T F h) : Interval T F h :=
  if hx : F.Contains x then intervalEndSwitch T F h ⟨x,hx⟩ I else I

noncomputable def startSwitchAt (T : Configuration) (F : ExchangedCells) (h : Terminates T F)
    (x : Cell) (I : Interval T F h) : Interval T F h :=
  if hx : F.Contains x then intervalStartSwitch T F h ⟨x,hx⟩ I else I

theorem end_switch_at_commute (T : Configuration) (F : ExchangedCells) (h : Terminates T F)
    (x y : Cell) (I : Interval T F h) :
    endSwitchAt T F h x (endSwitchAt T F h y I) = endSwitchAt T F h y (endSwitchAt T F h x I) := by
  by_cases hx : F.Contains x <;> by_cases hy : F.Contains y <;>
    simp only [endSwitchAt, hx, hy, ↓reduceDIte]
  exact interval_end_switch_commute T F h _ _ I

theorem start_switch_at_commute (T : Configuration) (F : ExchangedCells) (h : Terminates T F)
    (x y : Cell) (I : Interval T F h) :
    startSwitchAt T F h x (startSwitchAt T F h y I) = startSwitchAt T F h y (startSwitchAt T F h x I) := by
  by_cases hx : F.Contains x <;> by_cases hy : F.Contains y <;>
    simp only [startSwitchAt, hx, hy, ↓reduceDIte]
  exact interval_start_switch_commute T F h _ _ I

/-- Chronological factors multiply on the right: x1(x2(...(xn I))). -/
noncomputable def endSwitchProduct (T : Configuration) (F : ExchangedCells) (h : Terminates T F) :
    List Cell → Interval T F h → Interval T F h
  | [], I => I
  | x :: xs, I => endSwitchAt T F h x (endSwitchProduct T F h xs I)

/-- Reverse chronological left product: xn(...(x2(x1 I))). -/
noncomputable def startSwitchProduct (T : Configuration) (F : ExchangedCells) (h : Terminates T F) :
    List Cell → Interval T F h → Interval T F h
  | [], I => I
  | x :: xs, I => startSwitchProduct T F h xs (startSwitchAt T F h x I)

theorem end_product_append (T : Configuration) (F : ExchangedCells) (h : Terminates T F)
    (xs ys : List Cell) (I : Interval T F h) :
    endSwitchProduct T F h (xs ++ ys) I = endSwitchProduct T F h xs (endSwitchProduct T F h ys I) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact congrArg (endSwitchAt T F h x) ih

theorem start_product_append (T : Configuration) (F : ExchangedCells) (h : Terminates T F)
    (xs ys : List Cell) (I : Interval T F h) :
    startSwitchProduct T F h (xs ++ ys) I = startSwitchProduct T F h ys (startSwitchProduct T F h xs I) := by
  induction xs generalizing I with
  | nil => rfl
  | cons x xs ih => exact ih (startSwitchAt T F h x I)

/-- Algebraic invariance of the explicitly defined product under list permutation. -/
theorem end_product_perm (T : Configuration) (F : ExchangedCells) (h : Terminates T F)
    {xs ys : List Cell} (hp : xs.Perm ys) (I : Interval T F h) :
    endSwitchProduct T F h xs I = endSwitchProduct T F h ys I := by
  induction hp generalizing I with
  | nil => rfl
  | cons x hp ih => exact congrArg (endSwitchAt T F h x) (ih I)
  | swap x y xs => exact end_switch_at_commute T F h y x _
  | trans hp hq ih iq => exact (ih I).trans (iq I)

theorem start_product_perm (T : Configuration) (F : ExchangedCells) (h : Terminates T F)
    {xs ys : List Cell} (hp : xs.Perm ys) (I : Interval T F h) :
    startSwitchProduct T F h xs I = startSwitchProduct T F h ys I := by
  induction hp generalizing I with
  | nil => rfl
  | cons x hp ih => exact ih (startSwitchAt T F h x I)
  | swap x y xs => exact congrArg (startSwitchProduct T F h xs) (start_switch_at_commute T F h x y I)
  | trans hp hq ih iq => exact (ih I).trans (iq I)

theorem order_cells_perm (F : ExchangedCells) (a b : Order F) : a.cells.Perm b.cells :=
  (List.perm_ext_iff_of_nodup a.nodup b.nodup).mpr (fun c => (a.covers c).trans (b.covers c).symm)

theorem order_products_independent (T : Configuration) (F : ExchangedCells) (h : Terminates T F)
    (a b : Order F) (I : Interval T F h) :
    endSwitchProduct T F h a.cells I = endSwitchProduct T F h b.cells I ∧
    startSwitchProduct T F h a.cells I = startSwitchProduct T F h b.cells I :=
  ⟨end_product_perm T F h (order_cells_perm F a b) I,
    start_product_perm T F h (order_cells_perm F a b) I⟩

set_option maxHeartbeats 2000000 in
theorem current_permutation_prefix_factorisation (T : Configuration) (F : ExchangedCells) (h : Terminates T F)
    (U : Configuration)
    (order : Order F) (k : Nat) (I : Interval T F h) :
    currentSuccessor T F h (stage U order k) I =
      currentSuccessor T F h U (endSwitchProduct T F h (order.cells.take k) I) ∧
    currentSuccessor T F h (stage U order k) I =
      startSwitchProduct T F h (order.cells.take k) (currentSuccessor T F h U I) := by
  induction k generalizing I with
  | zero => simp [stage_zero, endSwitchProduct, startSwitchProduct]
  | succ k ih =>
    by_cases hk : k < order.cells.length
    · let i : Fin order.cells.length := ⟨k,hk⟩
      have hx : F.Contains order.cells[k] := stage_next_in_F order i
      have ht := List.take_succ_eq_append_getElem hk
      constructor
      · calc
          currentSuccessor T F h (stage U order (k+1)) I =
              currentSuccessor T F h (stage U order k) (endSwitchAt T F h order.cells[k] I) := by
                rw [stage_step U order i]
                simp only [endSwitchAt, hx, ↓reduceDIte]
                exact current_switch_right T F h _ ⟨order.cells[k],hx⟩ I
          _ = currentSuccessor T F h U
              (endSwitchProduct T F h (order.cells.take k) (endSwitchAt T F h order.cells[k] I)) := (ih _).1
          _ = currentSuccessor T F h U (endSwitchProduct T F h (order.cells.take (k+1)) I) := by
                rw [ht, end_product_append]; rfl
      · calc
          currentSuccessor T F h (stage U order (k+1)) I =
              startSwitchAt T F h order.cells[k] (currentSuccessor T F h (stage U order k) I) := by
                rw [stage_step U order i]
                simp only [startSwitchAt, hx, ↓reduceDIte]
                exact current_switch_left T F h _ ⟨order.cells[k],hx⟩ I
          _ = startSwitchAt T F h order.cells[k]
              (startSwitchProduct T F h (order.cells.take k) (currentSuccessor T F h U I)) := congrArg _ (ih I).2
          _ = startSwitchProduct T F h (order.cells.take (k+1)) (currentSuccessor T F h U I) := by
                rw [ht, start_product_append]; rfl
    · have hk' : order.cells.length ≤ k := by omega
      have hs : stage U order (k+1) = stage U order k := by
        simp [stage, List.take_of_length_le hk', List.take_of_length_le (by omega : order.cells.length ≤ k+1)]
      simpa [hs, List.take_of_length_le hk', List.take_of_length_le (by omega : order.cells.length ≤ k+1)] using ih I

theorem stage_permutation_factorisation (T : Configuration) (F : ExchangedCells) (h : Terminates T F)
    (order : Order F) (k : Nat) (I : Interval T F h) :
    currentSuccessor T F h (stage T order k) I =
      currentSuccessor T F h T (endSwitchProduct T F h (order.cells.take k) I) ∧
    currentSuccessor T F h (stage T order k) I =
      startSwitchProduct T F h (order.cells.take k) (currentSuccessor T F h T I) :=
  current_permutation_prefix_factorisation T F h T order k I

theorem final_permutation_factorisation (T : Configuration) (F : ExchangedCells) (h : Terminates T F)
    (order : Order F) (I : Interval T F h) :
    intervalSuccessor T F h I = currentSuccessor T F h T (endSwitchProduct T F h order.cells I) ∧
    intervalSuccessor T F h I = startSwitchProduct T F h order.cells (currentSuccessor T F h T I) := by
  have hf := stage_permutation_factorisation T F h order order.cells.length I
  simpa only [stage_final, current_successor_final, List.take_length] using hf

theorem current_permutation_order_independent (T : Configuration) (F : ExchangedCells) (h : Terminates T F)
    (a b : Order F) (I : Interval T F h) :
    currentSuccessor T F h T (endSwitchProduct T F h a.cells I) =
      currentSuccessor T F h T (endSwitchProduct T F h b.cells I) :=
  congrArg (currentSuccessor T F h T) (order_products_independent T F h a b I).1

end TurmiteLean.Phase2
