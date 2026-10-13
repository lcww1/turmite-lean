import TurmiteLean.Phase2.LocalSwitch
import TurmiteLean.Phase2.SegmentPermutation

namespace TurmiteLean.Phase2
open SegmentExtraction SequentialRepairing

theorem bijection_injective {A : Sort u} {B : Sort v} (e : Bijection A B)
    {a b : A} (he : e.toFun a = e.toFun b) : a = b := by
  have hi := congrArg e.invFun he
  simpa only [e.left_inv] using hi

/-- Transport through a single fixed endpoint bijection, with explicit inverse. -/
def transportedBijection {A : Sort u} {B : Sort v} (e : Bijection A B)
    (p : Bijection B B) : Bijection A A := e.trans (p.trans e.symm)

theorem transported_endpoint {A : Sort u} {B : Sort v} (e : Bijection A B)
    (p : Bijection B B) (a : A) :
    e.toFun ((transportedBijection e p).toFun a) = p.toFun (e.toFun a) := e.right_inv _

theorem transported_involution {A : Sort u} {B : Sort v} (e : Bijection A B)
    (p : Bijection B B) (hi : ∀ b, p.toFun (p.toFun b) = b) (a : A) :
    (transportedBijection e p).toFun ((transportedBijection e p).toFun a) = a := by
  apply bijection_injective e
  rw [transported_endpoint, transported_endpoint, hi]

noncomputable def currentEntryProduct (T : Configuration) (F : ExchangedCells)
    (h : Terminates T F) (U : Configuration) (p : EntryPort F) : EntryPort F :=
  segmentExitToEntry T F h (currentEntryToExit U F p)

noncomputable def currentEntryProductInverse (T : Configuration) (F : ExchangedCells)
    (h : Terminates T F) (U : Configuration) (p : EntryPort F) : EntryPort F :=
  currentExitToEntry U F (segmentEntryToExit T F h p)

noncomputable def currentEntryProductBijection (T : Configuration) (F : ExchangedCells)
    (h : Terminates T F) (U : Configuration) : Bijection (EntryPort F) (EntryPort F) :=
  (currentPairingBijection U F).trans (segmentEntryExitBijection T F h).symm

theorem current_entry_product_val (T : Configuration) (F : ExchangedCells)
    (h : Terminates T F) (U : Configuration) (p : EntryPort F) :
    (currentEntryProduct T F h U p).val = (fixedSkeleton T F h U).Q p.val := rfl

theorem current_entry_inverse_val (T : Configuration) (F : ExchangedCells)
    (h : Terminates T F) (U : Configuration) (p : EntryPort F) :
    (currentEntryProductInverse T F h U p).val = (fixedSkeleton T F h U).Qinv p.val := rfl

/-- Forward exit-start traversal is R_U S, the inverse full-port product. -/
noncomputable def currentExitForward (T : Configuration) (F : ExchangedCells)
    (h : Terminates T F) (U : Configuration) (p : ExitPort F) : ExitPort F :=
  currentEntryToExit U F (segmentExitToEntry T F h p)

noncomputable def currentExitReverse (T : Configuration) (F : ExchangedCells)
    (h : Terminates T F) (U : Configuration) (p : ExitPort F) : ExitPort F :=
  segmentEntryToExit T F h (currentExitToEntry U F p)

theorem current_exit_forward_val (T : Configuration) (F : ExchangedCells)
    (h : Terminates T F) (U : Configuration) (p : ExitPort F) :
    (currentExitForward T F h U p).val = (fixedSkeleton T F h U).Qinv p.val := rfl

theorem current_exit_reverse_val (T : Configuration) (F : ExchangedCells)
    (h : Terminates T F) (U : Configuration) (p : ExitPort F) :
    (currentExitReverse T F h U p).val = (fixedSkeleton T F h U).Q p.val := rfl

noncomputable def currentSegmentPermutation (T : Configuration) (F : ExchangedCells)
    (h : Terminates T F) (U : Configuration) : Bijection (Interval T F h) (Interval T F h) :=
  transportedBijection (intervalEntryBijection T F h) (currentEntryProductBijection T F h U)

noncomputable def currentSuccessor (T : Configuration) (F : ExchangedCells)
    (h : Terminates T F) (U : Configuration) : Interval T F h → Interval T F h :=
  (currentSegmentPermutation T F h U).toFun

noncomputable def currentPredecessor (T : Configuration) (F : ExchangedCells)
    (h : Terminates T F) (U : Configuration) : Interval T F h → Interval T F h :=
  (currentSegmentPermutation T F h U).invFun

theorem current_left_inv (T : Configuration) (F : ExchangedCells) (h : Terminates T F)
    (U : Configuration) (I : Interval T F h) :
    currentPredecessor T F h U (currentSuccessor T F h U I) = I :=
  (currentSegmentPermutation T F h U).left_inv I

theorem current_right_inv (T : Configuration) (F : ExchangedCells) (h : Terminates T F)
    (U : Configuration) (I : Interval T F h) :
    currentSuccessor T F h U (currentPredecessor T F h U I) = I :=
  (currentSegmentPermutation T F h U).right_inv I

theorem current_successor_formula (T : Configuration) (F : ExchangedCells) (h : Terminates T F)
    (U : Configuration) (I : Interval T F h) :
    currentSuccessor T F h U I =
      (matching T F h).edge ((localMatching U F).mate (intervalEnd T F h I).val) :=
  (matching T F h).edge_mate _

theorem current_successor_end (T : Configuration) (F : ExchangedCells) (h : Terminates T F)
    (U : Configuration) (I : Interval T F h) :
    intervalEnd T F h (currentSuccessor T F h U I) =
      currentEntryProduct T F h U (intervalEnd T F h I) := intervalEntry_of_entry T F h _

theorem current_predecessor_end (T : Configuration) (F : ExchangedCells) (h : Terminates T F)
    (U : Configuration) (I : Interval T F h) :
    intervalEnd T F h (currentPredecessor T F h U I) =
      currentEntryProductInverse T F h U (intervalEnd T F h I) := intervalEntry_of_entry T F h _

theorem current_successor_start_port (T : Configuration) (F : ExchangedCells) (h : Terminates T F)
    (U : Configuration) (I : Interval T F h) :
    (intervalStart T F h (currentSuccessor T F h U I)).val =
      (localMatching U F).mate (intervalEnd T F h I).val := by
  change (matching T F h).mate (intervalEnd T F h (currentSuccessor T F h U I)).val = _
  rw [current_successor_end]
  exact (matching T F h).involutive _

theorem current_successor_start (T : Configuration) (F : ExchangedCells) (h : Terminates T F)
    (U : Configuration) (I : Interval T F h) :
    intervalStart T F h (currentSuccessor T F h U I) =
      currentExitForward T F h U (intervalStart T F h I) := by
  apply Subtype.ext; rw [current_successor_start_port]
  change _ = (localMatching U F).mate ((matching T F h).mate
    ((matching T F h).mate (intervalEnd T F h I).val))
  rw [(matching T F h).involutive]

theorem current_successor_final (T : Configuration) (F : ExchangedCells) (h : Terminates T F)
    (I : Interval T F h) : currentSuccessor T F h (F.switchConfiguration T) I = intervalSuccessor T F h I := by
  rw [current_successor_formula, segment_successor_formula, final_local_matching]

theorem current_predecessor_final (T : Configuration) (F : ExchangedCells) (h : Terminates T F)
    (I : Interval T F h) : currentPredecessor T F h (F.switchConfiguration T) I = intervalPredecessor T F h I := by
  apply bijection_injective (segmentPermutation T F h)
  change intervalSuccessor T F h _ = intervalSuccessor T F h _
  rw [← current_successor_final T F h, current_right_inv, segment_right_inv]

theorem phase2_bijection_ext {A : Sort u} {B : Sort v} (e f : Bijection A B)
    (ht : e.toFun = f.toFun) (hi : e.invFun = f.invFun) : e = f := by
  cases e; cases f; cases ht; cases hi; rfl

theorem current_permutation_final (T : Configuration) (F : ExchangedCells) (h : Terminates T F) :
    currentSegmentPermutation T F h (F.switchConfiguration T) = segmentPermutation T F h :=
  phase2_bijection_ext _ _ (funext (current_successor_final T F h)) (funext (current_predecessor_final T F h))

theorem current_parallel_interval_fixed (T : Configuration) (F : ExchangedCells) (h : Terminates T F)
    (U : Configuration) (p : F.Port) (parallel : (matching T F h).mate p = (localMatching U F).mate p) :
    currentSuccessor T F h U ((matching T F h).edge p) = (matching T F h).edge p := by
  have hr : (localMatching U F).mate ((matching T F h).mate p) = p := by
    rw [parallel]; exact (localMatching U F).involutive p
  rw [current_successor_formula]
  change (matching T F h).edge ((localMatching U F).mate (normalize T F h p)) = _
  cases hp : entryFlag F p <;> simp [normalize, hp, hr, ← parallel, (matching T F h).edge_mate]

noncomputable def intervalEndSwitchBijection (T : Configuration) (F : ExchangedCells)
    (h : Terminates T F) (x : F.CellIn) : Bijection (Interval T F h) (Interval T F h) :=
  transportedBijection (intervalEntryBijection T F h) (cellEntrySwitch F x)

noncomputable def intervalStartSwitchBijection (T : Configuration) (F : ExchangedCells)
    (h : Terminates T F) (x : F.CellIn) : Bijection (Interval T F h) (Interval T F h) :=
  transportedBijection (intervalStartBijection T F h) (cellExitSwitch F x)

noncomputable def intervalEndSwitch (T : Configuration) (F : ExchangedCells)
    (h : Terminates T F) (x : F.CellIn) := (intervalEndSwitchBijection T F h x).toFun

noncomputable def intervalStartSwitch (T : Configuration) (F : ExchangedCells)
    (h : Terminates T F) (x : F.CellIn) := (intervalStartSwitchBijection T F h x).toFun

theorem interval_end_switch_end (T : Configuration) (F : ExchangedCells) (h : Terminates T F)
    (x : F.CellIn) (I : Interval T F h) :
    intervalEnd T F h (intervalEndSwitch T F h x I) = cellEntryMap F x (intervalEnd T F h I) :=
  transported_endpoint (intervalEntryBijection T F h) (cellEntrySwitch F x) I

theorem interval_start_switch_start (T : Configuration) (F : ExchangedCells) (h : Terminates T F)
    (x : F.CellIn) (I : Interval T F h) :
    intervalStart T F h (intervalStartSwitch T F h x I) = cellExitMap F x (intervalStart T F h I) :=
  transported_endpoint (intervalStartBijection T F h) (cellExitSwitch F x) I

theorem interval_end_switch_involutive (T : Configuration) (F : ExchangedCells) (h : Terminates T F)
    (x : F.CellIn) (I : Interval T F h) : intervalEndSwitch T F h x (intervalEndSwitch T F h x I) = I :=
  transported_involution _ _ (fun p => Subtype.ext (cell_switch_involutive F x p.val)) I

theorem interval_start_switch_involutive (T : Configuration) (F : ExchangedCells) (h : Terminates T F)
    (x : F.CellIn) (I : Interval T F h) : intervalStartSwitch T F h x (intervalStartSwitch T F h x I) = I :=
  transported_involution _ _ (fun p => Subtype.ext (cell_switch_involutive F x p.val)) I

theorem interval_end_switch_support (T : Configuration) (F : ExchangedCells) (h : Terminates T F)
    (x : F.CellIn) (I : Interval T F h) :
    intervalEndSwitch T F h x I ≠ I ↔ (intervalEnd T F h I).val.cell.val = x.val := by
  rw [← cell_entry_switch_support F x (intervalEnd T F h I), ← interval_end_switch_end]
  constructor
  · intro hn he; exact hn (bijection_injective (intervalEntryBijection T F h) he)
  · intro hn he; exact hn (congrArg (intervalEnd T F h) he)

theorem interval_start_switch_support (T : Configuration) (F : ExchangedCells) (h : Terminates T F)
    (x : F.CellIn) (I : Interval T F h) :
    intervalStartSwitch T F h x I ≠ I ↔ (intervalStart T F h I).val.cell.val = x.val := by
  rw [← cell_exit_switch_support F x (intervalStart T F h I), ← interval_start_switch_start]
  constructor
  · intro hn he; exact hn (bijection_injective (intervalStartBijection T F h) he)
  · intro hn he; exact hn (congrArg (intervalStart T F h) he)

theorem interval_end_switch_two_labels (T : Configuration) (F : ExchangedCells) (h : Terminates T F)
    (x : F.CellIn) : ∃ A B : Interval T F h, A ≠ B ∧ intervalEndSwitch T F h x A = B ∧
    intervalEndSwitch T F h x B = A ∧
    ∀ I, intervalEndSwitch T F h x I ≠ I ↔ I = A ∨ I = B := by
  let A := intervalOfEntry T F h (cellFirstEntry F x)
  let B := intervalOfEntry T F h (cellSecondEntry F x)
  have hab : A ≠ B := intervals_of_distinct_entries T F h _ _ (cell_entries_distinct F x)
  have hs : intervalEndSwitch T F h x A = B := by
    apply bijection_injective (intervalEntryBijection T F h)
    change intervalEnd T F h (intervalEndSwitch T F h x A) = intervalEnd T F h B
    rw [interval_end_switch_end]
    change cellEntryMap F x (intervalEntry T F h (intervalOfEntry T F h (cellFirstEntry F x))) =
      intervalEntry T F h (intervalOfEntry T F h (cellSecondEntry F x))
    rw [intervalEntry_of_entry, intervalEntry_of_entry]
    exact cell_entry_switch_on F x _ rfl
  refine ⟨A,B,hab,hs,?_,?_⟩
  · rw [← hs, interval_end_switch_involutive]
  · intro I; rw [interval_end_switch_support, cell_entry_pair]
    constructor
    · rintro (he | he)
      · left; exact (intervalOfEntry_entry T F h I).symm.trans (congrArg (intervalOfEntry T F h) he)
      · right; exact (intervalOfEntry_entry T F h I).symm.trans (congrArg (intervalOfEntry T F h) he)
    · rintro (rfl | rfl) <;> simp only [A,B,intervalEnd, intervalEntry_of_entry] <;> simp

theorem interval_start_switch_two_labels (T : Configuration) (F : ExchangedCells) (h : Terminates T F)
    (x : F.CellIn) : ∃ A B : Interval T F h, A ≠ B ∧ intervalStartSwitch T F h x A = B ∧
    intervalStartSwitch T F h x B = A ∧
    ∀ I, intervalStartSwitch T F h x I ≠ I ↔ I = A ∨ I = B := by
  let e := intervalStartBijection T F h
  let A := e.invFun (cellFirstExit F x)
  let B := e.invFun (cellSecondExit F x)
  have ha : intervalStart T F h A = cellFirstExit F x := e.right_inv _
  have hb : intervalStart T F h B = cellSecondExit F x := e.right_inv _
  have hab : A ≠ B := by
    intro he; exact cell_exits_distinct F x (ha.symm.trans ((congrArg (intervalStart T F h) he).trans hb))
  have hs : intervalStartSwitch T F h x A = B := by
    apply bijection_injective e
    change intervalStart T F h _ = intervalStart T F h _
    rw [interval_start_switch_start, ha, hb]
    apply Subtype.ext; exact cell_exit_switch_on F x _ rfl
  refine ⟨A,B,hab,hs,?_,?_⟩
  · rw [← hs, interval_start_switch_involutive]
  · intro I; rw [interval_start_switch_support, cell_exit_pair]
    constructor
    · rintro (he | he)
      · left; exact bijection_injective e (he.trans ha.symm)
      · right; exact bijection_injective e (he.trans hb.symm)
    · rintro (rfl | rfl) <;> simp [ha,hb]

theorem current_switch_right (T : Configuration) (F : ExchangedCells) (h : Terminates T F)
    (U : Configuration) (x : F.CellIn) (I : Interval T F h) :
    currentSuccessor T F h (toggle U x.val) I = currentSuccessor T F h U (intervalEndSwitch T F h x I) := by
  apply bijection_injective (intervalEntryBijection T F h)
  change intervalEnd T F h (currentSuccessor T F h (toggle U x.val) I) =
    intervalEnd T F h (currentSuccessor T F h U (intervalEndSwitch T F h x I))
  rw [current_successor_end, current_successor_end, interval_end_switch_end]
  exact congrArg (segmentExitToEntry T F h) (current_entry_pairing_toggle_right U F x _)

theorem current_switch_left (T : Configuration) (F : ExchangedCells) (h : Terminates T F)
    (U : Configuration) (x : F.CellIn) (I : Interval T F h) :
    currentSuccessor T F h (toggle U x.val) I = intervalStartSwitch T F h x (currentSuccessor T F h U I) := by
  apply bijection_injective (intervalStartBijection T F h)
  change intervalStart T F h _ = intervalStart T F h _
  rw [interval_start_switch_start]
  apply Subtype.ext
  rw [current_successor_start_port]
  change _ = cellOpposite F x (intervalStart T F h (currentSuccessor T F h U I)).val
  rw [current_successor_start_port]
  exact current_pairing_toggle_left U F x _

theorem current_switch_right_relative (T : Configuration) (F : ExchangedCells) (h : Terminates T F)
    (U : Configuration) (x : F.CellIn) (I : Interval T F h) :
    currentPredecessor T F h U (currentSuccessor T F h (toggle U x.val) I) = intervalEndSwitch T F h x I := by
  rw [current_switch_right, current_left_inv]

theorem current_switch_left_relative (T : Configuration) (F : ExchangedCells) (h : Terminates T F)
    (U : Configuration) (x : F.CellIn) (I : Interval T F h) :
    currentSuccessor T F h (toggle U x.val) (currentPredecessor T F h U I) = intervalStartSwitch T F h x I := by
  rw [current_switch_left, current_right_inv]

theorem current_switch_inverse_right (T : Configuration) (F : ExchangedCells) (h : Terminates T F)
    (U : Configuration) (x : F.CellIn) (I : Interval T F h) :
    currentPredecessor T F h (toggle U x.val) I = intervalEndSwitch T F h x (currentPredecessor T F h U I) := by
  have he := current_switch_right_relative T F h U x (currentPredecessor T F h (toggle U x.val) I)
  rw [current_right_inv] at he
  rw [he, interval_end_switch_involutive]

theorem current_switch_inverse_left (T : Configuration) (F : ExchangedCells) (h : Terminates T F)
    (U : Configuration) (x : F.CellIn) (I : Interval T F h) :
    currentPredecessor T F h (toggle U x.val) I = currentPredecessor T F h U (intervalStartSwitch T F h x I) := by
  apply bijection_injective (currentSegmentPermutation T F h (toggle U x.val))
  change currentSuccessor T F h (toggle U x.val) _ = currentSuccessor T F h (toggle U x.val) _
  rw [current_right_inv, current_switch_left_relative, interval_start_switch_involutive]

/-- Conjugation relates the factors; it does not describe the successor update. -/
theorem current_switch_left_factor_static (T : Configuration) (F : ExchangedCells) (h : Terminates T F)
    (U : Configuration) (x : F.CellIn) (I : Interval T F h) :
    currentSuccessor T F h U (intervalEndSwitch T F h x (currentPredecessor T F h U I)) =
      intervalStartSwitch T F h x I := by
  rw [← current_switch_right, current_switch_left_relative]

end TurmiteLean.Phase2
