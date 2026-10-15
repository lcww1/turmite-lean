import TurmiteLean.Phase3.LocalIncidence
import TurmiteLean.Phase2.LocalSwitchExamples

namespace TurmiteLean.Phase3.LocalIncidenceExamples
open Phase2 Phase3 SegmentExtraction SequentialRepairing GeometricExamples ReconstructionExamples SwitchExamples

/-- Empty F has no physical visits, old local arcs, or interval instantiations. -/
theorem empty_no_objects (T : Configuration) :
    (∀ _v : OldVisit empty, False) ∧ (∀ _a : OldArcInF T empty, False) ∧
      (∀ _J : Interval T empty (empty_terminates T), False) :=
  ⟨no_old_visit_of_empty empty rfl, no_old_arc_of_empty T empty rfl,
    no_interval_of_empty T empty (empty_terminates T) rfl⟩

theorem single_visit_distinct : singleEntry 0 ≠ singleEntry 1 := by decide

theorem singleton_actual_arcs (T : Configuration) :
    (oldVisitArc T single (singleEntry 0)).val ≠ (oldVisitArc T single (singleEntry 1)).val ∧
      T.arcCell (oldVisitArc T single (singleEntry 0)).val =
        T.arcCell (oldVisitArc T single (singleEntry 1)).val := by
  constructor
  · intro he
    exact single_visit_distinct (old_visit_arc_injective T single (Subtype.ext he))
  · rfl

/-- Independently specified old endpoint pairings for the two actual tiles at (0,0). -/
theorem singleton_physical_old_pairs :
    blank.internal ⟨(0,0),.north⟩ = ⟨(0,0),.east⟩ ∧
      blank.internal ⟨(0,0),.south⟩ = ⟨(0,0),.west⟩ ∧
      sharedOld.internal ⟨(0,0),.north⟩ = ⟨(0,0),.west⟩ ∧
      sharedOld.internal ⟨(0,0),.south⟩ = ⟨(0,0),.east⟩ := by decide

theorem singleton_opposite_table (i : Fin 2) :
    oppositeEntry single (singleEntry i) = singleEntry (singleSwap i) := by
  have hc : ∀ i : Fin 2, oppositeEntry single (singleEntry i) = singleEntry (singleSwap i) := by decide
  exact hc i

theorem single_swap_twice (i : Fin 2) : singleSwap (singleSwap i) = i := by
  have hc : ∀ i : Fin 2, singleSwap (singleSwap i) = i := by decide
  exact hc i

theorem singleton_start_port (T : Configuration) (h : Terminates T single)
    (hs : ∀ p : single.Port, (matching T single h).mate p = singleBlankEndpoint p.side) (i : Fin 2) :
    (intervalStart T single h (singleInterval T h i)).val = singleBlankEndpoint (singleEntry i).val.side := by
  change (matching T single h).mate (intervalEntry T single h (intervalOfEntry T single h (singleEntry i))).val = _
  rw [intervalEntry_of_entry, hs]

theorem singleton_blank_outgoing (i : Fin 2) :
    outgoingOld blank single (blank_terminates single) (singleEntry i) =
      singleInterval blank (blank_terminates single) i := by
  apply bijection_injective (intervalStartBijection blank single (blank_terminates single))
  apply Subtype.ext
  change (intervalStart _ _ _ _).val = (intervalStart _ _ _ _).val
  rw [outgoing_old_start, singleton_start_port _ _ single_blank_matching]
  have hc : ∀ i : Fin 2, (localMatching blank single).mate (singleEntry i).val =
      singleBlankEndpoint (singleEntry i).val.side := by decide
  exact hc i

theorem singleton_shared_outgoing (i : Fin 2) :
    outgoingOld sharedOld single shared_terminates (singleEntry i) =
      singleInterval sharedOld shared_terminates (singleSwap i) := by
  apply bijection_injective (intervalStartBijection sharedOld single shared_terminates)
  apply Subtype.ext
  change (intervalStart _ _ _ _).val = (intervalStart _ _ _ _).val
  rw [outgoing_old_start, singleton_start_port _ _ single_shared_matching]
  have hc : ∀ i : Fin 2, (localMatching sharedOld single).mate (singleEntry i).val =
      singleBlankEndpoint (singleEntry (singleSwap i)).val.side := by decide
  exact hc i

theorem singleton_blank_start_visit (i : Fin 2) :
    oldStartVisit blank single (blank_terminates single) (singleInterval blank (blank_terminates single) i) =
      singleEntry i := by
  apply Subtype.ext
  change (localMatching blank single).mate (intervalStart _ _ _ _).val = _
  rw [singleton_start_port _ _ single_blank_matching]
  have hc : ∀ i : Fin 2, (localMatching blank single).mate (singleBlankEndpoint (singleEntry i).val.side) =
      (singleEntry i).val := by decide
  exact hc i

theorem singleton_shared_start_visit (i : Fin 2) :
    oldStartVisit sharedOld single shared_terminates (singleInterval sharedOld shared_terminates i) =
      singleEntry (singleSwap i) := by
  apply Subtype.ext
  change (localMatching sharedOld single).mate (intervalStart _ _ _ _).val = _
  rw [singleton_start_port _ _ single_shared_matching]
  have hc : ∀ i : Fin 2, (localMatching sharedOld single).mate (singleBlankEndpoint (singleEntry i).val.side) =
      (singleEntry (singleSwap i)).val := by decide
  exact hc i

theorem singleton_blank_flanks (i : Fin 2) :
    leftOldFlank blank single (blank_terminates single) (singleInterval blank (blank_terminates single) i) =
        singleInterval blank (blank_terminates single) (singleSwap i) ∧
      rightOldFlank blank single (blank_terminates single) (singleInterval blank (blank_terminates single) i) =
        singleInterval blank (blank_terminates single) (singleSwap i) := by
  constructor
  · unfold leftOldFlank
    rw [singleton_blank_start_visit, singleton_opposite_table]
    rfl
  · unfold rightOldFlank oldEndVisit
    rw [show intervalEnd blank single (blank_terminates single) (singleInterval _ _ i) = singleEntry i from
      intervalEntry_of_entry _ _ _ _, singleton_opposite_table, singleton_blank_outgoing]

theorem singleton_shared_flanks (i : Fin 2) :
    leftOldFlank sharedOld single shared_terminates (singleInterval sharedOld shared_terminates i) =
        singleInterval sharedOld shared_terminates i ∧
      rightOldFlank sharedOld single shared_terminates (singleInterval sharedOld shared_terminates i) =
        singleInterval sharedOld shared_terminates i := by
  constructor
  · unfold leftOldFlank
    rw [singleton_shared_start_visit, singleton_opposite_table, single_swap_twice]
    rfl
  · unfold rightOldFlank oldEndVisit
    rw [show intervalEnd sharedOld single shared_terminates (singleInterval _ _ i) = singleEntry i from
      intervalEntry_of_entry _ _ _ _, singleton_opposite_table, singleton_shared_outgoing, single_swap_twice]

/-- The blank join and shared-old split retain the archived independent successor tables. -/
theorem singleton_final_tables (i : Fin 2) :
    currentSuccessor blank single (blank_terminates single) (single.switchConfiguration blank)
        (singleInterval blank (blank_terminates single) i) = singleInterval blank (blank_terminates single) (singleSwap i) ∧
      currentSuccessor sharedOld single shared_terminates (single.switchConfiguration sharedOld)
        (singleInterval sharedOld shared_terminates i) = singleInterval sharedOld shared_terminates i :=
  ⟨singleton_blank_after i, singleton_shared_after i⟩

def adjacentOpposite (i : Fin 4) : Fin 4 :=
  if i = 0 then 1 else if i = 1 then 0 else if i = 2 then 3 else 2

def adjacentLeft (i : Fin 4) : Fin 4 :=
  if i = 0 then 2 else if i = 1 then 0 else if i = 2 then 3 else 1

def adjacentRight (i : Fin 4) : Fin 4 :=
  if i = 0 then 1 else if i = 1 then 3 else if i = 2 then 0 else 2

theorem adjacent_opposite_table (i : Fin 4) :
    oppositeEntry adjacent (adjEntry i) = adjEntry (adjacentOpposite i) := by
  have hc : ∀ i : Fin 4, oppositeEntry adjacent (adjEntry i) = adjEntry (adjacentOpposite i) := by decide
  exact hc i

theorem adjacent_outgoing_table (i : Fin 4) :
    outgoingOld blank adjacent (blank_terminates adjacent) (adjEntry i) = adjInterval (piNone i) := by
  apply bijection_injective (intervalStartBijection blank adjacent (blank_terminates adjacent))
  apply Subtype.ext
  change (intervalStart _ _ _ _).val = (intervalStart _ _ _ _).val
  rw [outgoing_old_start, adjacent_start_port]
  have hc : ∀ i : Fin 4, (localMatching blank adjacent).mate (adjEntry i).val =
      computedEndpoint adjacent (adjEntry (piNone i)).val := by decide
  exact hc i

theorem adjacent_old_start_table (i : Fin 4) :
    oldStartVisit blank adjacent (blank_terminates adjacent) (adjInterval i) = adjEntry (piNone i) := by
  apply Subtype.ext
  change (localMatching blank adjacent).mate (intervalStart _ _ _ _).val = _
  rw [adjacent_start_port]
  have hc : ∀ i : Fin 4, (localMatching blank adjacent).mate (computedEndpoint adjacent (adjEntry i).val) =
      (adjEntry (piNone i)).val := by decide
  exact hc i

theorem adjacent_flank_tables (i : Fin 4) :
    leftOldFlank blank adjacent (blank_terminates adjacent) (adjInterval i) = adjInterval (adjacentLeft i) ∧
      rightOldFlank blank adjacent (blank_terminates adjacent) (adjInterval i) = adjInterval (adjacentRight i) := by
  constructor
  · unfold leftOldFlank
    rw [adjacent_old_start_table, adjacent_opposite_table]
    change adjInterval (adjacentOpposite (piNone i)) = _
    have hc : ∀ i : Fin 4, adjacentOpposite (piNone i) = adjacentLeft i := by decide
    rw [hc i]
  · unfold rightOldFlank oldEndVisit
    rw [show intervalEnd blank adjacent (blank_terminates adjacent) (adjInterval i) = adjEntry i from
      intervalEntry_of_entry _ _ _ _, adjacent_opposite_table, adjacent_outgoing_table]
    have hc : ∀ i : Fin 4, piNone (adjacentOpposite i) = adjacentRight i := by decide
    rw [hc i]

/-- A real zero-length interval keeps its distinct endpoints and its two specified flanks. -/
theorem adjacent_empty_flanks :
    FirstReturn blank adjacent (adjEntry 3).val adjacentEast 0 ∧
      (oldEndVisit blank adjacent (blank_terminates adjacent) (adjInterval 3)).val = adjacentWest ∧
      (intervalStart blank adjacent (blank_terminates adjacent) (adjInterval 3)).val = adjacentEast ∧
      leftOldFlank blank adjacent (blank_terminates adjacent) (adjInterval 3) = adjInterval 1 ∧
      rightOldFlank blank adjacent (blank_terminates adjacent) (adjInterval 3) = adjInterval 2 ∧
      currentSuccessor blank adjacent (blank_terminates adjacent) (adjacent.switchConfiguration blank) (adjInterval 1) = adjInterval 3 ∧
      currentSuccessor blank adjacent (blank_terminates adjacent) (adjacent.switchConfiguration blank) (adjInterval 3) = adjInterval 2 := by
  obtain ⟨hr,he,hs⟩ := adjacent_empty_D
  exact ⟨hr,he,hs,(adjacent_flank_tables 3).1,(adjacent_flank_tables 3).2,
    adjacent_both_table 1, adjacent_both_table 3⟩

/-- Fixed final labels have equal left/right flanks while still naming distinct actual old arcs. -/
theorem shared_fixed_flanks_and_arcs :
    (∀ i : Fin 2,
      leftOldFlank sharedOld single shared_terminates (singleInterval sharedOld shared_terminates i) =
        singleInterval sharedOld shared_terminates i ∧
      rightOldFlank sharedOld single shared_terminates (singleInterval sharedOld shared_terminates i) =
        singleInterval sharedOld shared_terminates i) ∧
    (oldVisitArc sharedOld single (singleEntry 0)).val ≠ (oldVisitArc sharedOld single (singleEntry 1)).val ∧
    sharedOld.arcCell (oldVisitArc sharedOld single (singleEntry 0)).val =
      sharedOld.arcCell (oldVisitArc sharedOld single (singleEntry 1)).val :=
  ⟨singleton_shared_flanks, (singleton_actual_arcs sharedOld).1, (singleton_actual_arcs sharedOld).2⟩

end TurmiteLean.Phase3.LocalIncidenceExamples
