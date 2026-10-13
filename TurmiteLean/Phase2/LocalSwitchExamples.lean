import TurmiteLean.Phase2.CurrentPermutation
import TurmiteLean.Phase2.SwitchFactorisation
import TurmiteLean.Phase2.SwitchCompatibility
import TurmiteLean.ReconstructionExamples
import TurmiteLean.JoinSplitExamples

namespace TurmiteLean.Phase2
namespace SwitchExamples
open GeometricExamples SegmentExtraction SequentialRepairing ReconstructionExamples

instance entryDecidable (F : ExchangedCells) (p : F.Port) : Decidable (IsEntry F p) :=
  inferInstanceAs (Decidable (entryFlag F p = true))

def adjX : adjacent.CellIn := ⟨(0,0), by decide⟩
def adjY : adjacent.CellIn := ⟨(1,0), by decide⟩
def adjEntry (i : Fin 4) : EntryPort adjacent :=
  if i = 0 then ⟨⟨adjX,.north⟩,by change entryFlag adjacent ⟨adjX,.north⟩ = true; decide⟩ else
  if i = 1 then ⟨⟨adjX,.south⟩,by change entryFlag adjacent ⟨adjX,.south⟩ = true; decide⟩ else
  if i = 2 then ⟨⟨adjY,.east⟩,by change entryFlag adjacent ⟨adjY,.east⟩ = true; decide⟩
  else ⟨⟨adjY,.west⟩,by change entryFlag adjacent ⟨adjY,.west⟩ = true; decide⟩

noncomputable def adjInterval (i : Fin 4) : Interval blank adjacent (blank_terminates adjacent) :=
  intervalOfEntry blank adjacent (blank_terminates adjacent) (adjEntry i)

def adjLabel (p : adjacent.Port) : Fin 4 :=
  if p.cell.val = (0,0) then (if p.side = .north then 0 else 1)
  else if p.side = .east then 2 else 3

theorem adj_entry_label (i : Fin 4) : adjLabel (adjEntry i).val = i := by
  have h : ∀ i : Fin 4, adjLabel (adjEntry i).val = i := by decide
  exact h i

theorem adj_entry_cover (p : EntryPort adjacent) : adjEntry (adjLabel p.val) = p := by
  have hc : ∀ i : Fin adjacent.size, ∀ s : Fin 4,
      IsEntry adjacent (indexedPort adjacent i s) →
      (adjEntry (adjLabel (indexedPort adjacent i s))).val = indexedPort adjacent i s := by decide
  obtain ⟨i,s,he⟩ := indexed_port_cover adjacent p.val
  apply Subtype.ext
  rw [he]
  exact hc i s (he ▸ p.property)

theorem adj_intervals_distinct {i j : Fin 4} (hn : i ≠ j) : adjInterval i ≠ adjInterval j := by
  apply intervals_of_distinct_entries
  intro he
  exact hn ((adj_entry_label i).symm.trans ((congrArg (fun p : EntryPort adjacent => adjLabel p.val) he).trans (adj_entry_label j)))

/-- The displayed labels cover the entire physical interval carrier. -/
theorem adj_interval_cover (I : Interval blank adjacent (blank_terminates adjacent)) :
    ∃ i, I = adjInterval i := by
  refine ⟨adjLabel (intervalEnd blank adjacent (blank_terminates adjacent) I).val, ?_⟩
  exact (intervalOfEntry_entry blank adjacent (blank_terminates adjacent) I).symm.trans
    (congrArg (intervalOfEntry blank adjacent (blank_terminates adjacent)) (adj_entry_cover _).symm)

def piNone (i : Fin 4) : Fin 4 := if i = 0 then 3 else if i = 3 then 0 else i
def piX (i : Fin 4) : Fin 4 := if i = 0 then 1 else if i = 1 then 3 else if i = 3 then 0 else i
def piY (i : Fin 4) : Fin 4 := if i = 0 then 3 else if i = 3 then 2 else if i = 2 then 0 else i
def piXY (i : Fin 4) : Fin 4 := if i = 0 then 1 else if i = 1 then 3 else if i = 3 then 2 else 0
def endX (i : Fin 4) : Fin 4 := if i = 0 then 1 else if i = 1 then 0 else i
def endY (i : Fin 4) : Fin 4 := if i = 2 then 3 else if i = 3 then 2 else i
def startX (i : Fin 4) : Fin 4 := if i = 1 then 3 else if i = 3 then 1 else i
def startY (i : Fin 4) : Fin 4 := if i = 0 then 2 else if i = 2 then 0 else i

theorem adj_successor_from_physical_computation (U : Configuration) (f : Fin 4 → Fin 4)
    (hc : ∀ i, computedEndpoint adjacent ((localMatching U adjacent).mate (adjEntry i).val) =
      (adjEntry (f i)).val) (i : Fin 4) :
    currentSuccessor blank adjacent (blank_terminates adjacent) U (adjInterval i) = adjInterval (f i) := by
  apply bijection_injective (intervalEntryBijection blank adjacent (blank_terminates adjacent))
  change intervalEnd blank adjacent (blank_terminates adjacent) (currentSuccessor _ _ _ U _) =
    intervalEnd blank adjacent (blank_terminates adjacent) (adjInterval (f i))
  rw [current_successor_end]
  change currentEntryProduct blank adjacent (blank_terminates adjacent)
    U (intervalEntry _ _ _ (intervalOfEntry _ _ _ (adjEntry i))) =
      intervalEntry _ _ _ (intervalOfEntry _ _ _ (adjEntry (f i)))
  rw [intervalEntry_of_entry, intervalEntry_of_entry]
  apply Subtype.ext
  change (matching blank adjacent (blank_terminates adjacent)).mate _ = _
  rw [computed_matches_extraction]
  exact hc i

theorem adjacent_none_table (i : Fin 4) :
    currentSuccessor blank adjacent (blank_terminates adjacent) blank (adjInterval i) = adjInterval (piNone i) :=
  adj_successor_from_physical_computation blank piNone (by decide) i

theorem adjacent_x_table (i : Fin 4) :
    currentSuccessor blank adjacent (blank_terminates adjacent) (toggle blank adjX.val) (adjInterval i) = adjInterval (piX i) :=
  adj_successor_from_physical_computation (toggle blank adjX.val) piX (by decide) i

theorem adjacent_y_table (i : Fin 4) :
    currentSuccessor blank adjacent (blank_terminates adjacent) (toggle blank adjY.val) (adjInterval i) = adjInterval (piY i) :=
  adj_successor_from_physical_computation (toggle blank adjY.val) piY (by decide) i

theorem adjacent_both_table (i : Fin 4) :
    currentSuccessor blank adjacent (blank_terminates adjacent) (adjacent.switchConfiguration blank)
      (adjInterval i) = adjInterval (piXY i) :=
  adj_successor_from_physical_computation (adjacent.switchConfiguration blank) piXY (by decide) i

theorem adjacent_end_x_table (i : Fin 4) :
    intervalEndSwitch blank adjacent (blank_terminates adjacent) adjX (adjInterval i) = adjInterval (endX i) := by
  apply bijection_injective (intervalEntryBijection blank adjacent (blank_terminates adjacent))
  change intervalEnd _ _ _ (intervalEndSwitch _ _ _ _ _) = intervalEnd _ _ _ (adjInterval (endX i))
  rw [interval_end_switch_end]
  change cellEntryMap adjacent adjX (intervalEntry _ _ _ (intervalOfEntry _ _ _ (adjEntry i))) =
    intervalEntry _ _ _ (intervalOfEntry _ _ _ (adjEntry (endX i)))
  rw [intervalEntry_of_entry, intervalEntry_of_entry]
  have hc : ∀ i, cellEntryMap adjacent adjX (adjEntry i) = adjEntry (endX i) := by decide
  exact hc i

theorem adjacent_end_y_table (i : Fin 4) :
    intervalEndSwitch blank adjacent (blank_terminates adjacent) adjY (adjInterval i) = adjInterval (endY i) := by
  apply bijection_injective (intervalEntryBijection blank adjacent (blank_terminates adjacent))
  change intervalEnd _ _ _ (intervalEndSwitch _ _ _ _ _) = intervalEnd _ _ _ (adjInterval (endY i))
  rw [interval_end_switch_end]
  change cellEntryMap adjacent adjY (intervalEntry _ _ _ (intervalOfEntry _ _ _ (adjEntry i))) =
    intervalEntry _ _ _ (intervalOfEntry _ _ _ (adjEntry (endY i)))
  rw [intervalEntry_of_entry, intervalEntry_of_entry]
  have hc : ∀ i, cellEntryMap adjacent adjY (adjEntry i) = adjEntry (endY i) := by decide
  exact hc i

theorem adjacent_start_port (i : Fin 4) :
    (intervalStart blank adjacent (blank_terminates adjacent) (adjInterval i)).val =
      computedEndpoint adjacent (adjEntry i).val := by
  change (matching blank adjacent (blank_terminates adjacent)).mate
    (intervalEntry _ _ _ (intervalOfEntry _ _ _ (adjEntry i))).val = _
  rw [intervalEntry_of_entry, computed_matches_extraction]

theorem adjacent_start_x_table (i : Fin 4) :
    intervalStartSwitch blank adjacent (blank_terminates adjacent) adjX (adjInterval i) = adjInterval (startX i) := by
  apply bijection_injective (intervalStartBijection blank adjacent (blank_terminates adjacent))
  change intervalStart _ _ _ (intervalStartSwitch _ _ _ _ _) = intervalStart _ _ _ (adjInterval (startX i))
  rw [interval_start_switch_start]
  apply Subtype.ext
  change cellOpposite adjacent adjX (intervalStart _ _ _ (adjInterval i)).val = _
  rw [adjacent_start_port, adjacent_start_port]
  have hc : ∀ i, cellOpposite adjacent adjX (computedEndpoint adjacent (adjEntry i).val) =
      computedEndpoint adjacent (adjEntry (startX i)).val := by decide
  exact hc i

theorem adjacent_start_y_table (i : Fin 4) :
    intervalStartSwitch blank adjacent (blank_terminates adjacent) adjY (adjInterval i) = adjInterval (startY i) := by
  apply bijection_injective (intervalStartBijection blank adjacent (blank_terminates adjacent))
  change intervalStart _ _ _ (intervalStartSwitch _ _ _ _ _) = intervalStart _ _ _ (adjInterval (startY i))
  rw [interval_start_switch_start]
  apply Subtype.ext
  change cellOpposite adjacent adjY (intervalStart _ _ _ (adjInterval i)).val = _
  rw [adjacent_start_port, adjacent_start_port]
  have hc : ∀ i, cellOpposite adjacent adjY (computedEndpoint adjacent (adjEntry i).val) =
      computedEndpoint adjacent (adjEntry (startY i)).val := by decide
  exact hc i

/-- A physical four-label example separates the two relative products. -/
theorem adjacent_relative_products_differ :
    (fun I => currentPredecessor blank adjacent (blank_terminates adjacent) blank
      (currentSuccessor blank adjacent (blank_terminates adjacent) (toggle blank adjX.val) I)) ≠
    (fun I => currentSuccessor blank adjacent (blank_terminates adjacent) (toggle blank adjX.val)
      (currentPredecessor blank adjacent (blank_terminates adjacent) blank I)) := by
  intro he
  have hp := congrFun he (adjInterval 0)
  rw [current_switch_right_relative, current_switch_left_relative,
    adjacent_end_x_table, adjacent_start_x_table] at hp
  exact adj_intervals_distinct (by decide : (1 : Fin 4) ≠ 0) hp

theorem adjacent_same_family_commutes (I : Interval blank adjacent (blank_terminates adjacent)) :
    intervalEndSwitch blank adjacent (blank_terminates adjacent) adjX
      (intervalEndSwitch blank adjacent (blank_terminates adjacent) adjY I) =
    intervalEndSwitch blank adjacent (blank_terminates adjacent) adjY
      (intervalEndSwitch blank adjacent (blank_terminates adjacent) adjX I) ∧
    intervalStartSwitch blank adjacent (blank_terminates adjacent) adjX
      (intervalStartSwitch blank adjacent (blank_terminates adjacent) adjY I) =
    intervalStartSwitch blank adjacent (blank_terminates adjacent) adjY
      (intervalStartSwitch blank adjacent (blank_terminates adjacent) adjX I) :=
  ⟨interval_end_switch_commute _ _ _ _ _ I, interval_start_switch_commute _ _ _ _ _ I⟩

theorem adjacent_mixed_noncommutation :
    (fun I => intervalEndSwitch blank adjacent (blank_terminates adjacent) adjX
      (intervalStartSwitch blank adjacent (blank_terminates adjacent) adjY I)) ≠
    (fun I => intervalStartSwitch blank adjacent (blank_terminates adjacent) adjY
      (intervalEndSwitch blank adjacent (blank_terminates adjacent) adjX I)) := by
  intro he
  have hp := congrFun he (adjInterval 0)
  rw [adjacent_start_y_table, adjacent_end_x_table, adjacent_end_x_table, adjacent_start_y_table] at hp
  exact adj_intervals_distinct (by decide : (2 : Fin 4) ≠ 1) hp

theorem adjacent_both_order_products (I : Interval blank adjacent (blank_terminates adjacent)) :
    endSwitchProduct blank adjacent (blank_terminates adjacent) (canonicalOrder adjacent).cells I =
      endSwitchProduct blank adjacent (blank_terminates adjacent) JoinSplitExamples.adjacentReverse.cells I ∧
    startSwitchProduct blank adjacent (blank_terminates adjacent) (canonicalOrder adjacent).cells I =
      startSwitchProduct blank adjacent (blank_terminates adjacent) JoinSplitExamples.adjacentReverse.cells I :=
  order_products_independent _ _ _ _ _ I

theorem adjacent_order_final_table (order : Order adjacent) (i : Fin 4) :
    currentSuccessor blank adjacent (blank_terminates adjacent) blank
      (endSwitchProduct blank adjacent (blank_terminates adjacent) order.cells (adjInterval i)) =
        adjInterval (piXY i) := by
  rw [← (final_permutation_factorisation blank adjacent (blank_terminates adjacent) order (adjInterval i)).1,
    ← current_successor_final]
  exact adjacent_both_table i

theorem adjacent_extracted_start_table (i : Fin 4) :
    (matching blank adjacent (blank_terminates adjacent)).mate (adjEntry i).val =
      computedEndpoint adjacent (adjEntry i).val := computed_matches_extraction _ _

def adjReturnLength (i : Fin 4) : Nat := if i = 0 then 2 else if i = 3 then 0 else 3

theorem adjacent_return_lengths (i : Fin 4) :
    FirstReturn blank adjacent (adjEntry i).val (computedEndpoint adjacent (adjEntry i).val) (adjReturnLength i) := by
  have hc : ∀ i, firstHit adjacent (adjEntry i).val = adjReturnLength i := by decide
  rw [← hc i]; exact computed_firstReturn _ _

theorem adjacent_empty_D : FirstReturn blank adjacent (adjEntry 3).val adjacentEast 0 ∧
    (intervalEnd blank adjacent (blank_terminates adjacent) (adjInterval 3)).val = adjacentWest ∧
    (intervalStart blank adjacent (blank_terminates adjacent) (adjInterval 3)).val = adjacentEast := by
  constructor
  · exact empty_segment blank adjacent _ _ rfl
  constructor
  · change (intervalEntry _ _ _ (intervalOfEntry _ _ _ (adjEntry 3))).val = _
    rw [intervalEntry_of_entry]; rfl
  · rw [adjacent_start_port]; decide

def piXReverse (i : Fin 4) : Fin 4 := if i = 0 then 3 else if i = 3 then 1 else if i = 1 then 0 else i

theorem adjacent_exit_forward_table (i : Fin 4) :
    currentExitForward blank adjacent (blank_terminates adjacent) (toggle blank adjX.val)
      (intervalStart blank adjacent (blank_terminates adjacent) (adjInterval i)) =
    intervalStart blank adjacent (blank_terminates adjacent) (adjInterval (piX i)) := by
  rw [← current_successor_start, adjacent_x_table]

theorem adjacent_exit_reverse_table (i : Fin 4) :
    currentExitReverse blank adjacent (blank_terminates adjacent) (toggle blank adjX.val)
      (intervalStart blank adjacent (blank_terminates adjacent) (adjInterval i)) =
    intervalStart blank adjacent (blank_terminates adjacent) (adjInterval (piXReverse i)) := by
  apply Subtype.ext
  change (matching blank adjacent (blank_terminates adjacent)).mate
    ((localMatching (toggle blank adjX.val) adjacent).mate (intervalStart _ _ _ (adjInterval i)).val) = _
  rw [adjacent_start_port, computed_matches_extraction, adjacent_start_port]
  have hc : ∀ i, computedEndpoint adjacent ((localMatching (toggle blank adjX.val) adjacent).mate
      (computedEndpoint adjacent (adjEntry i).val)) = computedEndpoint adjacent (adjEntry (piXReverse i)).val := by decide
  exact hc i

theorem adjacent_exit_directions_differ :
    currentExitForward blank adjacent (blank_terminates adjacent) (toggle blank adjX.val) ≠
      currentExitReverse blank adjacent (blank_terminates adjacent) (toggle blank adjX.val) := by
  intro he
  have hp := congrFun he (intervalStart blank adjacent (blank_terminates adjacent) (adjInterval 0))
  rw [adjacent_exit_forward_table, adjacent_exit_reverse_table] at hp
  exact adj_intervals_distinct (by decide : (1 : Fin 4) ≠ 3)
    (bijection_injective (intervalStartBijection blank adjacent (blank_terminates adjacent)) hp)

/-- Two representatives of A have different images under the full-port switch. -/
theorem adjacent_naive_descent_failure :
    (matching blank adjacent (blank_terminates adjacent)).edge (adjEntry 0).val =
      (matching blank adjacent (blank_terminates adjacent)).edge (computedEndpoint adjacent (adjEntry 0).val) ∧
    (matching blank adjacent (blank_terminates adjacent)).edge (cellOpposite adjacent adjX (adjEntry 0).val) ≠
      (matching blank adjacent (blank_terminates adjacent)).edge
        (cellOpposite adjacent adjX (computedEndpoint adjacent (adjEntry 0).val)) := by
  have hs : (matching blank adjacent (blank_terminates adjacent)).edge (computedEndpoint adjacent (adjEntry 0).val) =
      adjInterval 0 := by
    rw [← computed_matches_extraction]; exact (matching blank adjacent (blank_terminates adjacent)).edge_mate _
  constructor
  · exact hs.symm
  · have ha : cellOpposite adjacent adjX (adjEntry 0).val = (adjEntry 1).val := by decide
    have hb : cellOpposite adjacent adjX (computedEndpoint adjacent (adjEntry 0).val) =
      computedEndpoint adjacent (adjEntry 0).val := by decide
    rw [ha,hb,hs]
    exact adj_intervals_distinct (by decide : (1 : Fin 4) ≠ 0)

def singleEntry (i : Fin 2) : EntryPort single :=
  if i = 0 then Examples.singleNorthEntry else Examples.singleSouthEntry

noncomputable def singleInterval (T : Configuration) (h : Terminates T single) (i : Fin 2) : Interval T single h :=
  intervalOfEntry T single h (singleEntry i)

def singleSwap (i : Fin 2) : Fin 2 := if i = 0 then 1 else 0

theorem single_entry_cover (p : EntryPort single) : ∃ i : Fin 2, singleEntry i = p := by
  have hc : ∀ i : Fin single.size, ∀ s : Fin 4, IsEntry single (indexedPort single i s) →
      ∃ j : Fin 2, (singleEntry j).val = indexedPort single i s := by decide
  obtain ⟨i,s,he⟩ := indexed_port_cover single p.val
  obtain ⟨j,hj⟩ := hc i s (he ▸ p.property)
  exact ⟨j,Subtype.ext (hj.trans he.symm)⟩

theorem single_interval_cover (T : Configuration) (h : Terminates T single) (I : Interval T single h) :
    ∃ i, I = singleInterval T h i := by
  obtain ⟨i,he⟩ := single_entry_cover (intervalEnd T single h I)
  exact ⟨i,(intervalOfEntry_entry T single h I).symm.trans (congrArg (intervalOfEntry T single h) he.symm)⟩

theorem single_blank_matching (p : single.Port) :
    (matching blank single (blank_terminates single)).mate p = singleBlankEndpoint p.side := by
  rw [single_port p]; exact single_extracted p.side

theorem single_shared_matching (p : single.Port) :
    (matching sharedOld single shared_terminates).mate p = singleBlankEndpoint p.side := by
  rw [shared_extracted_edge, single_port p]
  have hc : ∀ s, (GeometricSkeleton.repairingMatching sharedOld single).mate (origin s) = singleBlankEndpoint s := by intro s; cases s <;> decide
  exact hc p.side

theorem singleton_successor_computation (T : Configuration) (h : Terminates T single) (U : Configuration)
    (f : Fin 2 → Fin 2)
    (hs : ∀ p : single.Port, (matching T single h).mate p = singleBlankEndpoint p.side)
    (hc : ∀ i, singleBlankEndpoint ((localMatching U single).mate (singleEntry i).val).side = (singleEntry (f i)).val)
    (i : Fin 2) : currentSuccessor T single h U (singleInterval T h i) = singleInterval T h (f i) := by
  apply bijection_injective (intervalEntryBijection T single h)
  change intervalEnd _ _ _ (currentSuccessor _ _ _ U _) = intervalEnd _ _ _ (singleInterval T h (f i))
  rw [current_successor_end]
  change currentEntryProduct T single h U (intervalEntry _ _ _ (intervalOfEntry _ _ _ (singleEntry i))) =
    intervalEntry _ _ _ (intervalOfEntry _ _ _ (singleEntry (f i)))
  rw [intervalEntry_of_entry,intervalEntry_of_entry]
  apply Subtype.ext
  change (matching T single h).mate _ = _
  rw [hs]; exact hc i

theorem singleton_blank_before (i : Fin 2) :
    currentSuccessor blank single (blank_terminates single) blank (singleInterval blank (blank_terminates single) i) =
      singleInterval blank (blank_terminates single) i :=
  singleton_successor_computation blank (blank_terminates single) blank id single_blank_matching (by decide) i

theorem singleton_blank_after (i : Fin 2) :
    currentSuccessor blank single (blank_terminates single) (single.switchConfiguration blank)
      (singleInterval blank (blank_terminates single) i) = singleInterval blank (blank_terminates single) (singleSwap i) :=
  singleton_successor_computation blank (blank_terminates single) (single.switchConfiguration blank) singleSwap single_blank_matching (by decide) i

theorem singleton_shared_before (i : Fin 2) :
    currentSuccessor sharedOld single shared_terminates sharedOld (singleInterval sharedOld shared_terminates i) =
      singleInterval sharedOld shared_terminates (singleSwap i) :=
  singleton_successor_computation sharedOld shared_terminates sharedOld singleSwap single_shared_matching (by decide) i

theorem singleton_shared_after (i : Fin 2) :
    currentSuccessor sharedOld single shared_terminates (single.switchConfiguration sharedOld)
      (singleInterval sharedOld shared_terminates i) = singleInterval sharedOld shared_terminates i :=
  singleton_successor_computation sharedOld shared_terminates (single.switchConfiguration sharedOld) id single_shared_matching (by decide) i

theorem singleton_shared_parallel_retained (p : single.Port) :
    currentSuccessor sharedOld single shared_terminates blank ((matching sharedOld single shared_terminates).edge p) =
      (matching sharedOld single shared_terminates).edge p := by
  apply current_parallel_interval_fixed
  rw [single_shared_matching, single_port p]
  have hc : ∀ s, singleBlankEndpoint s = (localMatching blank single).mate (origin s) := by intro s; cases s <;> decide
  exact hc p.side

theorem singleton_shared_distinct_same_cell :
    singleInterval sharedOld shared_terminates 0 ≠ singleInterval sharedOld shared_terminates 1 ∧
    (singleEntry 0).val.cell = (singleEntry 1).val.cell := by
  constructor
  · apply intervals_of_distinct_entries
    intro he; have hs := congrArg (fun p : EntryPort single => p.val.side) he; cases hs
  · rfl

theorem current_trace_eq_C2 (T : Configuration) (F : ExchangedCells) (h : Terminates T F) (order : Order F) :
    (List.range (order.cells.length+1)).map (fun k => currentNativeOrbitCount T F h (stage T order k)) =
      JoinSplitExamples.trace T order := by
  have he : (fun k => currentNativeOrbitCount T F h (stage T order k)) = JoinSplitIdentity.stageCount T order :=
    funext (fun k => current_native_count_eq_affected T F h (stage T order k) (stage_agrees T order k))
  rw [he]; rfl

theorem singleton_native_traces :
    (List.range 2).map (fun k => currentNativeOrbitCount blank single (blank_terminates single) (stage blank (canonicalOrder single) k)) = [2,1] ∧
    (List.range 2).map (fun k => currentNativeOrbitCount sharedOld single shared_terminates (stage sharedOld (canonicalOrder single) k)) = [1,2] :=
  ⟨(current_trace_eq_C2 blank single (blank_terminates single) _).trans JoinSplitExamples.single_trace,
    (current_trace_eq_C2 sharedOld single shared_terminates _).trans JoinSplitExamples.single_shared_trace⟩

theorem adjacent_native_trace :
    (List.range 3).map (fun k => currentNativeOrbitCount blank adjacent (blank_terminates adjacent) (stage blank (canonicalOrder adjacent) k)) = [3,2,1] :=
  (current_trace_eq_C2 blank adjacent (blank_terminates adjacent) _).trans JoinSplitExamples.adjacent_trace

theorem shared_adjacent_native_two_orders :
    (List.range 3).map (fun k => currentNativeOrbitCount sharedOld adjacent JoinSplitExamples.shared_adjacent_terminates
      (stage sharedOld (canonicalOrder adjacent) k)) = [2,3,2] ∧
    (List.range 3).map (fun k => currentNativeOrbitCount sharedOld adjacent JoinSplitExamples.shared_adjacent_terminates
      (stage sharedOld JoinSplitExamples.adjacentReverse k)) = [2,1,2] :=
  ⟨(current_trace_eq_C2 sharedOld adjacent JoinSplitExamples.shared_adjacent_terminates _).trans JoinSplitExamples.adjacent_shared_trace,
    (current_trace_eq_C2 sharedOld adjacent JoinSplitExamples.shared_adjacent_terminates _).trans JoinSplitExamples.adjacent_shared_reverse_trace⟩

theorem current_empty_examples (T U : Configuration) :
    HasCardinality (CurrentIntervalOrbitClass T empty (empty_terminates T) U) 0 ∧
    currentNativeOrbitCount T empty (empty_terminates T) U = 0 ∧
    ∀ I : Interval T empty (empty_terminates T),
      endSwitchProduct T empty (empty_terminates T) [] I = I ∧ startSwitchProduct T empty (empty_terminates T) [] I = I :=
  ⟨current_empty_orbit_cardinality _ _ _ _ rfl, current_empty_orbit_count _ _ _ _ rfl, fun _ => ⟨rfl,rfl⟩⟩

theorem separated_two_end_supports :
    HasCardinality (Interval blank separated (blank_terminates separated)) 4 ∧
    ∀ x : separated.CellIn, ∃ A B : Interval blank separated (blank_terminates separated), A ≠ B ∧
      intervalEndSwitch blank separated (blank_terminates separated) x A = B ∧
      intervalEndSwitch blank separated (blank_terminates separated) x B = A ∧
      ∀ I, intervalEndSwitch blank separated (blank_terminates separated) x I ≠ I ↔ I = A ∨ I = B :=
  ⟨segment_edge_cardinality _ _ _, interval_end_switch_two_labels _ _ _⟩

/-- Using the end factor on the left gives the wrong physical update. -/
theorem adjacent_wrong_left_update :
    currentSuccessor blank adjacent (blank_terminates adjacent) (toggle blank adjX.val) ≠
      (fun I => intervalEndSwitch blank adjacent (blank_terminates adjacent) adjX
        (currentSuccessor blank adjacent (blank_terminates adjacent) blank I)) := by
  intro he
  have hp := congrFun he (adjInterval 0)
  rw [adjacent_x_table, adjacent_none_table, adjacent_end_x_table] at hp
  exact adj_intervals_distinct (by decide : (1 : Fin 4) ≠ 3) hp

theorem adjacent_update_not_end_conjugation :
    currentSuccessor blank adjacent (blank_terminates adjacent) (toggle blank adjX.val) ≠
      (fun I => intervalEndSwitch blank adjacent (blank_terminates adjacent) adjX
        (currentSuccessor blank adjacent (blank_terminates adjacent) blank
          (intervalEndSwitch blank adjacent (blank_terminates adjacent) adjX I))) := by
  intro he
  have hp := congrFun he (adjInterval 0)
  rw [adjacent_x_table, adjacent_end_x_table, adjacent_none_table, adjacent_end_x_table] at hp
  exact adj_intervals_distinct (by decide : (1 : Fin 4) ≠ 0) hp

theorem shared_adjacent_initial_same_curve :
    CurrentIntervalOrbit sharedOld adjacent JoinSplitExamples.shared_adjacent_terminates sharedOld
      (intervalOfEntry sharedOld adjacent JoinSplitExamples.shared_adjacent_terminates (cellFirstEntry adjacent adjX))
      (intervalOfEntry sharedOld adjacent JoinSplitExamples.shared_adjacent_terminates (cellSecondEntry adjacent adjX)) := by
  apply (current_split_iff_interval_orbit sharedOld adjacent JoinSplitExamples.shared_adjacent_terminates sharedOld
    (fun _ _ => rfl) adjX).mp
  obtain ⟨_,hs⟩ := JoinSplitExamples.adjacent_shared_split_0
  simpa [stage_zero, canonicalOrder, adjacent, adjX] using hs

theorem separated_disjoint_families (x y : separated.CellIn) (distinct : x.val ≠ y.val)
    (I : Interval blank separated (blank_terminates separated)) :
    (intervalEndSwitch blank separated (blank_terminates separated) x I ≠ I →
      intervalEndSwitch blank separated (blank_terminates separated) y I = I) ∧
    (intervalStartSwitch blank separated (blank_terminates separated) x I ≠ I →
      intervalStartSwitch blank separated (blank_terminates separated) y I = I) :=
  ⟨end_supports_disjoint _ _ _ x y distinct I, start_supports_disjoint _ _ _ x y distinct I⟩

theorem shared_cell_arc_identities :
    (single.switchConfiguration sharedOld).arc (single.global Examples.singleNorthEntry.val) ≠
      (single.switchConfiguration sharedOld).arc (single.global Examples.singleSouthEntry.val) ∧
    (single.switchConfiguration sharedOld).arcCell
      ((single.switchConfiguration sharedOld).arc (single.global Examples.singleNorthEntry.val)) =
    (single.switchConfiguration sharedOld).arcCell
      ((single.switchConfiguration sharedOld).arc (single.global Examples.singleSouthEntry.val)) :=
  Examples.same_cell_distinct_new_arcs

def adjStartPort (i : Fin 4) : adjacent.Port :=
  if i = 0 then ⟨adjY,.north⟩ else if i = 1 then ⟨adjX,.west⟩ else
    if i = 2 then ⟨adjY,.south⟩ else ⟨adjX,.east⟩

theorem adjacent_start_label_table (i : Fin 4) :
    (intervalStart blank adjacent (blank_terminates adjacent) (adjInterval i)).val = adjStartPort i := by
  rw [adjacent_start_port]
  have hc : ∀ i, computedEndpoint adjacent (adjEntry i).val = adjStartPort i := by decide
  exact hc i

end SwitchExamples
end TurmiteLean.Phase2
