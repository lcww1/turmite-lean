import TurmiteLean.SurgeryComputation

namespace TurmiteLean.JoinSplitExamples
open SequentialRepairing ComponentCardinality GeometricExamples SurgeryComputation JoinSplitIdentity

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

def adjacentReverse : Order adjacent :=
  ⟨[(1,0),(0,0)],by decide,by intro c; simp [adjacent,ExchangedCells.Contains,or_comm]⟩

noncomputable def trace (T : Configuration) {F : ExchangedCells} (order : Order F) : List Nat :=
  (List.range (order.cells.length+1)).map (stageCount T order)

theorem single_stage_0 : affectedCount (stage blank (canonicalOrder single) 0) single = 2 :=
  table_count _ single (stage_agrees blank (canonicalOrder single) 0)
    [0,0,1,1] 0 [⟨0,by decide⟩,⟨2,by decide⟩] ⟨0,by decide⟩ (by decide) (by decide) (by decide)

theorem single_stage_1 : affectedCount (stage blank (canonicalOrder single) 1) single = 1 :=
  table_count _ single (stage_agrees blank (canonicalOrder single) 1)
    [0,0,0,0] 0 [⟨0,by decide⟩] ⟨0,by decide⟩ (by decide) (by decide) (by decide)

theorem single_trace : trace blank (canonicalOrder single) = [2,1] := by
  change [affectedCount (stage blank (canonicalOrder single) 0) single,affectedCount (stage blank (canonicalOrder single) 1) single] = [2,1]
  rw [single_stage_0,single_stage_1]

theorem single_shared_stage_0 : affectedCount (stage sharedOld (canonicalOrder single) 0) single = 1 :=
  table_count _ single (shared_stage_agrees single (by decide) (canonicalOrder single) 0)
    [0,0,0,0] 0 [⟨0,by decide⟩] ⟨0,by decide⟩ (by decide) (by decide) (by decide)

theorem single_shared_stage_1 : affectedCount (stage sharedOld (canonicalOrder single) 1) single = 2 :=
  table_count _ single (shared_stage_agrees single (by decide) (canonicalOrder single) 1)
    [0,0,1,1] 0 [⟨0,by decide⟩,⟨2,by decide⟩] ⟨0,by decide⟩ (by decide) (by decide) (by decide)

theorem single_shared_trace : trace sharedOld (canonicalOrder single) = [1,2] := by
  change [affectedCount (stage sharedOld (canonicalOrder single) 0) single,affectedCount (stage sharedOld (canonicalOrder single) 1) single] = [1,2]
  rw [single_shared_stage_0,single_shared_stage_1]

theorem adjacent_stage_0 : affectedCount (stage blank (canonicalOrder adjacent) 0) adjacent = 3 :=
  table_count _ adjacent (stage_agrees blank (canonicalOrder adjacent) 0)
    [0,0,1,1,0,2,2,0] 0 [⟨0,by decide⟩,⟨2,by decide⟩,⟨5,by decide⟩] ⟨0,by decide⟩ (by decide) (by decide) (by decide)

theorem adjacent_stage_1 : affectedCount (stage blank (canonicalOrder adjacent) 1) adjacent = 2 :=
  table_count _ adjacent (stage_agrees blank (canonicalOrder adjacent) 1)
    [0,0,0,0,0,1,1,0] 0 [⟨0,by decide⟩,⟨5,by decide⟩] ⟨0,by decide⟩ (by decide) (by decide) (by decide)

theorem adjacent_stage_2 : affectedCount (stage blank (canonicalOrder adjacent) 2) adjacent = 1 :=
  table_count _ adjacent (stage_agrees blank (canonicalOrder adjacent) 2)
    [0,0,0,0,0,0,0,0] 0 [⟨0,by decide⟩] ⟨0,by decide⟩ (by decide) (by decide) (by decide)

theorem adjacent_trace : trace blank (canonicalOrder adjacent) = [3,2,1] := by
  change [affectedCount (stage blank (canonicalOrder adjacent) 0) adjacent,affectedCount (stage blank (canonicalOrder adjacent) 1) adjacent,affectedCount (stage blank (canonicalOrder adjacent) 2) adjacent] = [3,2,1]
  rw [adjacent_stage_0,adjacent_stage_1,adjacent_stage_2]

theorem adjacent_shared_stage_0 : affectedCount (stage sharedOld (canonicalOrder adjacent) 0) adjacent = 2 :=
  table_count _ adjacent (shared_stage_agrees adjacent (by decide) (canonicalOrder adjacent) 0)
    [0,0,0,0,0,1,1,0] 0 [⟨0,by decide⟩,⟨5,by decide⟩] ⟨0,by decide⟩ (by decide) (by decide) (by decide)

theorem adjacent_shared_stage_1 : affectedCount (stage sharedOld (canonicalOrder adjacent) 1) adjacent = 3 :=
  table_count _ adjacent (shared_stage_agrees adjacent (by decide) (canonicalOrder adjacent) 1)
    [0,0,1,1,0,2,2,0] 0 [⟨0,by decide⟩,⟨2,by decide⟩,⟨5,by decide⟩] ⟨0,by decide⟩ (by decide) (by decide) (by decide)

theorem adjacent_shared_stage_2 : affectedCount (stage sharedOld (canonicalOrder adjacent) 2) adjacent = 2 :=
  table_count _ adjacent (shared_stage_agrees adjacent (by decide) (canonicalOrder adjacent) 2)
    [0,0,1,1,0,0,0,0] 0 [⟨0,by decide⟩,⟨2,by decide⟩] ⟨0,by decide⟩ (by decide) (by decide) (by decide)

theorem adjacent_shared_trace : trace sharedOld (canonicalOrder adjacent) = [2,3,2] := by
  change [affectedCount (stage sharedOld (canonicalOrder adjacent) 0) adjacent,affectedCount (stage sharedOld (canonicalOrder adjacent) 1) adjacent,affectedCount (stage sharedOld (canonicalOrder adjacent) 2) adjacent] = [2,3,2]
  rw [adjacent_shared_stage_0,adjacent_shared_stage_1,adjacent_shared_stage_2]

theorem adjacent_shared_reverse_stage_0 : affectedCount (stage sharedOld adjacentReverse 0) adjacent = 2 :=
  table_count _ adjacent (shared_stage_agrees adjacent (by decide) adjacentReverse 0)
    [0,0,0,0,0,1,1,0] 0 [⟨0,by decide⟩,⟨5,by decide⟩] ⟨0,by decide⟩ (by decide) (by decide) (by decide)

theorem adjacent_shared_reverse_stage_1 : affectedCount (stage sharedOld adjacentReverse 1) adjacent = 1 :=
  table_count _ adjacent (shared_stage_agrees adjacent (by decide) adjacentReverse 1)
    [0,0,0,0,0,0,0,0] 0 [⟨0,by decide⟩] ⟨0,by decide⟩ (by decide) (by decide) (by decide)

theorem adjacent_shared_reverse_stage_2 : affectedCount (stage sharedOld adjacentReverse 2) adjacent = 2 :=
  table_count _ adjacent (shared_stage_agrees adjacent (by decide) adjacentReverse 2)
    [0,0,1,1,0,0,0,0] 0 [⟨0,by decide⟩,⟨2,by decide⟩] ⟨0,by decide⟩ (by decide) (by decide) (by decide)

theorem adjacent_shared_reverse_trace : trace sharedOld adjacentReverse = [2,1,2] := by
  change [affectedCount (stage sharedOld adjacentReverse 0) adjacent,affectedCount (stage sharedOld adjacentReverse 1) adjacent,affectedCount (stage sharedOld adjacentReverse 2) adjacent] = [2,1,2]
  rw [adjacent_shared_reverse_stage_0,adjacent_shared_reverse_stage_1,adjacent_shared_reverse_stage_2]

theorem separated_stage_0 : affectedCount (stage blank (canonicalOrder separated) 0) separated = 4 :=
  table_count _ separated (stage_agrees blank (canonicalOrder separated) 0)
    [0,0,1,1,2,2,3,3] 0 [⟨0,by decide⟩,⟨2,by decide⟩,⟨4,by decide⟩,⟨6,by decide⟩] ⟨0,by decide⟩ (by decide) (by decide) (by decide)

theorem separated_stage_1 : affectedCount (stage blank (canonicalOrder separated) 1) separated = 3 :=
  table_count _ separated (stage_agrees blank (canonicalOrder separated) 1)
    [0,0,0,0,1,1,2,2] 0 [⟨0,by decide⟩,⟨4,by decide⟩,⟨6,by decide⟩] ⟨0,by decide⟩ (by decide) (by decide) (by decide)

theorem separated_stage_2 : affectedCount (stage blank (canonicalOrder separated) 2) separated = 2 :=
  table_count _ separated (stage_agrees blank (canonicalOrder separated) 2)
    [0,0,0,0,1,1,1,1] 0 [⟨0,by decide⟩,⟨4,by decide⟩] ⟨0,by decide⟩ (by decide) (by decide) (by decide)

theorem separated_trace : trace blank (canonicalOrder separated) = [4,3,2] := by
  change [affectedCount (stage blank (canonicalOrder separated) 0) separated,affectedCount (stage blank (canonicalOrder separated) 1) separated,affectedCount (stage blank (canonicalOrder separated) 2) separated] = [4,3,2]
  rw [separated_stage_0,separated_stage_1,separated_stage_2]

theorem clusters_stage_0 : affectedCount (stage blank (canonicalOrder clusters) 0) clusters = 7 :=
  table_count _ clusters (stage_agrees blank (canonicalOrder clusters) 0)
    [0,0,1,1,0,2,2,0,3,3,4,4,5,5,6,6] 0 [⟨0,by decide⟩,⟨2,by decide⟩,⟨5,by decide⟩,⟨8,by decide⟩,⟨10,by decide⟩,⟨12,by decide⟩,⟨14,by decide⟩] ⟨0,by decide⟩ (by decide) (by decide) (by decide)

theorem clusters_stage_1 : affectedCount (stage blank (canonicalOrder clusters) 1) clusters = 6 :=
  table_count _ clusters (stage_agrees blank (canonicalOrder clusters) 1)
    [0,0,0,0,0,1,1,0,2,2,3,3,4,4,5,5] 0 [⟨0,by decide⟩,⟨5,by decide⟩,⟨8,by decide⟩,⟨10,by decide⟩,⟨12,by decide⟩,⟨14,by decide⟩] ⟨0,by decide⟩ (by decide) (by decide) (by decide)

theorem clusters_stage_2 : affectedCount (stage blank (canonicalOrder clusters) 2) clusters = 5 :=
  table_count _ clusters (stage_agrees blank (canonicalOrder clusters) 2)
    [0,0,0,0,0,0,0,0,1,1,2,2,3,3,4,4] 0 [⟨0,by decide⟩,⟨8,by decide⟩,⟨10,by decide⟩,⟨12,by decide⟩,⟨14,by decide⟩] ⟨0,by decide⟩ (by decide) (by decide) (by decide)

theorem clusters_stage_3 : affectedCount (stage blank (canonicalOrder clusters) 3) clusters = 4 :=
  table_count _ clusters (stage_agrees blank (canonicalOrder clusters) 3)
    [0,0,0,0,0,0,0,0,1,1,1,1,2,2,3,3] 0 [⟨0,by decide⟩,⟨8,by decide⟩,⟨12,by decide⟩,⟨14,by decide⟩] ⟨0,by decide⟩ (by decide) (by decide) (by decide)

theorem clusters_stage_4 : affectedCount (stage blank (canonicalOrder clusters) 4) clusters = 3 :=
  table_count _ clusters (stage_agrees blank (canonicalOrder clusters) 4)
    [0,0,0,0,0,0,0,0,1,1,1,1,2,2,2,2] 0 [⟨0,by decide⟩,⟨8,by decide⟩,⟨12,by decide⟩] ⟨0,by decide⟩ (by decide) (by decide) (by decide)

theorem clusters_trace : trace blank (canonicalOrder clusters) = [7,6,5,4,3] := by
  change [affectedCount (stage blank (canonicalOrder clusters) 0) clusters,affectedCount (stage blank (canonicalOrder clusters) 1) clusters,affectedCount (stage blank (canonicalOrder clusters) 2) clusters,affectedCount (stage blank (canonicalOrder clusters) 3) clusters,affectedCount (stage blank (canonicalOrder clusters) 4) clusters] = [7,6,5,4,3]
  rw [clusters_stage_0,clusters_stage_1,clusters_stage_2,clusters_stage_3,clusters_stage_4]

theorem empty_trace (T : Configuration) : trace T (canonicalOrder empty) = [0] := by
  change [affectedCount (stage T (canonicalOrder empty) 0) empty] = [0]
  rw [stage_zero,empty_affected_count _ empty rfl]


theorem shared_adjacent_terminates : SegmentExtraction.Terminates sharedOld adjacent :=
  termination_transport blank sharedOld adjacent (shared_agrees adjacent (by decide)) (blank_terminates adjacent)

theorem single_events : joinCount blank (canonicalOrder single) = 1 ∧ splitCount blank (canonicalOrder single) = 0 := by
  have ledger := stage_endpoint_ledger blank single (blank_terminates single) (canonicalOrder single)
  have total := event_total blank (canonicalOrder single)
  change affectedCount (stage blank (canonicalOrder single) 1) single + joinCount blank (canonicalOrder single) =
    affectedCount (stage blank (canonicalOrder single) 0) single + splitCount blank (canonicalOrder single) at ledger
  rw [single_stage_1,single_stage_0] at ledger
  change joinCount blank (canonicalOrder single) + splitCount blank (canonicalOrder single) = 1 at total
  omega

theorem single_shared_events : joinCount sharedOld (canonicalOrder single) = 0 ∧ splitCount sharedOld (canonicalOrder single) = 1 := by
  have ledger := stage_endpoint_ledger sharedOld single shared_terminates (canonicalOrder single)
  have total := event_total sharedOld (canonicalOrder single)
  change affectedCount (stage sharedOld (canonicalOrder single) 1) single + joinCount sharedOld (canonicalOrder single) =
    affectedCount (stage sharedOld (canonicalOrder single) 0) single + splitCount sharedOld (canonicalOrder single) at ledger
  rw [single_shared_stage_1,single_shared_stage_0] at ledger
  change joinCount sharedOld (canonicalOrder single) + splitCount sharedOld (canonicalOrder single) = 1 at total
  omega

theorem adjacent_events : joinCount blank (canonicalOrder adjacent) = 2 ∧ splitCount blank (canonicalOrder adjacent) = 0 := by
  have ledger := stage_endpoint_ledger blank adjacent (blank_terminates adjacent) (canonicalOrder adjacent)
  have total := event_total blank (canonicalOrder adjacent)
  change affectedCount (stage blank (canonicalOrder adjacent) 2) adjacent + joinCount blank (canonicalOrder adjacent) =
    affectedCount (stage blank (canonicalOrder adjacent) 0) adjacent + splitCount blank (canonicalOrder adjacent) at ledger
  rw [adjacent_stage_2,adjacent_stage_0] at ledger
  change joinCount blank (canonicalOrder adjacent) + splitCount blank (canonicalOrder adjacent) = 2 at total
  omega

theorem separated_events : joinCount blank (canonicalOrder separated) = 2 ∧ splitCount blank (canonicalOrder separated) = 0 := by
  have ledger := stage_endpoint_ledger blank separated (blank_terminates separated) (canonicalOrder separated)
  have total := event_total blank (canonicalOrder separated)
  change affectedCount (stage blank (canonicalOrder separated) 2) separated + joinCount blank (canonicalOrder separated) =
    affectedCount (stage blank (canonicalOrder separated) 0) separated + splitCount blank (canonicalOrder separated) at ledger
  rw [separated_stage_2,separated_stage_0] at ledger
  change joinCount blank (canonicalOrder separated) + splitCount blank (canonicalOrder separated) = 2 at total
  omega

theorem clusters_events : joinCount blank (canonicalOrder clusters) = 4 ∧ splitCount blank (canonicalOrder clusters) = 0 := by
  have ledger := stage_endpoint_ledger blank clusters (blank_terminates clusters) (canonicalOrder clusters)
  have total := event_total blank (canonicalOrder clusters)
  change affectedCount (stage blank (canonicalOrder clusters) 4) clusters + joinCount blank (canonicalOrder clusters) =
    affectedCount (stage blank (canonicalOrder clusters) 0) clusters + splitCount blank (canonicalOrder clusters) at ledger
  rw [clusters_stage_4,clusters_stage_0] at ledger
  change joinCount blank (canonicalOrder clusters) + splitCount blank (canonicalOrder clusters) = 4 at total
  omega

theorem adjacent_shared_events : joinCount sharedOld (canonicalOrder adjacent) = 1 ∧ splitCount sharedOld (canonicalOrder adjacent) = 1 := by
  have ledger := stage_endpoint_ledger sharedOld adjacent shared_adjacent_terminates (canonicalOrder adjacent)
  have total := event_total sharedOld (canonicalOrder adjacent)
  change affectedCount (stage sharedOld (canonicalOrder adjacent) 2) adjacent + joinCount sharedOld (canonicalOrder adjacent) =
    affectedCount (stage sharedOld (canonicalOrder adjacent) 0) adjacent + splitCount sharedOld (canonicalOrder adjacent) at ledger
  rw [adjacent_shared_stage_2,adjacent_shared_stage_0] at ledger
  change joinCount sharedOld (canonicalOrder adjacent) + splitCount sharedOld (canonicalOrder adjacent) = 2 at total
  omega

theorem adjacent_shared_reverse_events : joinCount sharedOld adjacentReverse = 1 ∧ splitCount sharedOld adjacentReverse = 1 := by
  have ledger := stage_endpoint_ledger sharedOld adjacent shared_adjacent_terminates adjacentReverse
  have total := event_total sharedOld adjacentReverse
  change affectedCount (stage sharedOld adjacentReverse 2) adjacent + joinCount sharedOld adjacentReverse =
    affectedCount (stage sharedOld adjacentReverse 0) adjacent + splitCount sharedOld adjacentReverse at ledger
  rw [adjacent_shared_reverse_stage_2,adjacent_shared_reverse_stage_0] at ledger
  change joinCount sharedOld adjacentReverse + splitCount sharedOld adjacentReverse = 2 at total
  omega

theorem adjacent_shared_split_0 : splitAt sharedOld (canonicalOrder adjacent) 0 := by
  apply (splitAt_iff_count_increases sharedOld adjacent shared_adjacent_terminates (canonicalOrder adjacent) ⟨0,by decide⟩).mpr
  change affectedCount (stage sharedOld (canonicalOrder adjacent) 1) adjacent =
    affectedCount (stage sharedOld (canonicalOrder adjacent) 0) adjacent + 1
  rw [adjacent_shared_stage_1,adjacent_shared_stage_0]

theorem adjacent_shared_join_1 : joinAt sharedOld (canonicalOrder adjacent) 1 := by
  apply (joinAt_iff_count_decreases sharedOld adjacent shared_adjacent_terminates (canonicalOrder adjacent) ⟨1,by decide⟩).mpr
  change affectedCount (stage sharedOld (canonicalOrder adjacent) 2) adjacent + 1 =
    affectedCount (stage sharedOld (canonicalOrder adjacent) 1) adjacent
  rw [adjacent_shared_stage_2,adjacent_shared_stage_1]

theorem adjacent_shared_reverse_join_0 : joinAt sharedOld adjacentReverse 0 := by
  apply (joinAt_iff_count_decreases sharedOld adjacent shared_adjacent_terminates adjacentReverse ⟨0,by decide⟩).mpr
  change affectedCount (stage sharedOld adjacentReverse 1) adjacent + 1 =
    affectedCount (stage sharedOld adjacentReverse 0) adjacent
  rw [adjacent_shared_reverse_stage_1,adjacent_shared_reverse_stage_0]

theorem adjacent_shared_reverse_split_1 : splitAt sharedOld adjacentReverse 1 := by
  apply (splitAt_iff_count_increases sharedOld adjacent shared_adjacent_terminates adjacentReverse ⟨1,by decide⟩).mpr
  change affectedCount (stage sharedOld adjacentReverse 2) adjacent =
    affectedCount (stage sharedOld adjacentReverse 1) adjacent + 1
  rw [adjacent_shared_reverse_stage_2,adjacent_shared_reverse_stage_1]

theorem two_orders : trace sharedOld (canonicalOrder adjacent) = [2,3,2] ∧
    trace sharedOld adjacentReverse = [2,1,2] ∧
    joinCount sharedOld (canonicalOrder adjacent) = joinCount sharedOld adjacentReverse ∧
    splitCount sharedOld (canonicalOrder adjacent) = splitCount sharedOld adjacentReverse :=
  ⟨adjacent_shared_trace,adjacent_shared_reverse_trace,
    individual_counts_order_independent sharedOld adjacent shared_adjacent_terminates _ _⟩

theorem adjacent_stages_retain_empty_segment (k : Nat) :
    (stageSkeleton blank adjacent (blank_terminates adjacent) (canonicalOrder adjacent) k).segment.mate adjacentEast = adjacentWest :=
  adjacent_extracted_empty

theorem empty_counts_and_events (T : Configuration) :
    initialCount T empty = 0 ∧ finalCount T empty = 0 ∧
    joinCount T (canonicalOrder empty) = 0 ∧ splitCount T (canonicalOrder empty) = 0 :=
  ⟨empty_affected_count T empty rfl,empty_affected_count _ empty rfl,empty_events T _ rfl⟩

end TurmiteLean.JoinSplitExamples
