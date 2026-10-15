import TurmiteLean.Phase3.RoutingHypergraph
import TurmiteLean.Phase3.LocalIncidenceExamples

namespace TurmiteLean.Phase3.RoutingHypergraphExamples
open Phase2 SegmentExtraction SequentialRepairing GeometricExamples ReconstructionExamples SwitchExamples

theorem empty_carriers (T U : Configuration) :
    (∀ _p : RouteDart empty, False) ∧ (∀ _a : RouteEdge U empty, False) ∧
      (∀ _J : RouteVertex T empty (empty_terminates T), False) ∧
      (∀ _C : RouteComponent T empty (empty_terminates T) U, False) := by
  have noPort (p : empty.Port) : False := by
    have hit := p.cell.property
    simp [empty, ExchangedCells.Contains] at hit
  have noEdge (a : RouteEdge U empty) : False := by
    induction a using Quotient.inductionOn with
    | h p => exact noPort p
  have noVertex := no_interval_of_empty T empty (empty_terminates T) rfl
  refine ⟨noPort, noEdge, noVertex, ?_⟩
  intro C
  induction C using Quotient.inductionOn with
  | h J => exact noVertex J

theorem final_skeleton (T : Configuration) (F : ExchangedCells) (h : Terminates T F) :
    fixedSkeleton T F h (F.switchConfiguration T) = GeometricSkeleton.graph T F h := by
  unfold fixedSkeleton GeometricSkeleton.graph
  rw [final_local_matching]

theorem final_route_classification (T : Configuration) (F : ExchangedCells) (h : Terminates T F)
    (A B : Interval T F h) :
    RouteConnected T F h (F.switchConfiguration T) A B ↔
      (GeometricSkeleton.graph T F h).Connected (intervalEnd T F h A).val (intervalEnd T F h B).val := by
  rw [route_connected_iff_native, current_interval_orbit_iff_connected, final_skeleton]

/-- Counts are transported from separately proved physical-curve counts. -/
theorem final_route_cardinalities (T : Configuration) (F : ExchangedCells) (h : Terminates T F)
    (n : Nat) (physical : HasCardinality (F.AffectedComponents (F.switchConfiguration T)) n) :
    HasCardinality (RouteComponent T F h (F.switchConfiguration T)) n ∧
      HasCardinality (CurrentIntervalOrbitClass T F h (F.switchConfiguration T)) n := by
  obtain ⟨e⟩ := physical
  have agree : AgreeOutside T (F.switchConfiguration T) F := F.unchanged_off_set T
  exact ⟨⟨(routeAffectedBijection T F h _ agree).trans e⟩,
    ⟨(currentIntervalOrbitReconstructionBijection T F h _ agree).trans e⟩⟩

theorem singleton_join_counts :
    HasCardinality (RouteComponent blank single (blank_terminates single) (single.switchConfiguration blank)) 1 ∧
      HasCardinality (CurrentIntervalOrbitClass blank single (blank_terminates single) (single.switchConfiguration blank)) 1 :=
  final_route_cardinalities blank single (blank_terminates single) 1 single_reconstruction_count.2

theorem singleton_split_counts :
    HasCardinality (RouteComponent sharedOld single shared_terminates (single.switchConfiguration sharedOld)) 2 ∧
      HasCardinality (CurrentIntervalOrbitClass sharedOld single shared_terminates (single.switchConfiguration sharedOld)) 2 :=
  final_route_cardinalities sharedOld single shared_terminates 2 shared_reconstruction_count.2

theorem singleton_join_connected (i j : Fin 2) :
    RouteConnected blank single (blank_terminates single) (single.switchConfiguration blank)
      (singleInterval blank (blank_terminates single) i) (singleInterval blank (blank_terminates single) j) := by
  apply (final_route_classification _ _ _ _ _).mpr
  exact (computed_component_classification single (fun _ => (0 : Fin 1)) (by decide) (by decide) _ _).mpr rfl

theorem singleton_split_connected_iff (i j : Fin 2) :
    RouteConnected sharedOld single shared_terminates (single.switchConfiguration sharedOld)
      (singleInterval sharedOld shared_terminates i) (singleInterval sharedOld shared_terminates j) ↔ i = j := by
  rw [final_route_classification, shared_component_classification]
  have hc : ∀ i : Fin 2, sharedLabel (singleEntry i).val = i := by decide
  change sharedLabel (intervalEntry _ _ _ (intervalOfEntry _ _ _ (singleEntry i))).val =
    sharedLabel (intervalEntry _ _ _ (intervalOfEntry _ _ _ (singleEntry j))).val ↔ _
  rw [intervalEntry_of_entry, intervalEntry_of_entry, hc, hc]

/-- An actual local edge is retained even when both distinct darts hit the same interval. -/
theorem physical_loop (i : Fin 2) :
    let U := single.switchConfiguration sharedOld
    let p := (singleEntry i).val
    let q := (localMatching U single).mate p
    p ≠ q ∧ routeEdgeOf U single p = routeEdgeOf U single q ∧
      routeVertexOf sharedOld single shared_terminates p = singleInterval sharedOld shared_terminates i ∧
      routeVertexOf sharedOld single shared_terminates q = singleInterval sharedOld shared_terminates i := by
  dsimp
  refine ⟨Ne.symm ((localMatching _ _).fixedPointFree _), ((localMatching _ _).edge_mate _).symm, rfl, ?_⟩
  exact (route_entry_edge_successor sharedOld single shared_terminates _ (singleEntry i)).symm.trans
    (singleton_shared_after i)

/-- Two different physical edges join the same unordered pair of interval vertices. -/
theorem physical_parallel_edges :
    let U := single.switchConfiguration blank
    let p := (singleEntry 0).val
    let q := (singleEntry 1).val
    routeEdgeOf U single p ≠ routeEdgeOf U single q ∧
      routeVertexOf blank single (blank_terminates single) p = singleInterval blank (blank_terminates single) 0 ∧
      routeVertexOf blank single (blank_terminates single) ((localMatching U single).mate p) = singleInterval blank (blank_terminates single) 1 ∧
      routeVertexOf blank single (blank_terminates single) q = singleInterval blank (blank_terminates single) 1 ∧
      routeVertexOf blank single (blank_terminates single) ((localMatching U single).mate q) = singleInterval blank (blank_terminates single) 0 := by
  dsimp
  refine ⟨?_, rfl, ?_, rfl, ?_⟩
  · intro he
    have hv := congrArg (routeEdgeEntry (single.switchConfiguration blank) single) he
    rw [route_edge_entry_at_entry, route_edge_entry_at_entry] at hv
    exact LocalIncidenceExamples.single_visit_distinct hv
  · exact (route_entry_edge_successor blank single (blank_terminates single) _ (singleEntry 0)).symm.trans
      (singleton_blank_after 0)
  · exact (route_entry_edge_successor blank single (blank_terminates single) _ (singleEntry 1)).symm.trans
      (singleton_blank_after 1)

theorem parallel_edge_count :
    HasCardinality (RouteEdge (single.switchConfiguration blank) single) 2 :=
  route_edge_cardinality blank single (blank_terminates single) _

theorem adjacent_empty_routing :
    FirstReturn blank adjacent (adjEntry 3).val adjacentEast 0 ∧
      routeVertexOf blank adjacent (blank_terminates adjacent) adjacentWest = adjInterval 3 ∧
      adjacentWest ≠ adjacentEast ∧
      RouteAdjacent blank adjacent (blank_terminates adjacent) (adjacent.switchConfiguration blank) (adjInterval 1) (adjInterval 3) ∧
      RouteAdjacent blank adjacent (blank_terminates adjacent) (adjacent.switchConfiguration blank) (adjInterval 3) (adjInterval 2) := by
  obtain ⟨hr,he,_⟩ := adjacent_empty_D
  refine ⟨hr, ?_, by decide, ?_, ?_⟩
  · rw [← he]
    exact interval_end_edge _ _ _ _
  · have hc := route_successor_adjacent blank adjacent (blank_terminates adjacent) (adjacent.switchConfiguration blank) (adjInterval 1)
    rw [adjacent_both_table] at hc
    exact hc
  · have hc := route_successor_adjacent blank adjacent (blank_terminates adjacent) (adjacent.switchConfiguration blank) (adjInterval 3)
    rw [adjacent_both_table] at hc
    exact hc

def separatedEntry (i : Fin 2) : EntryPort separated :=
  ⟨indexedPort separated i 0, by
    have hc : ∀ i : Fin 2, IsEntry separated (indexedPort separated i 0) := by decide
    exact hc i⟩

noncomputable def separatedInterval (i : Fin 2) : Interval blank separated (blank_terminates separated) :=
  intervalOfEntry blank separated (blank_terminates separated) (separatedEntry i)

theorem separated_connected_iff (A B : Interval blank separated (blank_terminates separated)) :
    RouteConnected blank separated (blank_terminates separated) (separated.switchConfiguration blank) A B ↔
      separatedLabel (intervalEnd blank separated (blank_terminates separated) A).val =
        separatedLabel (intervalEnd blank separated (blank_terminates separated) B).val := by
  rw [final_route_classification]
  exact computed_component_classification separated separatedLabel (by decide) (by decide) _ _

theorem separated_distinct_components :
    routeComponent blank separated (blank_terminates separated) (separated.switchConfiguration blank) (separatedInterval 0) ≠
      routeComponent blank separated (blank_terminates separated) (separated.switchConfiguration blank) (separatedInterval 1) := by
  intro he
  have hc := (separated_connected_iff _ _).mp ((route_component_eq_iff _ _ _ _ _ _).mp he)
  change separatedLabel (intervalEntry _ _ _ (intervalOfEntry _ _ _ (separatedEntry 0))).val =
    separatedLabel (intervalEntry _ _ _ (intervalOfEntry _ _ _ (separatedEntry 1))).val at hc
  rw [intervalEntry_of_entry, intervalEntry_of_entry] at hc
  have hn : separatedLabel (separatedEntry 0).val ≠ separatedLabel (separatedEntry 1).val := by decide
  exact hn hc

theorem separated_counts :
    HasCardinality (RouteComponent blank separated (blank_terminates separated) (separated.switchConfiguration blank)) 2 ∧
      HasCardinality (CurrentIntervalOrbitClass blank separated (blank_terminates separated) (separated.switchConfiguration blank)) 2 :=
  final_route_cardinalities blank separated (blank_terminates separated) 2 separated_reconstruction_count.2

/-- Equal physical cell coordinates cannot identify different current local arcs or their routes. -/
theorem shared_cell_negative :
    let U := single.switchConfiguration sharedOld
    (oldVisitArc U single (singleEntry 0)).val ≠ (oldVisitArc U single (singleEntry 1)).val ∧
      U.arcCell (oldVisitArc U single (singleEntry 0)).val = U.arcCell (oldVisitArc U single (singleEntry 1)).val ∧
      ¬ RouteConnected sharedOld single shared_terminates U
        (singleInterval sharedOld shared_terminates 0) (singleInterval sharedOld shared_terminates 1) := by
  dsimp
  refine ⟨(LocalIncidenceExamples.singleton_actual_arcs _).1,
    (LocalIncidenceExamples.singleton_actual_arcs _).2, ?_⟩
  rw [singleton_split_connected_iff]
  decide

end TurmiteLean.Phase3.RoutingHypergraphExamples
