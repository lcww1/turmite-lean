import TurmiteLean.Phase2.OrbitReconstruction
import TurmiteLean.ReconstructionExamples

namespace TurmiteLean.Phase2.OrbitExamples
open SegmentExtraction GeometricExamples ReconstructionExamples

/-- Counts are transported from archived component classifications through the new bijection. -/
theorem interval_orbit_count (T : Configuration) (F : ExchangedCells) (h : Terminates T F)
    (e : Bijection (GeometricSkeleton.graph T F h).Component (Fin n)) :
    HasCardinality (IntervalOrbitClass T F h) n :=
  ⟨(intervalOrbitComponentBijection T F h).trans e⟩

theorem empty_interval_orbit_count (T : Configuration) :
    HasCardinality (IntervalOrbitClass T empty (empty_terminates T)) 0 := by
  obtain ⟨e⟩ := (empty_component_counts T).1
  exact interval_orbit_count T empty (empty_terminates T) e

theorem single_interval_orbit_count :
    HasCardinality (IntervalOrbitClass blank single (blank_terminates single)) 1 :=
  interval_orbit_count blank single (blank_terminates single) singleComponentBijection

theorem adjacent_interval_orbit_count :
    HasCardinality (IntervalOrbitClass blank adjacent (blank_terminates adjacent)) 1 :=
  interval_orbit_count blank adjacent (blank_terminates adjacent) adjacentComponentBijection

theorem separated_interval_orbit_count :
    HasCardinality (IntervalOrbitClass blank separated (blank_terminates separated)) 2 :=
  interval_orbit_count blank separated (blank_terminates separated) separatedComponentBijection

theorem cluster_interval_orbit_count :
    HasCardinality (IntervalOrbitClass blank clusters (blank_terminates clusters)) 3 :=
  interval_orbit_count blank clusters (blank_terminates clusters) clusterComponentBijection

theorem shared_interval_orbit_count :
    HasCardinality (IntervalOrbitClass sharedOld single shared_terminates) 2 :=
  interval_orbit_count sharedOld single shared_terminates sharedComponentBijection

theorem empty_no_orbits_or_affected_curves (T : Configuration) :
    (∀ _O : IntervalOrbitClass T empty (empty_terminates T), False) ∧
      (∀ _C : empty.AffectedComponents (empty.switchConfiguration T), False) := by
  constructor
  · intro O
    exact empty_skeleton_elim T (intervalOrbitComponent T empty (empty_terminates T) O)
  · exact empty_affected_elim T

theorem shared_interval_fixed (p : single.Port) :
    intervalSuccessor sharedOld single shared_terminates
      ((matching sharedOld single shared_terminates).edge p) =
        (matching sharedOld single shared_terminates).edge p :=
  parallel_interval_fixed sharedOld single shared_terminates p (shared_extracted_edge p)

/-- The fixed interval's native orbit has just this label, not two labels. -/
theorem shared_native_orbit_singleton (p : single.Port)
    (J : Interval sharedOld single shared_terminates) :
    IntervalOrbit sharedOld single shared_terminates
      ((matching sharedOld single shared_terminates).edge p) J ↔
        J = (matching sharedOld single shared_terminates).edge p := by
  constructor
  · intro ho
    let I := (matching sharedOld single shared_terminates).edge p
    have hp := (GeometricSkeleton.graph sharedOld single shared_terminates).shared_edge_two_singletons
      (intervalEnd sharedOld single shared_terminates I).val
      (shared_extracted_edge _)
    have he := (hp.2.2.2 _).mp
      ((interval_orbit_iff_port_orbit sharedOld single shared_terminates I J).mp ho)
    exact (interval_end_edge sharedOld single shared_terminates J).symm.trans
      ((congrArg (matching sharedOld single shared_terminates).edge he).trans
        (interval_end_edge sharedOld single shared_terminates I))
  · intro he
    subst J
    exact interval_orbit_refl sharedOld single shared_terminates _

/-- Both full-Q classes are distinct singleton orbits in the actual shared-edge geometry. -/
theorem shared_two_distinct_singleton_full_orbits (p : single.Port) :
    (GeometricSkeleton.graph sharedOld single shared_terminates).orbitClass p ≠
      (GeometricSkeleton.graph sharedOld single shared_terminates).orbitClass
        ((matching sharedOld single shared_terminates).mate p) ∧
    (∀ q, (GeometricSkeleton.graph sharedOld single shared_terminates).Orbit p q ↔ q = p) ∧
    (∀ q, (GeometricSkeleton.graph sharedOld single shared_terminates).Orbit
      ((matching sharedOld single shared_terminates).mate p) q ↔
        q = (matching sharedOld single shared_terminates).mate p) := by
  exact ⟨((GeometricSkeleton.graph sharedOld single shared_terminates).component_exactly_two_orbits p).1,
    ((GeometricSkeleton.graph sharedOld single shared_terminates).shared_edge_two_singletons
      p (shared_extracted_edge p)).2.2.2,
    ((GeometricSkeleton.graph sharedOld single shared_terminates).shared_edge_two_singletons
      ((matching sharedOld single shared_terminates).mate p) (shared_extracted_edge _)).2.2.2⟩

/-- The zero-length adjacent segment is retained in the one reconstructed interval orbit. -/
theorem adjacent_empty_segment_in_orbit
    (J : Interval blank adjacent (blank_terminates adjacent)) :
    FirstReturn blank adjacent adjacentEast adjacentWest 0 ∧
      IntervalOrbit blank adjacent (blank_terminates adjacent)
        ((matching blank adjacent (blank_terminates adjacent)).edge adjacentEast) J := by
  refine ⟨adjacent_empty_segment blank, ?_⟩
  apply (interval_orbit_iff_connected blank adjacent (blank_terminates adjacent) _ J).mpr
  exact (computed_component_classification adjacent (fun _ => (0 : Fin 1))
    (by decide) (by decide) _ _).mpr rfl

/-- Equal cell coordinates do not collapse the two affected curves or their native orbits. -/
theorem shared_cell_distinct_interval_orbits :
    (origin .north).cell = (origin .south).cell ∧
    intervalOrbitClass sharedOld single shared_terminates
      (intervalOfEntry sharedOld single shared_terminates Examples.singleNorthEntry) ≠
    intervalOrbitClass sharedOld single shared_terminates
      (intervalOfEntry sharedOld single shared_terminates Examples.singleSouthEntry) ∧
    (intervalOrbitReconstructionBijection sharedOld single shared_terminates).toFun
      (intervalOrbitClass sharedOld single shared_terminates
        (intervalOfEntry sharedOld single shared_terminates Examples.singleNorthEntry)) ≠
    (intervalOrbitReconstructionBijection sharedOld single shared_terminates).toFun
      (intervalOrbitClass sharedOld single shared_terminates
        (intervalOfEntry sharedOld single shared_terminates Examples.singleSouthEntry)) := by
  have hn : intervalEnd sharedOld single shared_terminates
      (intervalOfEntry sharedOld single shared_terminates Examples.singleNorthEntry) =
        Examples.singleNorthEntry := intervalEntry_of_entry _ _ _ _
  have hs : intervalEnd sharedOld single shared_terminates
      (intervalOfEntry sharedOld single shared_terminates Examples.singleSouthEntry) =
        Examples.singleSouthEntry := intervalEntry_of_entry _ _ _ _
  have different : (intervalOrbitReconstructionBijection sharedOld single shared_terminates).toFun
      (intervalOrbitClass sharedOld single shared_terminates
        (intervalOfEntry sharedOld single shared_terminates Examples.singleNorthEntry)) ≠
    (intervalOrbitReconstructionBijection sharedOld single shared_terminates).toFun
      (intervalOrbitClass sharedOld single shared_terminates
        (intervalOfEntry sharedOld single shared_terminates Examples.singleSouthEntry)) := by
    rw [interval_reconstruction_class, interval_reconstruction_class, hn, hs]
    intro he
    exact shared_curves_distinct (congrArg Subtype.val he)
  exact ⟨rfl, fun he => different (congrArg
    (intervalOrbitReconstructionBijection sharedOld single shared_terminates).toFun he), different⟩

end TurmiteLean.Phase2.OrbitExamples
