import TurmiteLean.Phase2.IntervalBoundingBox
import TurmiteLean.Phase2.OrbitReconstructionExamples
import TurmiteLean.BoundingBoxCounterexamples

namespace TurmiteLean.Phase2.BoxExamples
open SegmentExtraction BoundingBox GeometricExamples ReconstructionExamples
open BoundingBoxExamples BoundingBoxCounterexamples

/-- A native label at a port, retaining the independently defined interval quotient. -/
noncomputable def portOrbit (T : Configuration) (F : ExchangedCells) (h : Terminates T F)
    (p : F.Port) : IntervalOrbitClass T F h := intervalOrbitClass T F h ((matching T F h).edge p)

theorem all_orbit_boxes (T : Configuration) (F : ExchangedCells) (h : Terminates T F)
    (expected : Interval T F h → OptionalBox)
    (boxes : ∀ I, orbitBox T F h (intervalOrbitClass T F h I) = expected I)
    (O : IntervalOrbitClass T F h) :
    ∃ I, InOrbit T F h O I ∧ orbitBox T F h O = expected I := by
  obtain ⟨I,hi⟩ := orbit_has_interval T F h O
  exact ⟨I,hi,(congrArg (orbitBox T F h) hi).symm.trans (boxes I)⟩

theorem empty_orbits_and_curves (T : Configuration) :
    (∀ _O : IntervalOrbitClass T GeometricExamples.empty (empty_terminates T), False) ∧
      (∀ _C : GeometricExamples.empty.AffectedComponents (GeometricExamples.empty.switchConfiguration T), False) :=
  OrbitExamples.empty_no_orbits_or_affected_curves T

theorem empty_orbit_boxes (T : Configuration)
    (O : IntervalOrbitClass T GeometricExamples.empty (empty_terminates T)) :
    orbitBox T GeometricExamples.empty (empty_terminates T) O = BoundingBox.empty :=
  False.elim ((empty_orbits_and_curves T).1 O)

theorem single_orbit_boxes (O : IntervalOrbitClass blank single (blank_terminates single)) :
    orbitBox blank single (blank_terminates single) O = joinedBox :=
  (orbit_box_skeletonBox blank single (blank_terminates single) O).trans (single_skeleton_boxes _)

theorem adjacent_orbit_boxes (O : IntervalOrbitClass blank adjacent (blank_terminates adjacent)) :
    orbitBox blank adjacent (blank_terminates adjacent) O = adjacentBox :=
  (orbit_box_skeletonBox blank adjacent (blank_terminates adjacent) O).trans (adjacent_skeleton_boxes _)

theorem separated_orbit_boxes (I : Interval blank separated (blank_terminates separated)) :
    orbitBox blank separated (blank_terminates separated) (intervalOrbitClass blank separated (blank_terminates separated) I) =
      around (intervalEnd blank separated (blank_terminates separated) I).val.cell.val.1 := by
  rw [orbit_box_curveBox, interval_reconstruction_class]
  exact separated_boxes _

theorem separated_port_boxes (p : separated.Port) :
    orbitBox blank separated (blank_terminates separated) (portOrbit blank separated (blank_terminates separated) p) =
      around p.cell.val.1 := by
  rw [portOrbit, orbit_box_edge_curve]
  exact separated_boxes p

theorem separated_all_orbit_boxes (O : IntervalOrbitClass blank separated (blank_terminates separated)) :
    ∃ I, InOrbit blank separated (blank_terminates separated) O I ∧
      orbitBox blank separated (blank_terminates separated) O =
        around (intervalEnd blank separated (blank_terminates separated) I).val.cell.val.1 :=
  all_orbit_boxes blank separated (blank_terminates separated) _ separated_orbit_boxes O

def secondSeparated : separated.Port := indexedPort separated ⟨1,by decide⟩ 0

theorem separated_two_distinct_boxes :
    orbitBox blank separated (blank_terminates separated) (portOrbit blank separated (blank_terminates separated) firstSeparated) = around 0 ∧
    orbitBox blank separated (blank_terminates separated) (portOrbit blank separated (blank_terminates separated) secondSeparated) = around 4 ∧
    portOrbit blank separated (blank_terminates separated) firstSeparated ≠
      portOrbit blank separated (blank_terminates separated) secondSeparated := by
  have h0 : orbitBox blank separated (blank_terminates separated)
      (portOrbit blank separated (blank_terminates separated) firstSeparated) = around 0 := separated_port_boxes _
  have h4 : orbitBox blank separated (blank_terminates separated)
      (portOrbit blank separated (blank_terminates separated) secondSeparated) = around 4 := separated_port_boxes _
  refine ⟨h0,h4,?_⟩
  intro he
  have hb := congrArg (orbitBox blank separated (blank_terminates separated)) he
  rw [h0,h4] at hb
  exact (by decide : around 0 ≠ around 4) hb

theorem cluster_orbit_boxes (I : Interval blank clusters (blank_terminates clusters)) :
    orbitBox blank clusters (blank_terminates clusters) (intervalOrbitClass blank clusters (blank_terminates clusters) I) =
      clusterBox (intervalEnd blank clusters (blank_terminates clusters) I).val := by
  rw [orbit_box_curveBox, interval_reconstruction_class]
  exact cluster_boxes _

theorem cluster_port_boxes (p : clusters.Port) :
    orbitBox blank clusters (blank_terminates clusters) (portOrbit blank clusters (blank_terminates clusters) p) = clusterBox p := by
  rw [portOrbit, orbit_box_edge_curve]
  exact cluster_boxes p

theorem cluster_all_orbit_boxes (O : IntervalOrbitClass blank clusters (blank_terminates clusters)) :
    ∃ I, InOrbit blank clusters (blank_terminates clusters) O I ∧
      orbitBox blank clusters (blank_terminates clusters) O =
        clusterBox (intervalEnd blank clusters (blank_terminates clusters) I).val :=
  all_orbit_boxes blank clusters (blank_terminates clusters) _ cluster_orbit_boxes O

def clusterLeft : clusters.Port := indexedPort clusters ⟨0,by decide⟩ 0
def clusterMiddle : clusters.Port := indexedPort clusters ⟨2,by decide⟩ 0
def clusterRight : clusters.Port := indexedPort clusters ⟨3,by decide⟩ 0

theorem cluster_three_boxes :
    orbitBox blank clusters (blank_terminates clusters) (portOrbit blank clusters (blank_terminates clusters) clusterLeft) = adjacentBox ∧
    orbitBox blank clusters (blank_terminates clusters) (portOrbit blank clusters (blank_terminates clusters) clusterMiddle) = around 4 ∧
    orbitBox blank clusters (blank_terminates clusters) (portOrbit blank clusters (blank_terminates clusters) clusterRight) = around 8 := by
  rw [cluster_port_boxes,cluster_port_boxes,cluster_port_boxes]
  decide

theorem cluster_three_distinct_orbits :
    portOrbit blank clusters (blank_terminates clusters) clusterLeft ≠ portOrbit blank clusters (blank_terminates clusters) clusterMiddle ∧
    portOrbit blank clusters (blank_terminates clusters) clusterLeft ≠ portOrbit blank clusters (blank_terminates clusters) clusterRight ∧
    portOrbit blank clusters (blank_terminates clusters) clusterMiddle ≠ portOrbit blank clusters (blank_terminates clusters) clusterRight := by
  have h0 := cluster_three_boxes.1
  have h4 := cluster_three_boxes.2.1
  have h8 := cluster_three_boxes.2.2
  constructor
  · intro he
    have hb := congrArg (orbitBox blank clusters (blank_terminates clusters)) he
    rw [h0,h4] at hb
    exact (by decide : adjacentBox ≠ around 4) hb
  constructor
  · intro he
    have hb := congrArg (orbitBox blank clusters (blank_terminates clusters)) he
    rw [h0,h8] at hb
    exact (by decide : adjacentBox ≠ around 8) hb
  · intro he
    have hb := congrArg (orbitBox blank clusters (blank_terminates clusters)) he
    rw [h4,h8] at hb
    exact (by decide : around 4 ≠ around 8) hb

theorem shared_orbit_boxes (I : Interval sharedOld single shared_terminates) :
    orbitBox sharedOld single shared_terminates (intervalOrbitClass sharedOld single shared_terminates I) =
      sharedBox (intervalEnd sharedOld single shared_terminates I).val.side := by
  rw [orbit_box_curveBox, interval_reconstruction_class]
  exact shared_boxes _

theorem shared_port_boxes (p : single.Port) :
    orbitBox sharedOld single shared_terminates (portOrbit sharedOld single shared_terminates p) = sharedBox p.side := by
  rw [portOrbit, orbit_box_edge_curve]
  exact shared_boxes p

theorem shared_all_orbit_boxes (O : IntervalOrbitClass sharedOld single shared_terminates) :
    ∃ I, InOrbit sharedOld single shared_terminates O I ∧
      orbitBox sharedOld single shared_terminates O = sharedBox (intervalEnd sharedOld single shared_terminates I).val.side :=
  all_orbit_boxes sharedOld single shared_terminates _ shared_orbit_boxes O

theorem shared_two_distinct_orbit_boxes :
    orbitBox sharedOld single shared_terminates (portOrbit sharedOld single shared_terminates (origin .north)) = northBox ∧
    orbitBox sharedOld single shared_terminates (portOrbit sharedOld single shared_terminates (origin .south)) = southBox ∧
    portOrbit sharedOld single shared_terminates (origin .north) ≠ portOrbit sharedOld single shared_terminates (origin .south) := by
  have hn : orbitBox sharedOld single shared_terminates
      (portOrbit sharedOld single shared_terminates (origin .north)) = northBox := shared_port_boxes _
  have hs : orbitBox sharedOld single shared_terminates
      (portOrbit sharedOld single shared_terminates (origin .south)) = southBox := shared_port_boxes _
  refine ⟨hn,hs,?_⟩
  intro he
  have hb := congrArg (orbitBox sharedOld single shared_terminates) he
  rw [hn,hs] at hb
  exact (by decide : northBox ≠ southBox) hb

/-- The archived far-away empty segment contributes no raw point or box. -/
theorem far_empty_interval_shortcut :
    intervalBox blank farAdjacent (blank_terminates farAdjacent)
      ((matching blank farAdjacent (blank_terminates farAdjacent)).edge farEast) = BoundingBox.empty ∧
    (∀ c, ¬ IntervalSupport blank farAdjacent (blank_terminates farAdjacent)
      ((matching blank farAdjacent (blank_terminates farAdjacent)).edge farEast) c) ∧
    orbitBox blank farAdjacent (blank_terminates farAdjacent) (portOrbit blank farAdjacent (blank_terminates farAdjacent) farEast) = farBox ∧
    OrbitExchangedSupport blank farAdjacent (blank_terminates farAdjacent)
      (portOrbit blank farAdjacent (blank_terminates farAdjacent) farEast) (10,0) ∧
    hull (orbitBox blank farAdjacent (blank_terminates farAdjacent) (portOrbit blank farAdjacent (blank_terminates farAdjacent) farEast))
      (point (0,0)) ≠ orbitBox blank farAdjacent (blank_terminates farAdjacent) (portOrbit blank farAdjacent (blank_terminates farAdjacent) farEast) := by
  refine ⟨interval_empty_box blank farAdjacent (blank_terminates farAdjacent) far_empty rfl,
    fun c => interval_empty_support blank farAdjacent (blank_terminates farAdjacent) far_empty rfl c, ?_,
    orbit_exchanged_support_port blank farAdjacent (blank_terminates farAdjacent) farEast, ?_⟩
  · exact (orbit_box_edge_curve blank farAdjacent (blank_terminates farAdjacent) farEast).trans far_curve_box
  · rw [portOrbit, orbit_box_edge_curve]
    exact empty_origin_shortcut_wrong.2

noncomputable def squareOrbit : IntervalOrbitClass squareOld square square_terminates :=
  portOrbit squareOld square square_terminates squareNorth

theorem square_interval_empty (I : Interval squareOld square square_terminates)
    (member : InOrbit squareOld square square_terminates squareOrbit I) :
    intervalBox squareOld square square_terminates I = BoundingBox.empty := by
  have hs := (inOrbit_iff_segmentIn squareOld square square_terminates squareOrbit I).mp member
  have he : intervalOrbitComponent squareOld square square_terminates squareOrbit = squareComponent :=
    interval_endpoint_component squareOld square square_terminates _ squareNorth rfl
  rw [he] at hs
  exact square_segment_empty _ hs

theorem square_orbit_segment_support_empty (c : Cell) :
    ¬ OrbitSegmentSupport squareOld square square_terminates squareOrbit c := by
  rintro ⟨I,hi,hc⟩
  have bound := (interval_box_exact squareOld square square_terminates I).1 c hc
  rw [square_interval_empty I hi] at bound
  exact bound

theorem square_segment_hull_empty (intervals : List (Interval squareOld square square_terminates)) :
    orbitSegmentBoxOn squareOld square square_terminates squareOrbit intervals = BoundingBox.empty := by
  have each (I : Interval squareOld square square_terminates) :
      orbitIntervalContribution squareOld square square_terminates squareOrbit I = BoundingBox.empty := by
    classical
    unfold orbitIntervalContribution
    split
    · exact square_interval_empty I (by assumption)
    · rfl
  induction intervals with
  | nil => rfl
  | cons I intervals ih =>
    change hull (orbitIntervalContribution squareOld square square_terminates squareOrbit I)
      (orbitSegmentBoxOn squareOld square square_terminates squareOrbit intervals) = _
    rw [each,ih,hull_empty_left]

theorem square_exchanged_support_reconstructs (c : Cell) :
    OrbitSupport squareOld square square_terminates squareOrbit c ↔
      OrbitExchangedSupport squareOld square square_terminates squareOrbit c := by
  constructor
  · rintro (hc | hc)
    · exact False.elim (square_orbit_segment_support_empty c hc)
    · exact hc
  · exact Or.inr

theorem square_native_box : orbitBox squareOld square square_terminates squareOrbit = northBox :=
  (orbit_box_edge_curve squareOld square square_terminates squareNorth).trans square_curve_box

theorem omitted_exchanged_cells_native_wrong (intervals : List (Interval squareOld square square_terminates)) :
    orbitSegmentBoxOn squareOld square square_terminates squareOrbit intervals = BoundingBox.empty ∧
      orbitBox squareOld square square_terminates squareOrbit ≠ BoundingBox.empty :=
  ⟨square_segment_hull_empty intervals, orbit_box_nonempty squareOld square square_terminates squareOrbit⟩

theorem all_exchanged_cells_native_wrong :
    hull (orbitBox blank separated (blank_terminates separated) (portOrbit blank separated (blank_terminates separated) firstSeparated))
      (ofCells separated.cells) ≠
        orbitBox blank separated (blank_terminates separated) (portOrbit blank separated (blank_terminates separated) firstSeparated) := by
  rw [portOrbit, orbit_box_edge_curve]
  exact all_exchanged_cells_wrong

theorem separated_other_cell_excluded :
    ¬ OrbitExchangedSupport blank separated (blank_terminates separated)
      (portOrbit blank separated (blank_terminates separated) firstSeparated) (4,0) := by
  intro hc
  have bound := (orbit_box_exact blank separated (blank_terminates separated) _).1 (4,0) (Or.inr hc)
  rw [separated_two_distinct_boxes.1] at bound
  change ((-1 : Int) ≤ 4 ∧ 4 ≤ 1 ∧ (-1 : Int) ≤ 0 ∧ 0 ≤ 1) at bound
  omega

theorem shared_cell_distinct_native_supports :
    portOrbit sharedOld single shared_terminates (origin .north) ≠ portOrbit sharedOld single shared_terminates (origin .south) ∧
    OrbitExchangedSupport sharedOld single shared_terminates (portOrbit sharedOld single shared_terminates (origin .north)) (0,0) ∧
    OrbitExchangedSupport sharedOld single shared_terminates (portOrbit sharedOld single shared_terminates (origin .south)) (0,0) ∧
    (single.switchConfiguration sharedOld).arc (single.global (origin .north)) ≠
      (single.switchConfiguration sharedOld).arc (single.global (origin .south)) :=
  ⟨shared_two_distinct_orbit_boxes.2.2,
    orbit_exchanged_support_port sharedOld single shared_terminates (origin .north),
    orbit_exchanged_support_port sharedOld single shared_terminates (origin .south), same_cell_distinct_arcs.1⟩

end TurmiteLean.Phase2.BoxExamples
