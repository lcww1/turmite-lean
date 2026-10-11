import TurmiteLean.BoundingBoxReconstruction
import TurmiteLean.ReconstructionExamples

namespace TurmiteLean.BoundingBoxExamples
open BoundingBox SegmentExtraction Reconstruction GeometricSupport BoundingBoxReconstruction
open GeometricExamples ReconstructionExamples
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

/-- Independent enumeration along the actual NEW tiling, retaining internal arc identities. -/
def actualArcs (T : Configuration) (r : LatticeHalfEdge) (n : Nat) : List T.Arc :=
  (List.range n).map (fun j => T.arc (T.curveGraph.power j r)) ++
  (List.range n).map (fun j => T.arc (T.curveGraph.power j (cross r)))

def actualCells (T : Configuration) (r : LatticeHalfEdge) (n : Nat) : List Cell :=
  (actualArcs T r n).map T.arcCell

/-- The independent finite arc enumeration is exact, not just a box computation. -/
theorem actualArcs_exact (T : Configuration) (r : LatticeHalfEdge) (n : Nat) (pos : 0 < n)
    (period : T.curveGraph.power n r = r) (reversePeriod : T.curveGraph.power n (cross r) = cross r)
    (a : T.Arc) : T.CurveArcs (T.curveComponent r) a ↔ a ∈ actualArcs T r n := by
  constructor
  · induction a using Quotient.inductionOn with
    | h s =>
      intro ha
      have hc : T.CurveConnected r s := Quotient.exact ha.symm
      change T.curveGraph.Connected r s at hc
      rw [T.curveGraph.connected_iff_two_orbits] at hc
      change T.curveGraph.Orbit r s ∨ T.curveGraph.Orbit (cross r) s at hc
      rw [T.curveGraph.orbit_iff_period_representatives pos period,
        T.curveGraph.orbit_iff_period_representatives pos reversePeriod] at hc
      rcases hc with ⟨i,hi⟩ | ⟨i,hi⟩
      · exact List.mem_append.mpr (Or.inl (List.mem_map.mpr
          ⟨i.val,List.mem_range.mpr i.isLt,congrArg T.arc hi⟩))
      · exact List.mem_append.mpr (Or.inr (List.mem_map.mpr
          ⟨i.val,List.mem_range.mpr i.isLt,congrArg T.arc hi⟩))
  · intro ha
    rcases List.mem_append.mp ha with ha | ha
    · obtain ⟨j,_,rfl⟩ := List.mem_map.mp ha
      apply Quotient.sound (s := T.curveGraph.componentSetoid)
      exact T.curveGraph.connected_symm (T.curveGraph.connected_power r j)
    · obtain ⟨j,_,rfl⟩ := List.mem_map.mp ha
      apply Quotient.sound (s := T.curveGraph.componentSetoid)
      exact T.curveGraph.connected_symm (T.curveGraph.connected_trans
        (AlternatingGraph.Connected.refl (G := T.curveGraph) r).segment
        (T.curveGraph.connected_power (cross r) j))

theorem actualCells_exact (T : Configuration) (r : LatticeHalfEdge) (n : Nat) (pos : 0 < n)
    (period : T.curveGraph.power n r = r) (reversePeriod : T.curveGraph.power n (cross r) = cross r)
    (c : Cell) : T.CurveSupport (T.curveComponent r) c ↔ c ∈ actualCells T r n := by
  simp only [Configuration.CurveSupport,actualCells,List.mem_map]
  constructor
  · rintro ⟨a,ha,hc⟩; exact ⟨a,(actualArcs_exact T r n pos period reversePeriod a).mp ha,hc⟩
  · rintro ⟨a,ha,hc⟩; exact ⟨a,(actualArcs_exact T r n pos period reversePeriod a).mpr ha,hc⟩

theorem actual_box (T : Configuration) (F : ExchangedCells) (termination : Terminates T F)
    (p : F.Port) (n : Nat) (pos : 0 < n)
    (period : (F.switchConfiguration T).curveGraph.power n (F.global p) = F.global p)
    (reversePeriod : (F.switchConfiguration T).curveGraph.power n (cross (F.global p)) = cross (F.global p)) :
    curveBox T F termination (newComponent T F p) =
      ofCells (actualCells (F.switchConfiguration T) (F.global p) n) := by
  apply exact_unique (curveBox_exact T F termination _)
  have hx := ofCells_exact (actualCells (F.switchConfiguration T) (F.global p) n)
  have he := actualCells_exact (F.switchConfiguration T) (F.global p) n pos period reversePeriod
  exact ⟨fun c hc => hx.1 c ((he c).mp hc),fun d hd => hx.2 d (fun c hc => hd c ((he c).mpr hc))⟩

/-- Convenient exact rectangle constructors for concrete expected extrema. -/
def rect (xmin xmax ymin ymax : Int) (hx : xmin ≤ xmax) (hy : ymin ≤ ymax) : OptionalBox :=
  some ⟨xmin,xmax,ymin,ymax,hx,hy⟩
def joinedBox : OptionalBox := rect (-1) 1 (-1) 1 (by decide) (by decide)
def adjacentBox : OptionalBox := rect (-1) 2 (-1) 1 (by decide) (by decide)
def around (x : Int) : OptionalBox := rect (x-1) (x+1) (-1) 1 (by omega) (by decide)
def northBox : OptionalBox := rect 0 1 0 1 (by decide) (by decide)
def southBox : OptionalBox := rect (-1) 0 (-1) 0 (by decide) (by decide)

/-- No affected curve and hence no box is inserted when F is empty. -/
theorem empty_boxes (T : Configuration) (c : empty.AffectedComponents (empty.switchConfiguration T)) :
    curveBox T empty (empty_terminates T) c = BoundingBox.empty :=
  False.elim (empty_affected_elim T c)

/-- One reusable checked computation on the actual new tiling, for every geometric port. -/
theorem blank_boxes (F : ExchangedCells) (expected : F.Port → OptionalBox)
    (periods : ∀ i s,
      (F.switchConfiguration blank).curveGraph.power 24 (F.global (indexedPort F i s)) = F.global (indexedPort F i s) ∧
      (F.switchConfiguration blank).curveGraph.power 24 (cross (F.global (indexedPort F i s))) = cross (F.global (indexedPort F i s)))
    (boxes : ∀ i s, ofCells (actualCells (F.switchConfiguration blank) (F.global (indexedPort F i s)) 24) = expected (indexedPort F i s))
    (p : F.Port) : curveBox blank F (blank_terminates F) (newComponent blank F p) = expected p := by
  obtain ⟨i,s,rfl⟩ := indexed_port_cover F p
  rw [actual_box blank F (blank_terminates F) _ 24 (by decide) (periods i s).1 (periods i s).2]
  exact boxes i s

theorem single_boxes (p : single.Port) :
    curveBox blank single (blank_terminates single) (newComponent blank single p) = joinedBox :=
  blank_boxes single (fun _ => joinedBox) (by decide) (by decide) p

theorem adjacent_boxes (p : adjacent.Port) :
    curveBox blank adjacent (blank_terminates adjacent) (newComponent blank adjacent p) = adjacentBox :=
  blank_boxes adjacent (fun _ => adjacentBox) (by decide) (by decide) p

theorem separated_boxes (p : separated.Port) :
    curveBox blank separated (blank_terminates separated) (newComponent blank separated p) = around p.cell.val.1 :=
  blank_boxes separated (fun p => around p.cell.val.1) (by decide) (by decide) p

def clusterBox (p : clusters.Port) : OptionalBox := if p.cell.val.1 < 2 then adjacentBox else around p.cell.val.1

theorem cluster_boxes (p : clusters.Port) :
    curveBox blank clusters (blank_terminates clusters) (newComponent blank clusters p) = clusterBox p :=
  blank_boxes clusters clusterBox (by decide) (by decide) p

def sharedBox (s : Side) : OptionalBox := match s with
  | .north | .east => northBox
  | .south | .west => southBox

theorem shared_boxes (p : single.Port) :
    curveBox sharedOld single shared_terminates (newComponent sharedOld single p) = sharedBox p.side := by
  have per : ∀ i s,
      (single.switchConfiguration sharedOld).curveGraph.power 4 (single.global (indexedPort single i s)) = single.global (indexedPort single i s) ∧
      (single.switchConfiguration sharedOld).curveGraph.power 4 (cross (single.global (indexedPort single i s))) = cross (single.global (indexedPort single i s)) := by decide
  have boxes : ∀ i s, ofCells (actualCells (single.switchConfiguration sharedOld) (single.global (indexedPort single i s)) 4) = sharedBox (indexedPort single i s).side := by decide
  obtain ⟨i,s,rfl⟩ := indexed_port_cover single p
  rw [actual_box sharedOld single shared_terminates _ 4 (by decide) (per i s).1 (per i s).2]
  exact boxes i s

/-- Each example's independent actual-arc box equals its B2 reconstructed skeleton box. -/
theorem skeleton_example_box (T : Configuration) (F : ExchangedCells) (termination : Terminates T F)
    (p : F.Port) (ports : List F.Port) (covers : ∀ q, q ∈ ports) :
    reconstructedBox T F termination ((GeometricSkeleton.graph T F termination).component p) ports =
      curveBox T F termination (newComponent T F p) :=
  (bounding_box_reconstruction_on T F termination _ ports covers).symm

theorem empty_skeleton_boxes (T : Configuration)
    (C : (GeometricSkeleton.graph T empty (empty_terminates T)).Component) :
    skeletonBox T empty (empty_terminates T) C = BoundingBox.empty :=
  False.elim (empty_skeleton_elim T C)

theorem single_skeleton_boxes
    (C : (GeometricSkeleton.graph blank single (blank_terminates single)).Component) :
    skeletonBox blank single (blank_terminates single) C = joinedBox := by
  induction C using Quotient.inductionOn with
  | h p =>
    change skeletonBox blank single (blank_terminates single)
      ((GeometricSkeleton.graph blank single (blank_terminates single)).component p) = joinedBox
    rw [← bounding_box_reconstruction,reconstruction_port]
    exact single_boxes p

theorem adjacent_skeleton_boxes
    (C : (GeometricSkeleton.graph blank adjacent (blank_terminates adjacent)).Component) :
    skeletonBox blank adjacent (blank_terminates adjacent) C = adjacentBox := by
  induction C using Quotient.inductionOn with
  | h p =>
    change skeletonBox blank adjacent (blank_terminates adjacent)
      ((GeometricSkeleton.graph blank adjacent (blank_terminates adjacent)).component p) = adjacentBox
    rw [← bounding_box_reconstruction,reconstruction_port]
    exact adjacent_boxes p

theorem separated_skeleton_boxes (p : separated.Port) :
    skeletonBox blank separated (blank_terminates separated)
      ((GeometricSkeleton.graph blank separated (blank_terminates separated)).component p) = around p.cell.val.1 := by
  rw [← bounding_box_reconstruction,reconstruction_port]
  exact separated_boxes p

theorem cluster_skeleton_boxes (p : clusters.Port) :
    skeletonBox blank clusters (blank_terminates clusters)
      ((GeometricSkeleton.graph blank clusters (blank_terminates clusters)).component p) = clusterBox p := by
  rw [← bounding_box_reconstruction,reconstruction_port]
  exact cluster_boxes p

theorem shared_skeleton_boxes (p : single.Port) :
    skeletonBox sharedOld single shared_terminates
      ((GeometricSkeleton.graph sharedOld single shared_terminates).component p) = sharedBox p.side := by
  rw [← bounding_box_reconstruction,reconstruction_port]
  exact shared_boxes p

/-- Port coverage makes the displayed six classifications exhaustive over affected curves. -/
theorem all_affected_boxes (T : Configuration) (F : ExchangedCells) (termination : Terminates T F)
    (expected : F.Port → OptionalBox)
    (boxes : ∀ p, curveBox T F termination (newComponent T F p) = expected p)
    (c : F.AffectedComponents (F.switchConfiguration T)) :
    ∃ p : F.Port, newComponent T F p = c ∧ curveBox T F termination c = expected p := by
  obtain ⟨p,hp⟩ := c.property
  have he : newComponent T F p = c := Subtype.ext hp
  exact ⟨p,he,he ▸ boxes p⟩
end TurmiteLean.BoundingBoxExamples
