import TurmiteLean.ReconstructionBijection
import TurmiteLean.UnaffectedComponents
import TurmiteLean.GeometricExamples
import TurmiteLean.Examples

namespace TurmiteLean.ReconstructionExamples
open GeometricExamples SegmentExtraction Reconstruction ReconstructionConnectivity

theorem empty_skeleton_elim (T : Configuration)
    (c : (GeometricSkeleton.graph T empty (empty_terminates T)).Component) : False := by
  induction c using Quotient.inductionOn with
  | h p => simpa [empty,ExchangedCells.Contains] using p.cell.property
theorem empty_affected_elim (T : Configuration)
    (c : empty.AffectedComponents (empty.switchConfiguration T)) : False := by
  obtain ⟨p,_⟩ := affected_component_has_port T empty c
  simpa [empty,ExchangedCells.Contains] using p.cell.property
theorem empty_component_counts (T : Configuration) :
    HasCardinality (GeometricSkeleton.graph T empty (empty_terminates T)).Component 0 ∧
      HasCardinality (empty.AffectedComponents (empty.switchConfiguration T)) 0 := by
  exact ⟨⟨⟨fun c => False.elim (empty_skeleton_elim T c),
      fun i => False.elim (by have := i.isLt; omega),
      fun c => False.elim (empty_skeleton_elim T c),
      fun i => False.elim (by have := i.isLt; omega)⟩⟩,
    ⟨⟨fun c => False.elim (empty_affected_elim T c),
      fun i => False.elim (by have := i.isLt; omega),
      fun c => False.elim (empty_affected_elim T c),
      fun i => False.elim (by have := i.isLt; omega)⟩⟩⟩

/-- Computable bounded search along the actual blank-tiling trajectory. -/
def firstHit (F : ExchangedCells) (p : F.Port) : Nat :=
  if F.Contains (trajectory blank (F.global p) 0).cell then 0 else
  if F.Contains (trajectory blank (F.global p) 1).cell then 1 else
  if F.Contains (trajectory blank (F.global p) 2).cell then 2 else 3
theorem firstHit_hits (F : ExchangedCells) (p : F.Port) :
    F.Contains (trajectory blank (F.global p) (firstHit F p)).cell := by
  unfold firstHit
  split
  · assumption
  · split
    · assumption
    · split
      · assumption
      · rw [blank_trajectory_three,Configuration.internal_cell]
        exact p.cell.property
theorem firstHit_min (F : ExchangedCells) (p : F.Port) (k : Nat) (hk : k < firstHit F p) :
    ¬ F.Contains (trajectory blank (F.global p) k).cell := by
  unfold firstHit at hk
  split at hk
  · omega
  · split at hk
    · have he : k = 0 := by omega
      subst k; assumption
    · split at hk
      · have he : k = 0 ∨ k = 1 := by omega
        rcases he with rfl | rfl <;> assumption
      · have he : k = 0 ∨ k = 1 ∨ k = 2 := by omega
        rcases he with rfl | rfl | rfl <;> assumption
def computedEndpoint (F : ExchangedCells) (p : F.Port) : F.Port :=
  let r := trajectory blank (F.global p) (firstHit F p)
  ⟨⟨r.cell,firstHit_hits F p⟩,r.side⟩
theorem computed_firstReturn (F : ExchangedCells) (p : F.Port) :
    FirstReturn blank F p (computedEndpoint F p) (firstHit F p) :=
  ⟨rfl,firstHit_min F p⟩
theorem computed_matches_extraction (F : ExchangedCells) (p : F.Port) :
    (matching blank F (blank_terminates F)).mate p = computedEndpoint F p :=
  (segment_endpoint_iff blank F (blank_terminates F) _ _).mp ⟨_,computed_firstReturn F p⟩

instance portDecidableEq (F : ExchangedCells) : DecidableEq F.Port :=
  inferInstanceAs (DecidableEq (HalfEdge {c : Cell // F.Contains c}))
def indexedPort (F : ExchangedCells) (i : Fin F.size) (s : Fin 4) : F.Port :=
  ⟨⟨F.cells[i.val]'i.isLt,List.getElem_mem i.isLt⟩,Side.enumeration.invFun s⟩
theorem indexed_port_cover (F : ExchangedCells) (p : F.Port) :
    ∃ i s, p = indexedPort F i s := by
  obtain ⟨⟨c,hc⟩,s⟩ := p
  obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp hc
  refine ⟨⟨i,hi⟩,Side.enumeration.toFun s,?_⟩
  apply F.global_injective
  simp [indexedPort,ExchangedCells.global,Side.enumeration.left_inv]
  exact he.symm

/-- Computation uses the geometric first return, never a supplied abstract matching. -/
def computedPower (F : ExchangedCells) : Nat → F.Port → F.Port
  | 0,p => p
  | n+1,p => computedEndpoint F (GeometricSkeleton.repairingMate blank F (computedPower F n p))
theorem power_computed (F : ExchangedCells) (n : Nat) (p : F.Port) :
    (GeometricSkeleton.graph blank F (blank_terminates F)).power n p = computedPower F n p := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [AlternatingGraph.power_succ]
    change (matching blank F (blank_terminates F)).mate
      (GeometricSkeleton.repairingMate blank F
        ((GeometricSkeleton.graph blank F (blank_terminates F)).power n p)) = _
    rw [computed_matches_extraction,ih]
    rfl

def ComputedConnected (F : ExchangedCells) (p q : F.Port) : Prop :=
  (∃ i : Fin 4, computedPower F i.val p = q) ∨
    (∃ i : Fin 4, computedPower F i.val (computedEndpoint F p) = q)
instance computedConnectedDecidable (F : ExchangedCells) (p q : F.Port) :
    Decidable (ComputedConnected F p q) :=
  inferInstanceAs (Decidable ((∃ i : Fin 4, computedPower F i.val p = q) ∨
    (∃ i : Fin 4, computedPower F i.val (computedEndpoint F p) = q)))

theorem computed_component_classification (F : ExchangedCells) (label : F.Port → Fin n)
    (period : ∀ i s, computedPower F 4 (indexedPort F i s) = indexedPort F i s)
    (members : ∀ i s j t,
      ComputedConnected F (indexedPort F i s) (indexedPort F j t) ↔
        label (indexedPort F i s) = label (indexedPort F j t)) (p q : F.Port) :
    (GeometricSkeleton.graph blank F (blank_terminates F)).Connected p q ↔ label p = label q := by
  have periodAll (p : F.Port) :
      (GeometricSkeleton.graph blank F (blank_terminates F)).power 4 p = p := by
    obtain ⟨i,s,rfl⟩ := indexed_port_cover F p
    rw [power_computed]
    exact period i s
  have orbitCompute (p q : F.Port) :
      (GeometricSkeleton.graph blank F (blank_terminates F)).Orbit p q ↔
        ∃ i : Fin 4, computedPower F i.val p = q := by
    rw [(GeometricSkeleton.graph blank F (blank_terminates F)).orbit_iff_period_representatives
      (by decide) (periodAll p) q]
    simp only [power_computed]
  rw [(GeometricSkeleton.graph blank F (blank_terminates F)).connected_iff_two_orbits,
    orbitCompute,orbitCompute]
  change ((∃ i : Fin 4, computedPower F i.val p = q) ∨
    (∃ i : Fin 4, computedPower F i.val ((matching blank F (blank_terminates F)).mate p) = q)) ↔ _
  rw [computed_matches_extraction]
  obtain ⟨i,s,rfl⟩ := indexed_port_cover F p
  obtain ⟨j,t,rfl⟩ := indexed_port_cover F q
  exact members i s j t

def separatedLabel (p : separated.Port) : Fin 2 := if p.cell.val.1 = 0 then 0 else 1
def clusterLabel (p : clusters.Port) : Fin 3 :=
  if p.cell.val.1 < 2 then 0 else if p.cell.val.1 = 4 then 1 else 2

noncomputable def singleComponentBijection :
    Bijection (GeometricSkeleton.graph blank single (blank_terminates single)).Component (Fin 1) :=
  Examples.quotientClassification
    (GeometricSkeleton.graph blank single (blank_terminates single)).componentSetoid
    (fun _ => 0) (fun _ => origin .north)
    (computed_component_classification single (fun _ => 0) (by decide) (by decide)) (by decide)

noncomputable def adjacentComponentBijection :
    Bijection (GeometricSkeleton.graph blank adjacent (blank_terminates adjacent)).Component (Fin 1) :=
  Examples.quotientClassification
    (GeometricSkeleton.graph blank adjacent (blank_terminates adjacent)).componentSetoid
    (fun _ => 0) (fun _ => adjacentEast)
    (computed_component_classification adjacent (fun _ => 0) (by decide) (by decide)) (by decide)

noncomputable def separatedComponentBijection :
    Bijection (GeometricSkeleton.graph blank separated (blank_terminates separated)).Component (Fin 2) :=
  Examples.quotientClassification
    (GeometricSkeleton.graph blank separated (blank_terminates separated)).componentSetoid
    separatedLabel (fun i => indexedPort separated i 0)
    (computed_component_classification separated separatedLabel (by decide) (by decide)) (by decide)

noncomputable def clusterComponentBijection :
    Bijection (GeometricSkeleton.graph blank clusters (blank_terminates clusters)).Component (Fin 3) :=
  Examples.quotientClassification
    (GeometricSkeleton.graph blank clusters (blank_terminates clusters)).componentSetoid
    clusterLabel (fun i => indexedPort clusters
      (if i = 0 then ⟨0,by decide⟩ else if i = 1 then ⟨2,by decide⟩ else ⟨3,by decide⟩) 0)
    (computed_component_classification clusters clusterLabel (by decide) (by decide)) (by decide)

def sharedLabel (p : single.Port) : Fin 2 :=
  match p.side with | .north | .east => 0 | .south | .west => 1
theorem shared_component_classification (p q : single.Port) :
    (GeometricSkeleton.graph sharedOld single shared_terminates).Connected p q ↔
      sharedLabel p = sharedLabel q := by
  rw [shared_skeleton_two_ports]
  have members : ∀ i s j t,
      (indexedPort single j t = indexedPort single i s ∨
       indexedPort single j t =
         (GeometricSkeleton.repairingMatching sharedOld single).mate (indexedPort single i s)) ↔
        sharedLabel (indexedPort single i s) = sharedLabel (indexedPort single j t) := by decide
  obtain ⟨i,s,rfl⟩ := indexed_port_cover single p
  obtain ⟨j,t,rfl⟩ := indexed_port_cover single q
  exact members i s j t
noncomputable def sharedComponentBijection :
    Bijection (GeometricSkeleton.graph sharedOld single shared_terminates).Component (Fin 2) :=
  Examples.quotientClassification
    (GeometricSkeleton.graph sharedOld single shared_terminates).componentSetoid
    sharedLabel (fun i => if i = 0 then origin .north else origin .south)
    shared_component_classification (by decide)

theorem reconstruction_counts (T : Configuration) (F : ExchangedCells) (termination : Terminates T F)
    (e : Bijection (GeometricSkeleton.graph T F termination).Component (Fin n)) :
    HasCardinality (GeometricSkeleton.graph T F termination).Component n ∧
      HasCardinality (F.AffectedComponents (F.switchConfiguration T)) n :=
  ⟨⟨e⟩,⟨(reconstructionBijection T F termination).symm.trans e⟩⟩
theorem single_reconstruction_count :
    HasCardinality (GeometricSkeleton.graph blank single (blank_terminates single)).Component 1 ∧
      HasCardinality (single.AffectedComponents (single.switchConfiguration blank)) 1 :=
  reconstruction_counts blank single (blank_terminates single) singleComponentBijection
theorem adjacent_reconstruction_count :
    HasCardinality (GeometricSkeleton.graph blank adjacent (blank_terminates adjacent)).Component 1 ∧
      HasCardinality (adjacent.AffectedComponents (adjacent.switchConfiguration blank)) 1 :=
  reconstruction_counts blank adjacent (blank_terminates adjacent) adjacentComponentBijection
theorem separated_reconstruction_count :
    HasCardinality (GeometricSkeleton.graph blank separated (blank_terminates separated)).Component 2 ∧
      HasCardinality (separated.AffectedComponents (separated.switchConfiguration blank)) 2 :=
  reconstruction_counts blank separated (blank_terminates separated) separatedComponentBijection
theorem cluster_reconstruction_count :
    HasCardinality (GeometricSkeleton.graph blank clusters (blank_terminates clusters)).Component 3 ∧
      HasCardinality (clusters.AffectedComponents (clusters.switchConfiguration blank)) 3 :=
  reconstruction_counts blank clusters (blank_terminates clusters) clusterComponentBijection
theorem shared_reconstruction_count :
    HasCardinality (GeometricSkeleton.graph sharedOld single shared_terminates).Component 2 ∧
      HasCardinality (single.AffectedComponents (single.switchConfiguration sharedOld)) 2 :=
  reconstruction_counts sharedOld single shared_terminates sharedComponentBijection

theorem adjacent_empty_new_connection :
    (adjacent.switchConfiguration blank).CurveConnected
      (adjacent.global adjacentEast) (adjacent.global adjacentWest) := by
  apply surviving_connected_new blank adjacent
  exact firstReturn_connected blank adjacent (adjacent_empty_segment blank)

/-- One parallel-edge component is one new curve; the example has two such curves in total. -/
theorem shared_one_curve (p q : single.Port) :
    (single.switchConfiguration sharedOld).CurveConnected (single.global p) (single.global q) ↔
      q = p ∨ q = (GeometricSkeleton.repairingMatching sharedOld single).mate p :=
  (skeleton_connected_iff_new_curve_connected sharedOld single shared_terminates p q).symm.trans
    (shared_skeleton_two_ports p q)

theorem shared_curves_distinct :
    (single.switchConfiguration sharedOld).curveComponent (single.global (origin .north)) ≠
      (single.switchConfiguration sharedOld).curveComponent (single.global (origin .south)) := by
  intro h
  have hc := new_curve_connected_skeleton sharedOld single shared_terminates (Quotient.exact h)
  have hl := (shared_component_classification _ _).mp hc
  cases hl

end TurmiteLean.ReconstructionExamples
