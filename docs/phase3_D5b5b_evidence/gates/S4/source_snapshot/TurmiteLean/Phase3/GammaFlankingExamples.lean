import TurmiteLean.Phase3.GammaFlankingBounds
import TurmiteLean.Phase3.GammaReturnBoxExamples

namespace TurmiteLean.Phase3.GammaFlankingExamples
open Phase2 Phase3 SegmentExtraction SequentialRepairing BoundingBox BoundingBoxExamples GeometricExamples SwitchExamples
open LocalIncidenceExamples InteractionBlocksExamples GammaStarExamples GammaPhysicalExamples
open GammaReturnExamples GammaReturnOrbitExamples GammaReturnBoxExamples
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

def twoPieceFlankBox : OptionalBox := rect (-2) 0 (-1) 2 (by decide) (by decide)

theorem two_piece_raw_boxes :
    intervalBox twoPieceOld tripleF two_piece_terminates (tripleInterval _ _ 3) = rect (-1) (-1) 0 1 (by decide) (by decide) ∧
    intervalBox twoPieceOld tripleF two_piece_terminates (tripleInterval _ _ 1) = twoPieceFlankBox ∧
    intervalBox twoPieceOld tripleF two_piece_terminates (tripleInterval _ _ 5) = BoundingBox.empty := by
  have hb (i : Fin 6) : intervalBox twoPieceOld tripleF two_piece_terminates (tripleInterval _ _ i) =
      SegmentGeometry.box twoPieceOld tripleF two_piece_terminates (geometricSegment twoPieceOld tripleF (tripleEntry i).val) :=
    interval_box_at_endpoint _ _ _ _ _ rfl
  rw [hb 3,hb 1,hb 5]
  change SegmentGeometry.box twoPieceOld tripleF two_piece_terminates (geometricSegment _ _ (ReconstructionExamples.indexedPort tripleF (1 : Fin 3) 3)) = _ ∧
    SegmentGeometry.box twoPieceOld tripleF two_piece_terminates (geometricSegment _ _ (ReconstructionExamples.indexedPort tripleF (0 : Fin 3) 2)) = _ ∧
    SegmentGeometry.box twoPieceOld tripleF two_piece_terminates (geometricSegment _ _ (ReconstructionExamples.indexedPort tripleF (2 : Fin 3) 2)) = _
  rw [SegmentGeometry.box_trace _ _ _ (two_piece_first_returns 1 3),
    SegmentGeometry.box_trace _ _ _ (two_piece_first_returns 0 2),
    SegmentGeometry.box_trace _ _ _ (two_piece_first_returns 2 2)]
  decide

theorem two_piece_empty_and_sites :
    (∀ c, ¬ IntervalSupport twoPieceOld tripleF two_piece_terminates (tripleInterval _ _ 5) c) ∧
    intervalStartCell twoPieceOld tripleF two_piece_terminates (tripleInterval _ _ 5) = (0,1) ∧
    intervalEndCell twoPieceOld tripleF two_piece_terminates (tripleInterval _ _ 5) = (0,2) := by
  refine ⟨fun c => interval_empty_support _ _ _ (two_piece_first_returns 2 2) rfl c,?_,?_⟩
  · rw [← left_flank_end_cell,two_piece_companion_flanks.1]
    exact congrArg (fun e : EntryPort tripleF => e.val.cell.val)
      (show intervalEnd twoPieceOld tripleF two_piece_terminates (tripleInterval _ _ 3) = tripleEntry 3 from intervalEntry_of_entry _ _ _ _)
  · exact congrArg (fun e : EntryPort tripleF => e.val.cell.val)
      (show intervalEnd twoPieceOld tripleF two_piece_terminates (tripleInterval _ _ 5) = tripleEntry 5 from intervalEntry_of_entry _ _ _ _)

theorem two_piece_flanking_box : flankingBox twoPieceOld tripleF two_piece_terminates (tripleInterval _ _ 5) = twoPieceFlankBox := by
  unfold flankingBox
  rw [two_piece_companion_flanks.1,two_piece_companion_flanks.2,
    two_piece_raw_boxes.1,two_piece_raw_boxes.2.1,two_piece_raw_boxes.2.2,
    two_piece_empty_and_sites.2.1,two_piece_empty_and_sites.2.2]
  decide

theorem two_piece_different_pieces_one_curve :
    pieceOf _ _ _ _ (twoPieceGammaInterval 3 rfl) ≠ pieceOf _ _ _ _ (twoPieceGammaInterval 1 rfl) ∧
    gammaReturnClass _ _ _ _ two_piece_star (twoPieceInterval 3 rfl) =
      gammaReturnClass _ _ _ _ two_piece_star (twoPieceInterval 1 rfl) := by
  refine ⟨two_piece_flank_pieces_distinct,?_⟩
  apply (gamma_return_class_eq_iff _ _ _ _ _ _ _).mpr
  exact ⟨1,0,Subtype.ext (two_piece_return_table 3 rfl)⟩

theorem two_piece_bound : Below (flankingBox twoPieceOld tripleF two_piece_terminates (tripleInterval _ _ 5))
    (gammaReturnBox twoPieceOld tripleF two_piece_terminates twoPieceGamma two_piece_star
      (gammaReturnClass _ _ _ _ _ (twoPieceInterval 3 rfl))) := by
  apply gamma_return_flanking_box
  rw [gamma_return_to_final_class]
  exact (left_flank_native_class _ _ _ (tripleInterval _ _ 5)).symm.trans
    (congrArg (currentIntervalOrbitClass _ _ _ _) two_piece_companion_flanks.1)

theorem two_piece_boxes_control :
    flankingBox twoPieceOld tripleF two_piece_terminates (tripleInterval _ _ 5) = twoPieceFlankBox ∧
    gammaReturnBox twoPieceOld tripleF two_piece_terminates twoPieceGamma two_piece_star
      (gammaReturnClass _ _ _ _ _ (twoPieceInterval 3 rfl)) = twoPieceBox :=
  ⟨two_piece_flanking_box,two_piece_boxes 3 rfl⟩

theorem unary_repeated_flanks (i : Fin 2) :
    leftOldFlank blank single (blank_terminates single) (singleInterval _ _ i) =
      rightOldFlank blank single (blank_terminates single) (singleInterval _ _ i) ∧
    intervalStartCell blank single (blank_terminates single) (singleInterval _ _ i) =
      intervalEndCell blank single (blank_terminates single) (singleInterval _ _ i) := by
  refine ⟨(singleton_blank_flanks i).1.trans (singleton_blank_flanks i).2.symm,?_⟩
  rw [← left_flank_end_cell,(singleton_blank_flanks i).1]
  have he (j : Fin 2) : intervalEndCell blank single (blank_terminates single) (singleInterval _ _ j) = (singleEntry j).val.cell.val :=
    congrArg (fun e : EntryPort single => e.val.cell.val)
      (show intervalEnd blank single (blank_terminates single) (singleInterval _ _ j) = singleEntry j from intervalEntry_of_entry _ _ _ _)
  rw [he,he]
  have hc : ∀ i : Fin 2, (singleEntry (singleSwap i)).val.cell.val = (singleEntry i).val.cell.val := by decide
  exact hc i

theorem c1_orbitwise_bound (i : Fin 4) (hi : c1GammaFlag i = true) :
    Below (flankingBox c1Old c1F c1_terminates (c1Interval i)) (c1Expected i) := by
  rw [← c1_boxes i hi]
  exact gamma_return_flanking_box _ _ _ _ c1_star _ _ rfl

end TurmiteLean.Phase3.GammaFlankingExamples
