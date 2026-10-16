import TurmiteLean.Phase3.GammaReturnBoundingBox
import TurmiteLean.Phase3.GammaReturnSupportExamples
import TurmiteLean.BoundingBoxExamples

namespace TurmiteLean.Phase3.GammaReturnBoxExamples
open Phase2 Phase3 SegmentExtraction SequentialRepairing BoundingBox BoundingBoxExamples GeometricExamples SwitchExamples
open LocalIncidenceExamples InteractionBlocksExamples GammaStarExamples GammaPhysicalExamples
open GammaReturnExamples GammaReturnOrbitExamples
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-- Each finite computation includes both actual directed periods, not an assumed box. -/
theorem physical_box_certificate (T : Configuration) (F : ExchangedCells) (h : Terminates T F)
    (p : F.Port) (n : Nat) (positive : 0 < n) (b : OptionalBox)
    (periods : (F.switchConfiguration T).curveGraph.power n (F.global p) = F.global p ∧
      (F.switchConfiguration T).curveGraph.power n (cross (F.global p)) = cross (F.global p))
    (cells : ofCells (actualCells (F.switchConfiguration T) (F.global p) n) = b) :
    BoundingBoxReconstruction.curveBox T F h (Reconstruction.newComponent T F p) = b := by
  rw [actual_box T F h p n positive periods.1 periods.2]
  exact cells

theorem blank_box : gammaReturnBox blank single (blank_terminates single) (singleBlankGamma 0) (single_blank_star 0)
    (gammaReturnClass _ _ _ _ _ blankGammaInterval) = joinedBox := by
  rw [gamma_return_box_at_entry]
  exact single_boxes _

theorem shared_boxes (i : Fin 2) : gammaReturnBox sharedOld single shared_terminates singleSharedGamma single_shared_star
    (gammaReturnClass _ _ _ _ _ (singleSharedInterval i)) = if i = 0 then northBox else southBox := by
  rw [gamma_return_box_at_entry]
  rw [BoundingBoxExamples.shared_boxes]
  have he : intervalEnd sharedOld single shared_terminates (singleSharedInterval i).val = singleEntry i := intervalEntry_of_entry _ _ _ _
  rw [he]
  have hc : ∀ i : Fin 2, sharedBox (singleEntry i).val.side = if i = 0 then northBox else southBox := by decide
  exact hc i

theorem adjacent_box (i : Fin 4) (hi : adjacentGammaFlag i = true) :
    gammaReturnBox blank adjacent (blank_terminates adjacent) (adjacentGamma 0) TurmiteLean.Phase3.GammaStarExamples.adjacent_star_positive
      (gammaReturnClass _ _ _ _ _ (adjacentGammaInterval i hi)) = adjacentBox := by
  rw [gamma_return_box_at_entry]
  exact adjacent_boxes _

def c1SmallBox : OptionalBox := rect (-1) 0 0 1 (by decide) (by decide)
def c1LargeBox : OptionalBox := rect (-2) 1 (-1) 2 (by decide) (by decide)
def c1Expected (i : Fin 4) : OptionalBox := if i = 0 ∨ i = 3 then c1SmallBox else c1LargeBox

theorem c1_physical_boxes (i : Fin 4) :
    BoundingBoxReconstruction.curveBox c1Old c1F c1_terminates (Reconstruction.newComponent c1Old c1F (c1Entry i).val) = c1Expected i :=
  physical_box_certificate _ _ _ _ 24 (by decide) _
    (by have hc : ∀ i : Fin 4,
          (c1F.switchConfiguration c1Old).curveGraph.power 24 (c1F.global (c1Entry i).val) = c1F.global (c1Entry i).val ∧
          (c1F.switchConfiguration c1Old).curveGraph.power 24 (cross (c1F.global (c1Entry i).val)) = cross (c1F.global (c1Entry i).val) := by decide
        exact hc i)
    (by have hc : ∀ i : Fin 4, ofCells (actualCells (c1F.switchConfiguration c1Old) (c1F.global (c1Entry i).val) 24) = c1Expected i := by decide
        exact hc i)

theorem c1_boxes (i : Fin 4) (hi : c1GammaFlag i = true) :
    gammaReturnBox c1Old c1F c1_terminates c1Gamma c1_star
      (gammaReturnClass _ _ _ _ _ (c1GammaInterval i hi)) = c1Expected i := by
  rw [gamma_return_box_at_entry]
  have he : intervalEnd c1Old c1F c1_terminates (c1GammaInterval i hi).val = c1Entry i := intervalEntry_of_entry _ _ _ _
  rw [he]
  exact c1_physical_boxes i

def tripleMiddleBox : OptionalBox := rect 0 1 1 2 (by decide) (by decide)
def twoPieceBox : OptionalBox := rect (-2) 2 (-1) 3 (by decide) (by decide)
def tripleExpected (i : Fin 6) : OptionalBox :=
  if i = 0 ∨ i = 3 then c1SmallBox else if i = 2 ∨ i = 5 then tripleMiddleBox else twoPieceBox

theorem triple_physical_boxes (i : Fin 6) :
    BoundingBoxReconstruction.curveBox tripleOld tripleF triple_terminates (Reconstruction.newComponent tripleOld tripleF (tripleEntry i).val) = tripleExpected i :=
  physical_box_certificate _ _ _ _ 48 (by decide) _
    (by have hc : ∀ i : Fin 6,
          (tripleF.switchConfiguration tripleOld).curveGraph.power 48 (tripleF.global (tripleEntry i).val) = tripleF.global (tripleEntry i).val ∧
          (tripleF.switchConfiguration tripleOld).curveGraph.power 48 (cross (tripleF.global (tripleEntry i).val)) = cross (tripleF.global (tripleEntry i).val) := by decide
        exact hc i)
    (by have hc : ∀ i : Fin 6, ofCells (actualCells (tripleF.switchConfiguration tripleOld) (tripleF.global (tripleEntry i).val) 48) = tripleExpected i := by decide
        exact hc i)

theorem triple_boxes (i : Fin 6) (hi : tripleGammaFlag i = true) :
    gammaReturnBox tripleOld tripleF triple_terminates tripleGamma triple_star
      (gammaReturnClass _ _ _ _ _ (tripleGammaInterval i hi)) = tripleExpected i := by
  rw [gamma_return_box_at_entry]
  have he : intervalEnd tripleOld tripleF triple_terminates (tripleGammaInterval i hi).val = tripleEntry i := intervalEntry_of_entry _ _ _ _
  rw [he]
  exact triple_physical_boxes i

theorem two_piece_physical_boxes (i : Fin 6) :
    BoundingBoxReconstruction.curveBox twoPieceOld tripleF two_piece_terminates (Reconstruction.newComponent twoPieceOld tripleF (tripleEntry i).val) = twoPieceBox :=
  physical_box_certificate _ _ _ _ 24 (by decide) _
    (by have hc : ∀ i : Fin 6,
          (tripleF.switchConfiguration twoPieceOld).curveGraph.power 24 (tripleF.global (tripleEntry i).val) = tripleF.global (tripleEntry i).val ∧
          (tripleF.switchConfiguration twoPieceOld).curveGraph.power 24 (cross (tripleF.global (tripleEntry i).val)) = cross (tripleF.global (tripleEntry i).val) := by decide
        exact hc i)
    (by have hc : ∀ i : Fin 6, ofCells (actualCells (tripleF.switchConfiguration twoPieceOld) (tripleF.global (tripleEntry i).val) 24) = twoPieceBox := by decide
        exact hc i)

theorem two_piece_boxes (i : Fin 6) (hi : twoPieceGammaFlag i = true) :
    gammaReturnBox twoPieceOld tripleF two_piece_terminates twoPieceGamma two_piece_star
      (gammaReturnClass _ _ _ _ _ (twoPieceInterval i hi)) = twoPieceBox := by
  rw [gamma_return_box_at_entry]
  have he : intervalEnd twoPieceOld tripleF two_piece_terminates (twoPieceInterval i hi).val = tripleEntry i := intervalEntry_of_entry _ _ _ _
  rw [he]
  exact two_piece_physical_boxes i

end TurmiteLean.Phase3.GammaReturnBoxExamples
