import TurmiteLean.Phase3.GammaGrowthBins
import TurmiteLean.Phase3.GammaFlankingExamples

namespace TurmiteLean.Phase3.GammaGrowthBinExamples
open Phase2 Phase3 SegmentExtraction SequentialRepairing BoundingBox BoundingBoxExamples GeometricExamples SwitchExamples
open LocalIncidenceExamples InteractionBlocksExamples GammaStarExamples GammaPhysicalExamples
open GammaReturnExamples GammaReturnOrbitExamples GammaReturnBoxExamples GammaFlankingExamples
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-- Exact physical support box, including both directed periods. -/
theorem physical_support_exact (T : Configuration) (p : LatticeHalfEdge) (n : Nat) (positive : 0 < n)
    (periods : T.curveGraph.power n p = p ∧ T.curveGraph.power n (cross p) = cross p)
    (b : OptionalBox) (cells : ofCells (actualCells T p n) = b) : Exact (T.CurveSupport (T.curveComponent p)) b := by
  have he : T.CurveSupport (T.curveComponent p) = (fun c => c ∈ actualCells T p n) :=
    funext (fun c => propext (actualCells_exact T p n positive periods.1 periods.2 c))
  rw [he,← cells]
  exact ofCells_exact _

/-- A proved list inclusion transfers complete curve support, not just extrema. -/
theorem physical_support_subset (T U : Configuration) (p q : LatticeHalfEdge) (m n : Nat)
    (positiveM : 0 < m) (positiveN : 0 < n)
    (oldPeriod : T.curveGraph.power m p = p ∧ T.curveGraph.power m (cross p) = cross p)
    (newPeriod : U.curveGraph.power n q = q ∧ U.curveGraph.power n (cross q) = cross q)
    (cells : actualCells T p m ⊆ actualCells U q n) :
    ∀ c, T.CurveSupport (T.curveComponent p) c → U.CurveSupport (U.curveComponent q) c := by
  intro c hc
  exact (actualCells_exact U q n positiveN newPeriod.1 newPeriod.2 c).mpr
    (cells ((actualCells_exact T p m positiveM oldPeriod.1 oldPeriod.2 c).mp hc))

abbrev c3F : ExchangedCells := ⟨[(-1,0)],by decide⟩
def c3Old : Configuration := fun c => if c = (-1,-1) ∨ c = (0,0) then (blank c).switch else blank c
def c3Port (s : Side) : c3F.Port := ⟨⟨(-1,0),by decide⟩,s⟩
def c3Seed (s : Side) : LatticeHalfEdge := c3F.global (c3Port s)
def c3Length : Side → Nat | .north | .west => 3 | .east | .south => 11
def c3EndSide : Side → Side | .north => .west | .east => .south | .south => .east | .west => .north

theorem c3_first_returns (s : Side) : FirstReturn c3Old c3F (c3Port s) (c3Port (c3EndSide s)) (c3Length s) := by
  constructor
  · cases s <;> decide
  · intro k hk
    have hc : ∀ k : Fin (c3Length s), ¬ c3F.Contains (trajectory c3Old (c3Seed s) k.val).cell := by cases s <;> decide
    exact hc ⟨k,hk⟩

theorem c3_terminates : Terminates c3Old c3F := by
  intro p
  have he : p = c3Port p.side := by
    obtain ⟨⟨c,hc⟩,s⟩ := p
    have he : c = (-1,0) := by simpa [c3F,ExchangedCells.Contains] using hc
    subst c
    rfl
  rw [he]
  exact ⟨c3Length p.side,(c3_first_returns p.side).1 ▸ (c3Port (c3EndSide p.side)).cell.property⟩

def c3Box : OptionalBox := rect (-2) 1 (-2) 1 (by decide) (by decide)
def c3GammaBox : OptionalBox := rect (-2) (-1) 0 1 (by decide) (by decide)

theorem c3_periods :
    (c3Old.curveGraph.power 12 (c3Seed .east) = c3Seed .east ∧
      c3Old.curveGraph.power 12 (cross (c3Seed .east)) = cross (c3Seed .east)) ∧
    (c3Old.curveGraph.power 4 (c3Seed .west) = c3Seed .west ∧
      c3Old.curveGraph.power 4 (cross (c3Seed .west)) = cross (c3Seed .west)) ∧
    ((c3F.switchConfiguration c3Old).curveGraph.power 16 (c3Seed .east) = c3Seed .east ∧
      (c3F.switchConfiguration c3Old).curveGraph.power 16 (cross (c3Seed .east)) = cross (c3Seed .east)) := by decide

theorem c3_old_boxes : Exact (c3Old.CurveSupport (c3Old.curveComponent (c3Seed .east))) c3Box ∧
    Exact (c3Old.CurveSupport (c3Old.curveComponent (c3Seed .west))) c3GammaBox :=
  ⟨physical_support_exact _ _ 12 (by decide) c3_periods.1 _ (by decide),
    physical_support_exact _ _ 4 (by decide) c3_periods.2.1 _ (by decide)⟩

theorem c3_final_box : BoundingBoxReconstruction.curveBox c3Old c3F c3_terminates
    (Reconstruction.newComponent c3Old c3F (c3Port .east)) = c3Box :=
  physical_box_certificate _ _ _ _ 16 (by decide) _ c3_periods.2.2 (by decide)

theorem c3_companion_retained : ∀ c, c3Old.CurveSupport (c3Old.curveComponent (c3Seed .east)) c →
    (c3F.switchConfiguration c3Old).CurveSupport ((c3F.switchConfiguration c3Old).curveComponent (c3Seed .east)) c :=
  physical_support_subset _ _ _ _ 12 16 (by decide) (by decide) c3_periods.1 c3_periods.2.2 (by decide)

theorem c3_added_support (c : Cell) (hc : c = (-2,0) ∨ c = (-2,1) ∨ c = (-1,1)) :
    ¬ c3Old.CurveSupport (c3Old.curveComponent (c3Seed .east)) c ∧
    (c3F.switchConfiguration c3Old).CurveSupport ((c3F.switchConfiguration c3Old).curveComponent (c3Seed .east)) c := by
  rw [actualCells_exact _ _ 12 (by decide) c3_periods.1.1 c3_periods.1.2,
    actualCells_exact _ _ 16 (by decide) c3_periods.2.2.1 c3_periods.2.2.2]
  rcases hc with rfl | rfl | rfl <;> decide

theorem c3_physical_attachment : c3Old.curveComponent (c3Seed .east) ≠ c3Old.curveComponent (c3Seed .west) ∧
    (c3F.switchConfiguration c3Old).curveComponent (c3Seed .east) =
      (c3F.switchConfiguration c3Old).curveComponent (c3Seed .west) := by
  constructor
  · intro equal
    have present : c3Old.CurveSupport (c3Old.curveComponent (c3Seed .east)) (1,0) :=
      (actualCells_exact _ _ 12 (by decide) c3_periods.1.1 c3_periods.1.2 _).mpr (by decide)
    rw [equal] at present
    have absent : ¬ Contains c3GammaBox (1,0) := by intro h; exact (by decide : ¬ ((1 : Int) ≤ -1)) h.2.1
    exact absent (c3_old_boxes.2.1 _ present)
  · apply Quotient.sound
    have walk := (c3F.switchConfiguration c3Old).curveGraph.connected_power (c3Seed .east) 4
    have he : (c3F.switchConfiguration c3Old).curveGraph.power 4 (c3Seed .east) = c3Seed .west := by decide
    exact he ▸ walk

theorem c3_growth_control :
    Exact (c3Old.CurveSupport (c3Old.curveComponent (c3Seed .east))) c3Box ∧
    BoundingBoxReconstruction.curveBox c3Old c3F c3_terminates (Reconstruction.newComponent c3Old c3F (c3Port .east)) = c3Box ∧
    inclusiveDiameter c3Box = 4 ∧ InScaleBin dyadicThreshold 2 c3Box ∧ ¬ StrictBoxGrowth c3Box c3Box := by
  exact ⟨c3_old_boxes.1,c3_final_box,by decide,by exact ⟨by decide,by decide,by decide⟩,fun h => h.2 rfl⟩


theorem c3_entry_ports : TruchetOrientation.isEntry (c3Seed .east) = true ∧
    TruchetOrientation.isEntry (c3Seed .west) = true := by decide

theorem c3_support_union (c : Cell) :
    (c3F.switchConfiguration c3Old).CurveSupport ((c3F.switchConfiguration c3Old).curveComponent (c3Seed .east)) c ↔
      c3Old.CurveSupport (c3Old.curveComponent (c3Seed .east)) c ∨ c3Old.CurveSupport (c3Old.curveComponent (c3Seed .west)) c := by
  rw [actualCells_exact _ _ 16 (by decide) c3_periods.2.2.1 c3_periods.2.2.2,
    actualCells_exact _ _ 12 (by decide) c3_periods.1.1 c3_periods.1.2,
    actualCells_exact _ _ 4 (by decide) c3_periods.2.1.1 c3_periods.2.1.2]
  have forward : actualCells (c3F.switchConfiguration c3Old) (c3Seed .east) 16 ⊆
      actualCells c3Old (c3Seed .east) 12 ++ actualCells c3Old (c3Seed .west) 4 := by decide
  have reverse : actualCells c3Old (c3Seed .east) 12 ++ actualCells c3Old (c3Seed .west) 4 ⊆
      actualCells (c3F.switchConfiguration c3Old) (c3Seed .east) 16 := by decide
  exact ⟨fun hc => List.mem_append.mp (forward hc),fun hc => reverse (List.mem_append.mpr hc)⟩

theorem blank_old_box : Exact (blank.CurveSupport (blank.curveComponent (single.global (origin .north)))) northBox :=
  physical_support_exact _ _ 4 (by decide) ⟨blank_period_four _,blank_period_four _⟩ _ (by decide)

theorem blank_whole_retention : ∀ c, blank.CurveSupport (blank.curveComponent (single.global (origin .north))) c →
    (single.switchConfiguration blank).CurveSupport ((single.switchConfiguration blank).curveComponent (single.global (origin .north))) c :=
  physical_support_subset _ _ _ _ 4 8 (by decide) (by decide)
    ⟨blank_period_four _,blank_period_four _⟩ (by decide) (by decide)

theorem blank_growth_same_bin : StrictBoxGrowth northBox joinedBox ∧
    inclusiveDiameter northBox = 2 ∧ inclusiveDiameter joinedBox = 3 ∧
    InScaleBin dyadicThreshold 1 northBox ∧ InScaleBin dyadicThreshold 1 joinedBox ∧
    ¬ BinPromotion dyadicThreshold northBox joinedBox := by
  have hb : InScaleBin dyadicThreshold 1 northBox := ⟨by decide,by decide,by decide⟩
  have ht : InScaleBin dyadicThreshold 1 joinedBox := ⟨by decide,by decide,by decide⟩
  exact ⟨⟨by exact ⟨by decide,by decide,by decide,by decide⟩,by decide⟩,by decide,by decide,hb,ht,
    same_bin_not_promoted _ dyadic_increasing 1 _ _ hb ht⟩

def c1OldCompanionBox : OptionalBox := rect (-2) 0 (-1) 2 (by decide) (by decide)

theorem c1_old_physical_boxes :
    Exact (c1Old.CurveSupport (c1Old.curveComponent (c1F.global (c1Entry 0).val))) northBox ∧
    Exact (c1Old.CurveSupport (c1Old.curveComponent (c1F.global (c1Entry 1).val))) c1OldCompanionBox :=
  ⟨physical_support_exact _ _ 4 (by decide) (by decide) _ (by decide),
    physical_support_exact _ _ 12 (by decide) (by decide) _ (by decide)⟩

theorem c1_strict_same_diameter : StrictBoxGrowth c1OldCompanionBox c1LargeBox ∧
    inclusiveDiameter c1OldCompanionBox = 4 ∧ inclusiveDiameter c1LargeBox = 4 :=
  ⟨⟨by exact ⟨by decide,by decide,by decide,by decide⟩,by decide⟩,by decide,by decide⟩

theorem c1_not_whole_gamma : ¬ Below northBox c1SmallBox ∧
    ¬ (∀ c, c1Old.CurveSupport (c1Old.curveComponent (c1F.global (c1Entry 0).val)) c →
      (c1F.switchConfiguration c1Old).CurveSupport ((c1F.switchConfiguration c1Old).curveComponent (c1F.global (c1Entry 0).val)) c) := by
  refine ⟨by intro h; exact (by decide : ¬ ((1 : Int) ≤ 0)) h.2.1,?_⟩
  intro retention
  have oldPeriod : c1Old.curveGraph.power 4 (c1F.global (c1Entry 0).val) = c1F.global (c1Entry 0).val ∧
      c1Old.curveGraph.power 4 (cross (c1F.global (c1Entry 0).val)) = cross (c1F.global (c1Entry 0).val) := by decide
  have present : c1Old.CurveSupport (c1Old.curveComponent (c1F.global (c1Entry 0).val)) (1,1) :=
    (actualCells_exact _ _ 4 (by decide) oldPeriod.1 oldPeriod.2 _).mpr (by decide)
  have bound := (BoundingBoxReconstruction.curveBox_exact c1Old c1F c1_terminates (Reconstruction.newComponent _ _ (c1Entry 0).val)).1 (1,1) (retention _ present)
  rw [c1_physical_boxes 0] at bound
  exact (by intro h; exact (by decide : ¬ ((1 : Int) ≤ 0)) h.2.1 : ¬ Contains (c1Expected 0) (1,1)) bound

theorem two_piece_growth_same_bin : StrictBoxGrowth twoPieceFlankBox twoPieceBox ∧
    inclusiveDiameter twoPieceFlankBox = 4 ∧ inclusiveDiameter twoPieceBox = 5 ∧
    InScaleBin dyadicThreshold 2 twoPieceFlankBox ∧ InScaleBin dyadicThreshold 2 twoPieceBox ∧
    ¬ BinPromotion dyadicThreshold twoPieceFlankBox twoPieceBox := by
  have hb : InScaleBin dyadicThreshold 2 twoPieceFlankBox := ⟨by decide,by decide,by decide⟩
  have ht : InScaleBin dyadicThreshold 2 twoPieceBox := ⟨by decide,by decide,by decide⟩
  exact ⟨⟨by exact ⟨by decide,by decide,by decide,by decide⟩,by decide⟩,by decide,by decide,hb,ht,
    same_bin_not_promoted _ dyadic_increasing 2 _ _ hb ht⟩

theorem separated_point_bins : InScaleBin dyadicThreshold 0 (point (0,0)) ∧
    InScaleBin dyadicThreshold 0 (point (7,0)) ∧
    InScaleBin dyadicThreshold 3 (hull (point (0,0)) (point (7,0))) := by
  exact ⟨⟨by decide,by decide,by decide⟩,⟨by decide,by decide,by decide⟩,⟨by decide,by decide,by decide⟩⟩

def diameterFourBox : OptionalBox := rect (-1) 2 (-1) 1 (by decide) (by decide)

theorem threshold_three_to_four : inclusiveDiameter joinedBox = 3 ∧ inclusiveDiameter diameterFourBox = 4 ∧
    InScaleBin dyadicThreshold 1 joinedBox ∧ InScaleBin dyadicThreshold 2 diameterFourBox ∧
    BinPromotion dyadicThreshold joinedBox diameterFourBox := by
  have hb : InScaleBin dyadicThreshold 1 joinedBox := ⟨by decide,by decide,by decide⟩
  have ht : InScaleBin dyadicThreshold 2 diameterFourBox := ⟨by decide,by decide,by decide⟩
  exact ⟨by decide,by decide,hb,ht,1,2,hb,ht,by decide⟩

theorem empty_no_bin (k : Nat) : inclusiveDiameter none = 0 ∧ ¬ InScaleBin dyadicThreshold k none :=
  ⟨rfl,empty_unbinned _ _⟩

/-- The constituent bins are both zero, while their spatial hull is in bin three. -/
theorem hull_not_max_constituent_bin : ¬ InScaleBin dyadicThreshold (max 0 0) (hull (point (0,0)) (point (7,0))) := by
  intro bin
  have impossible := scale_bin_unique _ dyadic_increasing _ 0 3 bin separated_point_bins.2.2
  exact (by decide : (0 : Nat) ≠ 3) impossible

theorem one_and_multiple_bin_controls :
    InScaleBin dyadicThreshold (1+1) diameterFourBox ∧
    (∃ l, InScaleBin dyadicThreshold l (hull (point (0,0)) (point (7,0))) ∧ 0+2 ≤ l) :=
  ⟨threshold_three_to_four.2.2.2.1,3,separated_point_bins.2.2,by decide⟩

end TurmiteLean.Phase3.GammaGrowthBinExamples
