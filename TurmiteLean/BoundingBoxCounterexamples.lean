import TurmiteLean.BoundingBoxExamples

namespace TurmiteLean.BoundingBoxCounterexamples
open BoundingBox SegmentExtraction SegmentGeometry Reconstruction GeometricSupport BoundingBoxReconstruction
open GeometricExamples ReconstructionExamples BoundingBoxExamples
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

def farAdjacent : ExchangedCells := ⟨[(10,0),(11,0)],by decide⟩
def farEast : farAdjacent.Port := ⟨⟨(10,0),by decide⟩,.east⟩
def farWest : farAdjacent.Port := ⟨⟨(11,0),by decide⟩,.west⟩
def farBox : OptionalBox := rect 9 12 (-1) 1 (by decide) (by decide)

theorem far_empty : FirstReturn blank farAdjacent farEast farWest 0 := by
  exact empty_segment blank farAdjacent farEast farWest (by decide)
theorem far_curve_box :
    curveBox blank farAdjacent (blank_terminates farAdjacent) (newComponent blank farAdjacent farEast) = farBox :=
  blank_boxes farAdjacent (fun _ => farBox) (by decide) (by decide) farEast

/-- This empty segment is real, and an origin point would enlarge its actual reconstructed curve. -/
theorem empty_origin_shortcut_wrong :
    box blank farAdjacent (blank_terminates farAdjacent) (geometricSegment blank farAdjacent farEast) = BoundingBox.empty ∧
    hull (curveBox blank farAdjacent (blank_terminates farAdjacent) (newComponent blank farAdjacent farEast)) (point (0,0)) ≠
      curveBox blank farAdjacent (blank_terminates farAdjacent) (newComponent blank farAdjacent farEast) := by
  refine ⟨empty_box blank farAdjacent (blank_terminates farAdjacent) far_empty,?_⟩
  rw [far_curve_box]; decide

/-- Switch back to the unit loop around the NE corner; every one of its cells is exchanged. -/
def square : ExchangedCells := ⟨[(0,0),(1,0),(0,1),(1,1)],by decide⟩
def squareOld : Configuration := square.switchConfiguration blank
def squareNorth : square.Port := ⟨⟨(0,0),by decide⟩,.north⟩
theorem square_new : square.switchConfiguration squareOld = blank := square.switchConfiguration_involutive blank

theorem square_terminates : Terminates squareOld square := by
  have hits : ∀ i s, ∃ n : Fin 16,
      square.Contains (trajectory squareOld (square.global (indexedPort square i s)) n.val).cell := by decide
  intro p; obtain ⟨i,s,rfl⟩ := indexed_port_cover square p
  obtain ⟨n,hn⟩ := hits i s; exact ⟨n.val,hn⟩

noncomputable def squareComponent := (GeometricSkeleton.graph squareOld square square_terminates).component squareNorth

theorem square_curve_box :
    curveBox squareOld square square_terminates (newComponent squareOld square squareNorth) = northBox := by
  rw [actual_box squareOld square square_terminates squareNorth 4 (by decide)
    (by rw [square_new]; decide) (by rw [square_new]; decide),square_new]
  decide

/-- Exact independent new-arc enumeration proves the unit loop's cells are all in F. -/
theorem square_support_inside (c : Cell)
    (h : blank.CurveSupport (blank.curveComponent (square.global squareNorth)) c) : square.Contains c := by
  have he := (actualCells_exact blank (square.global squareNorth) 4 (by decide) (by decide) (by decide) c).mp h
  have all : ∀ c ∈ actualCells blank (square.global squareNorth) 4, square.Contains c := by decide
  exact all c he

/-- Every segment of this component has empty unchanged-cell support. -/
theorem square_segment_empty (s : GeometricSegment squareOld square)
    (member : SegmentIn squareOld square square_terminates squareComponent s) :
    box squareOld square square_terminates s = BoundingBox.empty := by
  apply exact_unique (box_exact squareOld square square_terminates s)
  have noSupport (c : Cell) (hc : Support squareOld square s c) : False := by
    have hn := (support_decomposition squareOld square square_terminates squareComponent c).mpr
      (Or.inl ⟨s,member,hc⟩)
    change (square.switchConfiguration squareOld).CurveSupport
      ((square.switchConfiguration squareOld).curveComponent (square.global squareNorth)) c at hn
    rw [square_new] at hn
    obtain ⟨r,hr,hout,_⟩ := hc
    exact hout (hr.symm ▸ square_support_inside c hn)
  exact ⟨fun c hc => (noSupport c hc).elim,fun _ _ => trivial⟩

/-- Removing exchanged-cell contributions returns the empty box, not this actual unit-loop box. -/
theorem omitted_exchanged_cells_wrong (ports : List square.Port) :
    unionList (ports.map (segmentContribution squareOld square square_terminates squareComponent)) = BoundingBox.empty ∧
    curveBox squareOld square square_terminates (newComponent squareOld square squareNorth) ≠ BoundingBox.empty := by
  have each (p : square.Port) : segmentContribution squareOld square square_terminates squareComponent p = BoundingBox.empty := by
    classical
    unfold segmentContribution
    split
    · rename_i hp
      exact square_segment_empty _ ⟨p,hp,rfl⟩
    · rfl
  refine ⟨?_,?_⟩
  · induction ports with
    | nil => rfl
    | cons p ps ih => simp only [List.map_cons,unionList,each,ih,hull_empty_left]
  · rw [square_curve_box]; decide

def firstSeparated : separated.Port := indexedPort separated ⟨0,by decide⟩ 0

/-- Adding every F-cell to one curve extends its xmax from 1 to 4. -/
theorem all_exchanged_cells_wrong :
    hull (curveBox blank separated (blank_terminates separated) (newComponent blank separated firstSeparated))
      (ofCells separated.cells) ≠
        curveBox blank separated (blank_terminates separated) (newComponent blank separated firstSeparated) := by
  rw [separated_boxes]; decide

/-- The two actual arcs of the same cell lie on different new curves, whose supports both contain it. -/
theorem same_cell_distinct_arcs :
    (single.switchConfiguration sharedOld).arc (single.global (origin .north)) ≠
      (single.switchConfiguration sharedOld).arc (single.global (origin .south)) ∧
    (single.switchConfiguration sharedOld).arcCell ((single.switchConfiguration sharedOld).arc (single.global (origin .north))) =
      (single.switchConfiguration sharedOld).arcCell ((single.switchConfiguration sharedOld).arc (single.global (origin .south))) ∧
    (single.switchConfiguration sharedOld).curveComponent (single.global (origin .north)) ≠
      (single.switchConfiguration sharedOld).curveComponent (single.global (origin .south)) ∧
    (single.switchConfiguration sharedOld).CurveSupport (newComponent sharedOld single (origin .north)).val (0,0) ∧
    (single.switchConfiguration sharedOld).CurveSupport (newComponent sharedOld single (origin .south)).val (0,0) := by
  refine ⟨?_,rfl,shared_curves_distinct,?_,?_⟩
  · intro he
    have h := ((single.switchConfiguration sharedOld).arc_eq_iff _ _).mp he
    have no : ¬ (single.global (origin .north) = single.global (origin .south) ∨
      (single.switchConfiguration sharedOld).internal (single.global (origin .north)) = single.global (origin .south)) := by decide
    exact no h
  · exact ⟨(single.switchConfiguration sharedOld).arc (single.global (origin .north)),rfl,rfl⟩
  · exact ⟨(single.switchConfiguration sharedOld).arc (single.global (origin .south)),rfl,rfl⟩

theorem shared_boxes_distinct :
    curveBox sharedOld single shared_terminates (newComponent sharedOld single (origin .north)) ≠
      curveBox sharedOld single shared_terminates (newComponent sharedOld single (origin .south)) := by
  rw [shared_boxes,shared_boxes]; decide
end TurmiteLean.BoundingBoxCounterexamples
