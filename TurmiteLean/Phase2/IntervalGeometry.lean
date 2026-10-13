import TurmiteLean.Phase2.OrbitReconstruction
import TurmiteLean.SegmentGeometry

namespace TurmiteLean.Phase2
open SegmentExtraction BoundingBox

variable (T : Configuration) (F : ExchangedCells) (h : Terminates T F)

/-- The interval carrier already is the extracted S-edge carrier. -/
noncomputable def intervalGeometricSegmentBijection :
    Bijection (Interval T F h) (GeometricSegment T F) := segmentEdgeBijection T F h

noncomputable def intervalGeometricSegment (I : Interval T F h) : GeometricSegment T F :=
  (intervalGeometricSegmentBijection T F h).toFun I

theorem interval_geometric_segment_edge (p : F.Port) :
    intervalGeometricSegment T F h ((matching T F h).edge p) = geometricSegment T F p := rfl

theorem interval_geometric_segment_left_inv (I : Interval T F h) :
    (intervalGeometricSegmentBijection T F h).invFun (intervalGeometricSegment T F h I) = I :=
  (intervalGeometricSegmentBijection T F h).left_inv I

theorem interval_geometric_segment_right_inv (s : GeometricSegment T F) :
    intervalGeometricSegment T F h ((intervalGeometricSegmentBijection T F h).invFun s) = s :=
  (intervalGeometricSegmentBijection T F h).right_inv s

def IntervalSupport (I : Interval T F h) (c : Cell) : Prop :=
  SegmentGeometry.Support T F (intervalGeometricSegment T F h I) c

noncomputable def intervalBox (I : Interval T F h) : OptionalBox :=
  SegmentGeometry.box T F h (intervalGeometricSegment T F h I)

theorem interval_support_iff (I : Interval T F h) (c : Cell) :
    IntervalSupport T F h I c ↔ SegmentGeometry.Support T F (intervalGeometricSegment T F h I) c :=
  Iff.rfl

theorem interval_support_finite (I : Interval T F h) : FiniteSupport (IntervalSupport T F h I) :=
  SegmentGeometry.support_finite T F h _

theorem interval_box_exact (I : Interval T F h) :
    Exact (IntervalSupport T F h I) (intervalBox T F h I) := SegmentGeometry.box_exact T F h _

theorem interval_support_outside (I : Interval T F h) (c : Cell)
    (hc : IntervalSupport T F h I c) : ¬ F.Contains c := by
  obtain ⟨r,hr,hout,_⟩ := hc
  exact hr ▸ hout

theorem interval_geometry_at_endpoint (I : Interval T F h) (p : F.Port)
    (endpoint : (matching T F h).edge p = I) :
    intervalGeometricSegment T F h I = geometricSegment T F p := by
  rw [← endpoint, interval_geometric_segment_edge]

theorem interval_support_at_endpoint (I : Interval T F h) (p : F.Port)
    (endpoint : (matching T F h).edge p = I) (c : Cell) :
    IntervalSupport T F h I c ↔ SegmentGeometry.Support T F (geometricSegment T F p) c := by
  unfold IntervalSupport
  rw [interval_geometry_at_endpoint T F h I p endpoint]

theorem interval_box_at_endpoint (I : Interval T F h) (p : F.Port)
    (endpoint : (matching T F h).edge p = I) :
    intervalBox T F h I = SegmentGeometry.box T F h (geometricSegment T F p) := by
  unfold intervalBox
  rw [interval_geometry_at_endpoint T F h I p endpoint]

theorem interval_support_orientation {p q : F.Port} {n : Nat}
    (firstReturn : FirstReturn T F p q n) (c : Cell) :
    IntervalSupport T F h ((matching T F h).edge p) c ↔
      IntervalSupport T F h ((matching T F h).edge q) c :=
  SegmentGeometry.orientation_support T F firstReturn c

theorem interval_box_orientation {p q : F.Port} {n : Nat}
    (firstReturn : FirstReturn T F p q n) :
    intervalBox T F h ((matching T F h).edge p) =
      intervalBox T F h ((matching T F h).edge q) :=
  SegmentGeometry.orientation_box T F h firstReturn

theorem interval_support_mate (p : F.Port) (c : Cell) :
    IntervalSupport T F h ((matching T F h).edge ((matching T F h).mate p)) c ↔
      IntervalSupport T F h ((matching T F h).edge p) c := by
  rw [(matching T F h).edge_mate]

theorem interval_box_mate (p : F.Port) :
    intervalBox T F h ((matching T F h).edge ((matching T F h).mate p)) =
      intervalBox T F h ((matching T F h).edge p) := by
  rw [(matching T F h).edge_mate]

theorem interval_empty_support {I : Interval T F h} {p q : F.Port}
    (firstReturn : FirstReturn T F p q 0) (endpoint : (matching T F h).edge p = I) (c : Cell) :
    ¬ IntervalSupport T F h I c := by
  rw [interval_support_at_endpoint T F h I p endpoint]
  exact SegmentGeometry.empty_support T F firstReturn c

theorem interval_empty_box {I : Interval T F h} {p q : F.Port}
    (firstReturn : FirstReturn T F p q 0) (endpoint : (matching T F h).edge p = I) :
    intervalBox T F h I = empty := by
  rw [interval_box_at_endpoint T F h I p endpoint]
  exact SegmentGeometry.empty_box T F h firstReturn

end TurmiteLean.Phase2
