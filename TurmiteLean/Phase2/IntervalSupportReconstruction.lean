import TurmiteLean.Phase2.IntervalGeometry
import TurmiteLean.GeometricSupport

namespace TurmiteLean.Phase2
open SegmentExtraction BoundingBox

variable (T : Configuration) (F : ExchangedCells) (h : Terminates T F)

/-- Membership uses the native interval quotient, independently of geometric support. -/
def InOrbit (O : IntervalOrbitClass T F h) (I : Interval T F h) : Prop :=
  intervalOrbitClass T F h I = O

theorem inOrbit_class_iff_connected (I J : Interval T F h) :
    InOrbit T F h (intervalOrbitClass T F h J) I ↔
      (GeometricSkeleton.graph T F h).Connected
        (intervalEnd T F h I).val (intervalEnd T F h J).val :=
  (intervalOrbitClass_eq_iff T F h I J).trans (interval_orbit_iff_connected T F h I J)

theorem interval_endpoint_component (I : Interval T F h) (p : F.Port)
    (endpoint : (matching T F h).edge p = I) :
    (GeometricSkeleton.graph T F h).component (intervalEnd T F h I).val =
      (GeometricSkeleton.graph T F h).component p := by
  rw [← endpoint]
  exact normalize_component T F h p

theorem inOrbit_iff_component (O : IntervalOrbitClass T F h) (I : Interval T F h) :
    InOrbit T F h O I ↔
      (GeometricSkeleton.graph T F h).component (intervalEnd T F h I).val =
        intervalOrbitComponent T F h O := by
  constructor
  · intro hi
    exact congrArg (intervalOrbitComponent T F h) hi
  · intro he
    have hh := congrArg (componentIntervalOrbit T F h) he
    exact (interval_orbit_component_left_inv T F h _).symm.trans
      (hh.trans (interval_orbit_component_left_inv T F h O))

/-- Central D3 membership theorem, using the archived edge/segment compatibility. -/
theorem inOrbit_iff_segmentIn (O : IntervalOrbitClass T F h) (I : Interval T F h) :
    InOrbit T F h O I ↔
      GeometricSupport.SegmentIn T F h (intervalOrbitComponent T F h O)
        (intervalGeometricSegment T F h I) := by
  rw [show intervalGeometricSegment T F h I = (segmentEdgeBijection T F h).toFun I from rfl,
    GeometricSupport.segmentIn_edge, inOrbit_iff_component]
  constructor
  · intro he
    exact ⟨(intervalEnd T F h I).val, interval_end_edge T F h I, he⟩
  · rintro ⟨p,hp,hc⟩
    exact (interval_endpoint_component T F h I p hp).trans hc

def OrbitSegmentSupport (O : IntervalOrbitClass T F h) (c : Cell) : Prop :=
  ∃ I : Interval T F h, InOrbit T F h O I ∧ IntervalSupport T F h I c

theorem orbit_segment_support_iff (O : IntervalOrbitClass T F h) (c : Cell) :
    OrbitSegmentSupport T F h O c ↔
      ∃ s : GeometricSegment T F,
        GeometricSupport.SegmentIn T F h (intervalOrbitComponent T F h O) s ∧
          SegmentGeometry.Support T F s c := by
  constructor
  · rintro ⟨I,hi,hc⟩
    exact ⟨intervalGeometricSegment T F h I, (inOrbit_iff_segmentIn T F h O I).mp hi, hc⟩
  · rintro ⟨s,hs,hc⟩
    let I := (intervalGeometricSegmentBijection T F h).invFun s
    have hi : intervalGeometricSegment T F h I = s := interval_geometric_segment_right_inv T F h s
    refine ⟨I, (inOrbit_iff_segmentIn T F h O I).mpr (hi.symm ▸ hs), ?_⟩
    change SegmentGeometry.Support T F (intervalGeometricSegment T F h I) c
    rw [hi]
    exact hc

def OrbitExchangedSupport (O : IntervalOrbitClass T F h) (c : Cell) : Prop :=
  GeometricSupport.ExchangedSupport T F h (intervalOrbitComponent T F h O) c

theorem orbit_exchanged_support_iff (O : IntervalOrbitClass T F h) (c : Cell) :
    OrbitExchangedSupport T F h O c ↔
      GeometricSupport.ExchangedSupport T F h (intervalOrbitComponent T F h O) c := Iff.rfl

/-- R keeps the exchanged cell; S-normalization alone need not keep its coordinate. -/
theorem component_entry_at_same_cell (p : F.Port) :
    ∃ q : EntryPort F,
      (GeometricSkeleton.graph T F h).component q.val =
        (GeometricSkeleton.graph T F h).component p ∧ q.val.cell.val = p.cell.val := by
  cases hp : entryFlag F p with
  | false =>
    let q := repairingExitToEntry T F ⟨p,hp⟩
    refine ⟨q, ?_, rfl⟩
    apply ((GeometricSkeleton.graph T F h).component_eq_iff _ _).mpr
    exact (GeometricSkeleton.graph T F h).connected_symm
      ((AlternatingGraph.Connected.refl p).repairing)
  | true => exact ⟨⟨p,hp⟩,rfl,rfl⟩

/-- Only entry endpoints in this orbit contribute their cells, never all of F. -/
theorem orbit_exchanged_support_entry (O : IntervalOrbitClass T F h) (c : Cell) :
    OrbitExchangedSupport T F h O c ↔
      ∃ I : Interval T F h, InOrbit T F h O I ∧ (intervalEnd T F h I).val.cell.val = c := by
  rw [orbit_exchanged_support_iff, GeometricSupport.exchangedSupport_ports]
  constructor
  · rintro ⟨p,hp,hc⟩
    obtain ⟨q,hq,hcell⟩ := component_entry_at_same_cell T F h p
    have he : intervalEnd T F h (intervalOfEntry T F h q) = q := intervalEntry_of_entry T F h q
    refine ⟨intervalOfEntry T F h q, ?_, ?_⟩
    · apply (inOrbit_iff_component T F h O _).mpr
      rw [he]
      exact hq.trans hp
    · rw [he]
      exact hcell.trans hc
  · rintro ⟨I,hi,hc⟩
    exact ⟨(intervalEnd T F h I).val, (inOrbit_iff_component T F h O I).mp hi, hc⟩

def OrbitSupport (O : IntervalOrbitClass T F h) (c : Cell) : Prop :=
  OrbitSegmentSupport T F h O c ∨ OrbitExchangedSupport T F h O c

/-- Reindex C1's exact physical arc-support decomposition through the D2 bijection. -/
theorem orbit_support_reconstruction (O : IntervalOrbitClass T F h) (c : Cell) :
    OrbitSupport T F h O c ↔
      (F.switchConfiguration T).CurveSupport
        ((intervalOrbitReconstructionBijection T F h).toFun O).val c := by
  rw [OrbitSupport, orbit_segment_support_iff, orbit_exchanged_support_iff]
  exact (GeometricSupport.support_decomposition T F h (intervalOrbitComponent T F h O) c).symm

theorem orbit_support_finite (O : IntervalOrbitClass T F h) :
    FiniteSupport (OrbitSupport T F h O) := by
  obtain ⟨cs,hcs⟩ := GeometricSupport.every_affected_support_finite T F h
    ((intervalOrbitReconstructionBijection T F h).toFun O)
  exact ⟨cs, fun c => (orbit_support_reconstruction T F h O c).trans (hcs c)⟩

theorem orbit_support_intervals (O : IntervalOrbitClass T F h) (c : Cell) :
    OrbitSupport T F h O c ↔
      ∃ I : Interval T F h, InOrbit T F h O I ∧
        (IntervalSupport T F h I c ∨ (intervalEnd T F h I).val.cell.val = c) := by
  rw [OrbitSupport, orbit_exchanged_support_entry]
  constructor
  · rintro (⟨I,hi,hc⟩ | ⟨I,hi,hc⟩)
    · exact ⟨I,hi,Or.inl hc⟩
    · exact ⟨I,hi,Or.inr hc⟩
  · rintro ⟨I,hi,hc | hc⟩
    · exact Or.inl ⟨I,hi,hc⟩
    · exact Or.inr ⟨I,hi,hc⟩

theorem orbit_has_interval (O : IntervalOrbitClass T F h) :
    ∃ I : Interval T F h, InOrbit T F h O I := by
  induction O using Quotient.inductionOn with
  | h I => exact ⟨I,rfl⟩

theorem orbit_exchanged_support_nonempty (O : IntervalOrbitClass T F h) :
    ∃ c : Cell, OrbitExchangedSupport T F h O c := by
  obtain ⟨I,hi⟩ := orbit_has_interval T F h O
  exact ⟨(intervalEnd T F h I).val.cell.val, (orbit_exchanged_support_entry T F h O _).mpr ⟨I,hi,rfl⟩⟩

theorem orbit_exchanged_support_port (p : F.Port) :
    OrbitExchangedSupport T F h (intervalOrbitClass T F h ((matching T F h).edge p)) p.cell.val := by
  rw [orbit_exchanged_support_iff, GeometricSupport.exchangedSupport_ports]
  exact ⟨p, (interval_endpoint_component T F h _ p rfl).symm, rfl⟩

end TurmiteLean.Phase2
