import TurmiteLean.Phase2.IntervalSupportReconstruction
import TurmiteLean.BoundingBoxReconstruction

namespace TurmiteLean.Phase2
open SegmentExtraction BoundingBox

variable (T : Configuration) (F : ExchangedCells) (h : Terminates T F)

/-- The archived finite S-edge enumeration enumerates exactly the native interval carrier. -/
noncomputable def intervalLabels : List (Interval T F h) :=
  BoundingBoxReconstruction.segmentEdges T F h

theorem interval_labels_cover (I : Interval T F h) : I ∈ intervalLabels T F h :=
  BoundingBoxReconstruction.segmentEdges_cover T F h I

noncomputable def orbitIntervalContribution (O : IntervalOrbitClass T F h)
    (I : Interval T F h) : OptionalBox := by
  classical
  exact if InOrbit T F h O I then intervalBox T F h I else empty

noncomputable def orbitEntryContribution (O : IntervalOrbitClass T F h)
    (I : Interval T F h) : OptionalBox := by
  classical
  exact if InOrbit T F h O I then point (intervalEnd T F h I).val.cell.val else empty

noncomputable def orbitSegmentBoxOn (O : IntervalOrbitClass T F h)
    (intervals : List (Interval T F h)) : OptionalBox :=
  unionList (intervals.map (orbitIntervalContribution T F h O))

noncomputable def orbitExchangedBoxOn (O : IntervalOrbitClass T F h)
    (intervals : List (Interval T F h)) : OptionalBox :=
  unionList (intervals.map (orbitEntryContribution T F h O))

/-- Independently constructed from raw interval boxes and this orbit's entry-end cells. -/
noncomputable def orbitBoxOn (O : IntervalOrbitClass T F h)
    (intervals : List (Interval T F h)) : OptionalBox :=
  hull (orbitSegmentBoxOn T F h O intervals) (orbitExchangedBoxOn T F h O intervals)

theorem orbit_box_on_exact (O : IntervalOrbitClass T F h)
    (intervals : List (Interval T F h)) (covers : ∀ I, I ∈ intervals) :
    Exact (OrbitSupport T F h O) (orbitBoxOn T F h O intervals) := by
  classical
  have hs := exact_family intervals
    (fun I c => InOrbit T F h O I ∧ IntervalSupport T F h I c)
    (orbitIntervalContribution T F h O)
    (fun I _ => BoundingBoxReconstruction.exact_restrict (interval_box_exact T F h I) _)
  have hx := exact_family intervals
    (fun I c => InOrbit T F h O I ∧ (intervalEnd T F h I).val.cell.val = c)
    (orbitEntryContribution T F h O)
    (fun I _ => BoundingBoxReconstruction.exact_restrict (BoundingBoxReconstruction.exact_point _) _)
  have he : OrbitSupport T F h O =
      (fun c => (∃ I, I ∈ intervals ∧ InOrbit T F h O I ∧ IntervalSupport T F h I c) ∨
        ∃ I, I ∈ intervals ∧ InOrbit T F h O I ∧ (intervalEnd T F h I).val.cell.val = c) := by
    funext c
    apply propext
    rw [OrbitSupport, orbit_exchanged_support_entry]
    constructor
    · rintro (⟨I,hi,hc⟩ | ⟨I,hi,hc⟩)
      · exact Or.inl ⟨I,covers I,hi,hc⟩
      · exact Or.inr ⟨I,covers I,hi,hc⟩
    · rintro (⟨I,_,hi,hc⟩ | ⟨I,_,hi,hc⟩)
      · exact Or.inl ⟨I,hi,hc⟩
      · exact Or.inr ⟨I,hi,hc⟩
  rw [he]
  exact exact_hull hs hx

noncomputable def orbitBox (O : IntervalOrbitClass T F h) : OptionalBox :=
  orbitBoxOn T F h O (intervalLabels T F h)

theorem orbit_box_exact (O : IntervalOrbitClass T F h) :
    Exact (OrbitSupport T F h O) (orbitBox T F h O) :=
  orbit_box_on_exact T F h O _ (interval_labels_cover T F h)

theorem orbit_box_supportBox (O : IntervalOrbitClass T F h) :
    orbitBox T F h O = supportBox (OrbitSupport T F h O) (orbit_support_finite T F h O) :=
  exact_unique (orbit_box_exact T F h O) (supportBox_exact _ _)

/-- Principal D3 theorem, obtained by exact support transfer and uniqueness. -/
theorem orbit_box_curveBox (O : IntervalOrbitClass T F h) :
    orbitBox T F h O = BoundingBoxReconstruction.curveBox T F h
      ((intervalOrbitReconstructionBijection T F h).toFun O) := by
  apply exact_unique (orbit_box_exact T F h O)
  have he : OrbitSupport T F h O = (F.switchConfiguration T).CurveSupport
      ((intervalOrbitReconstructionBijection T F h).toFun O).val :=
    funext (fun c => propext (orbit_support_reconstruction T F h O c))
  rw [he]
  exact BoundingBoxReconstruction.curveBox_exact T F h _

theorem orbit_box_skeletonBox (O : IntervalOrbitClass T F h) :
    orbitBox T F h O = BoundingBoxReconstruction.skeletonBox T F h
      (intervalOrbitComponent T F h O) :=
  (orbit_box_curveBox T F h O).trans
    (BoundingBoxReconstruction.bounding_box_reconstruction T F h (intervalOrbitComponent T F h O))

theorem orbit_box_extrema (O : IntervalOrbitClass T F h) :
    extrema (orbitBox T F h O) = extrema (BoundingBoxReconstruction.curveBox T F h
      ((intervalOrbitReconstructionBijection T F h).toFun O)) :=
  congrArg extrema (orbit_box_curveBox T F h O)

theorem orbit_box_on_enumeration (O : IntervalOrbitClass T F h)
    (as bs : List (Interval T F h)) (ha : ∀ I, I ∈ as) (hb : ∀ I, I ∈ bs) :
    orbitBoxOn T F h O as = orbitBoxOn T F h O bs :=
  exact_unique (orbit_box_on_exact T F h O as ha) (orbit_box_on_exact T F h O bs hb)

/-- Order and repetition invariance also hold for partial lists with the same members. -/
theorem orbit_box_on_membership (O : IntervalOrbitClass T F h)
    (as bs : List (Interval T F h)) (same : ∀ I, I ∈ as ↔ I ∈ bs) :
    orbitBoxOn T F h O as = orbitBoxOn T F h O bs := by
  have mapped (box : Interval T F h → OptionalBox) :
      ∀ b, b ∈ as.map box ↔ b ∈ bs.map box := by
    intro b
    simp only [List.mem_map]
    constructor
    · rintro ⟨I,hi,he⟩
      exact ⟨I,(same I).mp hi,he⟩
    · rintro ⟨I,hi,he⟩
      exact ⟨I,(same I).mpr hi,he⟩
  unfold orbitBoxOn orbitSegmentBoxOn orbitExchangedBoxOn
  rw [unionList_enumeration _ _ (mapped (orbitIntervalContribution T F h O)),
    unionList_enumeration _ _ (mapped (orbitEntryContribution T F h O))]

theorem orbit_box_on_repeat (O : IntervalOrbitClass T F h)
    (I : Interval T F h) (intervals : List (Interval T F h)) :
    orbitBoxOn T F h O (I :: I :: intervals) = orbitBoxOn T F h O (I :: intervals) := by
  apply orbit_box_on_membership
  intro J
  simp only [List.mem_cons]
  constructor
  · rintro (he | he | hm)
    · exact Or.inl he
    · exact Or.inl he
    · exact Or.inr hm
  · rintro (he | hm)
    · exact Or.inl he
    · exact Or.inr (Or.inr hm)

theorem orbit_box_representative (I J : Interval T F h) (same : IntervalOrbit T F h I J) :
    orbitBox T F h (intervalOrbitClass T F h I) = orbitBox T F h (intervalOrbitClass T F h J) :=
  congrArg (orbitBox T F h) ((intervalOrbitClass_eq_iff T F h I J).mpr same)

theorem orbit_box_orientation (p : F.Port) :
    orbitBox T F h (intervalOrbitClass T F h ((matching T F h).edge ((matching T F h).mate p))) =
      orbitBox T F h (intervalOrbitClass T F h ((matching T F h).edge p)) := by
  rw [(matching T F h).edge_mate]

theorem orbit_box_nonempty (O : IntervalOrbitClass T F h) : orbitBox T F h O ≠ empty := by
  intro he
  obtain ⟨c,hc⟩ := orbit_exchanged_support_nonempty T F h O
  have contains := (orbit_box_exact T F h O).1 c (Or.inr hc)
  rw [he] at contains
  exact contains

theorem orbit_box_edge_skeleton (p : F.Port) :
    orbitBox T F h (intervalOrbitClass T F h ((matching T F h).edge p)) =
      BoundingBoxReconstruction.skeletonBox T F h ((GeometricSkeleton.graph T F h).component p) := by
  rw [orbit_box_skeletonBox, intervalOrbitComponent_class,
    interval_endpoint_component T F h _ p rfl]

theorem orbit_box_edge_curve (p : F.Port) :
    orbitBox T F h (intervalOrbitClass T F h ((matching T F h).edge p)) =
      BoundingBoxReconstruction.curveBox T F h (Reconstruction.newComponent T F p) := by
  rw [orbit_box_edge_skeleton, ← BoundingBoxReconstruction.bounding_box_reconstruction,
    Reconstruction.reconstruction_port]

end TurmiteLean.Phase2
