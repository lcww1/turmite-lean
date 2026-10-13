import TurmiteLean.Phase2.SegmentPermutation
import TurmiteLean.ReconstructionBijection

namespace TurmiteLean.Phase2
open SegmentExtraction

variable (T : Configuration) (F : ExchangedCells) (h : Terminates T F)

/-- The two geometric matching flips cancel in Q = S after R. -/
theorem product_entryFlag (p : F.Port) :
    entryFlag F ((GeometricSkeleton.graph T F h).Q p) = entryFlag F p := by
  change entryFlag F ((matching T F h).mate
    ((GeometricSkeleton.repairingMatching T F).mate p)) = _
  rw [segment_flip, repairing_flip, Bool.not_not]

theorem power_entryFlag (n : Nat) (p : F.Port) :
    entryFlag F ((GeometricSkeleton.graph T F h).power n p) = entryFlag F p := by
  induction n with
  | zero => rfl
  | succ n ih => rw [AlternatingGraph.power_succ, product_entryFlag, ih]

theorem port_orbit_preserves_entryFlag {p q : F.Port}
    (orbit : (GeometricSkeleton.graph T F h).Orbit p q) : entryFlag F p = entryFlag F q := by
  obtain ⟨m, n, he⟩ := orbit
  exact (power_entryFlag T F h m p).symm.trans
    ((congrArg (entryFlag F) he).trans (power_entryFlag T F h n q))

theorem no_exit_entry_orbit (p q : EntryPort F) :
    ¬ (GeometricSkeleton.graph T F h).Orbit ((matching T F h).mate p.val) q.val := by
  intro ho
  have flags := port_orbit_preserves_entryFlag T F h ho
  rw [segment_flip, show entryFlag F p.val = true from p.property,
    show entryFlag F q.val = true from q.property] at flags
  cases flags

/-- Connectivity has only its entry-orbit alternative when both ports are entries. -/
theorem entry_orbit_iff_connected (p q : EntryPort F) :
    (GeometricSkeleton.graph T F h).Orbit p.val q.val ↔
      (GeometricSkeleton.graph T F h).Connected p.val q.val := by
  constructor
  · exact (GeometricSkeleton.graph T F h).orbit_connected
  · intro hc
    rcases ((GeometricSkeleton.graph T F h).connected_iff_two_orbits _ _).mp hc with ho | ho
    · exact ho
    · exact False.elim (no_exit_entry_orbit T F h p q ho)

/-- Both relations retain their independent iterate definitions. -/
theorem interval_orbit_iff_port_orbit (I J : Interval T F h) :
    IntervalOrbit T F h I J ↔
      (GeometricSkeleton.graph T F h).Orbit
        (intervalEnd T F h I).val (intervalEnd T F h J).val := by
  constructor
  · rintro ⟨m, n, he⟩
    refine ⟨m, n, ?_⟩
    rw [← interval_power_end, ← interval_power_end]
    exact congrArg (fun K => (intervalEnd T F h K).val) he
  · intro ho
    have injectiveEnd {K L : Interval T F h}
        (he : (intervalEnd T F h K).val = (intervalEnd T F h L).val) : K = L := by
      have he' : intervalEntry T F h K = intervalEntry T F h L := Subtype.ext he
      exact (intervalOfEntry_entry T F h K).symm.trans
        ((congrArg (intervalOfEntry T F h) he').trans (intervalOfEntry_entry T F h L))
    rcases ((GeometricSkeleton.graph T F h).orbit_iff_forward_or_backward _ _).mp ho with
      ⟨n, hn⟩ | ⟨n, hn⟩
    · exact ⟨n, 0, injectiveEnd ((interval_power_end T F h n I).trans hn)⟩
    · exact ⟨0, n, injectiveEnd ((interval_power_end T F h n J).trans hn).symm⟩

/-- Principal intermediate D2 theorem; neither side defines the other. -/
theorem interval_orbit_iff_connected (I J : Interval T F h) :
    IntervalOrbit T F h I J ↔
      (GeometricSkeleton.graph T F h).Connected
        (intervalEnd T F h I).val (intervalEnd T F h J).val :=
  (interval_orbit_iff_port_orbit T F h I J).trans
    (entry_orbit_iff_connected T F h _ _)

theorem normalize_component (p : F.Port) :
    (GeometricSkeleton.graph T F h).component (normalize T F h p) =
      (GeometricSkeleton.graph T F h).component p := by
  by_cases hp : entryFlag F p = true
  · simp [normalize, hp]
  · simp only [normalize, ite_eq_right hp]
    apply ((GeometricSkeleton.graph T F h).component_eq_iff _ _).mpr
    exact (GeometricSkeleton.graph T F h).connected_symm
      ((AlternatingGraph.Connected.refl p).segment)

/-- Forward quotient lift, defined by the canonical entry endpoint. -/
noncomputable def intervalOrbitComponent : IntervalOrbitClass T F h →
    (GeometricSkeleton.graph T F h).Component :=
  Quotient.lift (fun I => (GeometricSkeleton.graph T F h).component (intervalEnd T F h I).val)
    (fun I J ho => ((GeometricSkeleton.graph T F h).component_eq_iff _ _).mpr
      ((interval_orbit_iff_connected T F h I J).mp ho))

theorem intervalOrbitComponent_class (I : Interval T F h) :
    intervalOrbitComponent T F h (intervalOrbitClass T F h I) =
      (GeometricSkeleton.graph T F h).component (intervalEnd T F h I).val := rfl

/-- Inverse lift: normalize any port of a component, without choosing its orientation. -/
noncomputable def componentIntervalOrbit : (GeometricSkeleton.graph T F h).Component →
    IntervalOrbitClass T F h :=
  Quotient.lift (fun p => intervalOrbitClass T F h
    (intervalOfEntry T F h (normalizedEntry T F h p))) (by
      intro p q hc
      apply (intervalOrbitClass_eq_iff T F h _ _).mpr
      apply (interval_orbit_iff_connected T F h _ _).mpr
      rw [show intervalEnd T F h (intervalOfEntry T F h (normalizedEntry T F h p)) =
        normalizedEntry T F h p from intervalEntry_of_entry T F h _,
        show intervalEnd T F h (intervalOfEntry T F h (normalizedEntry T F h q)) =
        normalizedEntry T F h q from intervalEntry_of_entry T F h _]
      apply ((GeometricSkeleton.graph T F h).component_eq_iff _ _).mp
      exact (normalize_component T F h p).trans
        ((((GeometricSkeleton.graph T F h).component_eq_iff _ _).mpr hc).trans
          (normalize_component T F h q).symm))

theorem interval_orbit_component_left_inv (O : IntervalOrbitClass T F h) :
    componentIntervalOrbit T F h (intervalOrbitComponent T F h O) = O := by
  induction O using Quotient.inductionOn with
  | h I =>
    change intervalOrbitClass T F h
      (intervalOfEntry T F h (normalizedEntry T F h (intervalEnd T F h I).val)) =
        intervalOrbitClass T F h I
    have hn : normalizedEntry T F h (intervalEnd T F h I).val = intervalEnd T F h I := by
      apply Subtype.ext
      simp [normalizedEntry, normalize,
        show entryFlag F (intervalEnd T F h I).val = true from (intervalEnd T F h I).property]
    rw [hn]
    exact congrArg (intervalOrbitClass T F h) (intervalOfEntry_entry T F h I)

theorem interval_orbit_component_right_inv (C : (GeometricSkeleton.graph T F h).Component) :
    intervalOrbitComponent T F h (componentIntervalOrbit T F h C) = C := by
  induction C using Quotient.inductionOn with
  | h p =>
    change (GeometricSkeleton.graph T F h).component
      (intervalEnd T F h (intervalOfEntry T F h (normalizedEntry T F h p))).val = _
    rw [show intervalEnd T F h (intervalOfEntry T F h (normalizedEntry T F h p)) =
      normalizedEntry T F h p from intervalEntry_of_entry T F h _]
    exact normalize_component T F h p

noncomputable def intervalOrbitComponentBijection :
    Bijection (IntervalOrbitClass T F h) (GeometricSkeleton.graph T F h).Component where
  toFun := intervalOrbitComponent T F h
  invFun := componentIntervalOrbit T F h
  left_inv := interval_orbit_component_left_inv T F h
  right_inv := interval_orbit_component_right_inv T F h

/-- Principal D2 result: compose with the independently defined B2 curve reconstruction. -/
noncomputable def intervalOrbitReconstructionBijection :
    Bijection (IntervalOrbitClass T F h) (F.AffectedComponents (F.switchConfiguration T)) :=
  (intervalOrbitComponentBijection T F h).trans (Reconstruction.reconstructionBijection T F h)

theorem interval_reconstruction_class (I : Interval T F h) :
    (intervalOrbitReconstructionBijection T F h).toFun (intervalOrbitClass T F h I) =
      Reconstruction.newComponent T F (intervalEnd T F h I).val := rfl

theorem interval_reconstruction_eq_iff (I J : Interval T F h) :
    (intervalOrbitReconstructionBijection T F h).toFun (intervalOrbitClass T F h I) =
      (intervalOrbitReconstructionBijection T F h).toFun (intervalOrbitClass T F h J) ↔
        IntervalOrbit T F h I J := by
  rw [interval_reconstruction_class, interval_reconstruction_class,
    Reconstruction.newComponent_eq_iff T F h,
    (GeometricSkeleton.graph T F h).component_eq_iff]
  exact (interval_orbit_iff_connected T F h I J).symm

noncomputable def intervalOrbitPairBijection :
    Bijection (IntervalOrbitClass T F h) (GeometricSkeleton.graph T F h).OrbitPair :=
  (intervalOrbitComponentBijection T F h).trans
    (GeometricSkeleton.graph T F h).componentOrbitPairBijection

theorem interval_orbit_pair_class (I : Interval T F h) :
    (intervalOrbitPairBijection T F h).toFun (intervalOrbitClass T F h I) =
      (GeometricSkeleton.graph T F h).orbitPair
        ((GeometricSkeleton.graph T F h).orbitClass (intervalEnd T F h I).val) := rfl

theorem interval_orbit_pair_members (I : Interval T F h)
    (o : (GeometricSkeleton.graph T F h).OrbitClass) :
    (GeometricSkeleton.graph T F h).PairContains
      ((intervalOrbitPairBijection T F h).toFun (intervalOrbitClass T F h I)) o ↔
        o = (GeometricSkeleton.graph T F h).orbitClass (intervalEnd T F h I).val ∨
        o = (GeometricSkeleton.graph T F h).orbitClass
          ((matching T F h).mate (intervalEnd T F h I).val) :=
  (GeometricSkeleton.graph T F h).orbitPair_members _ _

/-- An explicit two-element fibre for each representative interval, with canonical entry first. -/
noncomputable def intervalOrbitFiberBijection (I : Interval T F h) :
    Bijection Bool {o : (GeometricSkeleton.graph T F h).OrbitClass //
      (GeometricSkeleton.graph T F h).orbitComponent o =
        intervalOrbitComponent T F h (intervalOrbitClass T F h I)} :=
  (GeometricSkeleton.graph T F h).componentOrbitFiberBijection (intervalEnd T F h I).val

theorem interval_orbit_fiber_entry (I : Interval T F h) :
    ((intervalOrbitFiberBijection T F h I).toFun false).val =
      (GeometricSkeleton.graph T F h).orbitClass (intervalEnd T F h I).val := rfl

theorem interval_orbit_fiber_exit (I : Interval T F h) :
    ((intervalOrbitFiberBijection T F h I).toFun true).val =
      (GeometricSkeleton.graph T F h).orbitClass
        ((matching T F h).mate (intervalEnd T F h I).val) := rfl

/-- The fibre result holds for every native orbit class, without a nonempty carrier assumption. -/
theorem interval_orbit_two_full_orbit_fiber (O : IntervalOrbitClass T F h) :
    Nonempty (Bijection Bool {o : (GeometricSkeleton.graph T F h).OrbitClass //
      (GeometricSkeleton.graph T F h).orbitComponent o = intervalOrbitComponent T F h O}) := by
  induction O using Quotient.inductionOn with
  | h I => exact ⟨intervalOrbitFiberBijection T F h I⟩

theorem interval_orbit_full_orbits_distinct (I : Interval T F h) :
    (GeometricSkeleton.graph T F h).orbitClass (intervalEnd T F h I).val ≠
      (GeometricSkeleton.graph T F h).orbitClass
        ((matching T F h).mate (intervalEnd T F h I).val) :=
  ((GeometricSkeleton.graph T F h).component_exactly_two_orbits _).1

theorem interval_orbit_fiber_cardinality (O : IntervalOrbitClass T F h) :
    HasCardinality {o : (GeometricSkeleton.graph T F h).OrbitClass //
      (GeometricSkeleton.graph T F h).orbitComponent o = intervalOrbitComponent T F h O} 2 := by
  obtain ⟨e⟩ := interval_orbit_two_full_orbit_fiber T F h O
  exact ⟨e.symm.trans boolBijection⟩

end TurmiteLean.Phase2
