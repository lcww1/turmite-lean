import TurmiteLean.Phase2.EntryPorts
import TurmiteLean.GeometricExamples
import TurmiteLean.BoundingBoxCounterexamples

namespace TurmiteLean.Phase2
open SegmentExtraction

variable (T : Configuration) (F : ExchangedCells) (h : Terminates T F)

/-- Q on entries: new internal arc, then the surviving segment. -/
noncomputable def entryProduct (p : EntryPort F) : EntryPort F :=
  segmentExitToEntry T F h (repairingEntryToExit T F p)

noncomputable def entryProductInverse (p : EntryPort F) : EntryPort F :=
  repairingExitToEntry T F (segmentEntryToExit T F h p)

theorem entry_product_val (p : EntryPort F) :
    (entryProduct T F h p).val = (GeometricSkeleton.graph T F h).Q p.val := rfl

theorem entry_inverse_val (p : EntryPort F) :
    (entryProductInverse T F h p).val = (GeometricSkeleton.graph T F h).Qinv p.val := rfl

theorem entry_product_left_inv (p : EntryPort F) :
    entryProductInverse T F h (entryProduct T F h p) = p :=
  Subtype.ext ((GeometricSkeleton.graph T F h).qinv_q p.val)

theorem entry_product_right_inv (p : EntryPort F) :
    entryProduct T F h (entryProductInverse T F h p) = p :=
  Subtype.ext ((GeometricSkeleton.graph T F h).q_qinv p.val)

noncomputable def entryProductBijection : Bijection (EntryPort F) (EntryPort F) where
  toFun := entryProduct T F h
  invFun := entryProductInverse T F h
  left_inv := entry_product_left_inv T F h
  right_inv := entry_product_right_inv T F h

/-- On exit starts the forward physical traversal is Qinv, not Q. -/
noncomputable def exitProductInverse (p : ExitPort F) : ExitPort F :=
  repairingEntryToExit T F (segmentExitToEntry T F h p)

noncomputable def exitProduct (p : ExitPort F) : ExitPort F :=
  segmentEntryToExit T F h (repairingExitToEntry T F p)

theorem exit_product_val (p : ExitPort F) :
    (exitProduct T F h p).val = (GeometricSkeleton.graph T F h).Q p.val := rfl

theorem exit_inverse_val (p : ExitPort F) :
    (exitProductInverse T F h p).val = (GeometricSkeleton.graph T F h).Qinv p.val := rfl

noncomputable def exitProductBijection : Bijection (ExitPort F) (ExitPort F) where
  toFun := exitProduct T F h
  invFun := exitProductInverse T F h
  left_inv p := Subtype.ext ((GeometricSkeleton.graph T F h).qinv_q p.val)
  right_inv p := Subtype.ext ((GeometricSkeleton.graph T F h).q_qinv p.val)

/-- Transport Q restricted to entries through the canonical S-edge/entry-end bijection. -/
noncomputable def segmentPermutation : Bijection (Interval T F h) (Interval T F h) :=
  (intervalEntryBijection T F h).trans
    ((entryProductBijection T F h).trans (intervalEntryBijection T F h).symm)

noncomputable def intervalSuccessor (I : Interval T F h) : Interval T F h :=
  (segmentPermutation T F h).toFun I

noncomputable def intervalPredecessor (I : Interval T F h) : Interval T F h :=
  (segmentPermutation T F h).invFun I

theorem segment_successor_conjugate_definition (I : Interval T F h) :
    intervalSuccessor T F h I =
      intervalOfEntry T F h (entryProduct T F h (intervalEnd T F h I)) := rfl

theorem segment_predecessor_conjugate_definition (I : Interval T F h) :
    intervalPredecessor T F h I =
      intervalOfEntry T F h (entryProductInverse T F h (intervalEnd T F h I)) := rfl

theorem segment_left_inv (I : Interval T F h) :
    intervalPredecessor T F h (intervalSuccessor T F h I) = I :=
  (segmentPermutation T F h).left_inv I

theorem segment_right_inv (I : Interval T F h) :
    intervalSuccessor T F h (intervalPredecessor T F h I) = I :=
  (segmentPermutation T F h).right_inv I

/-- Principal D1 formula: the next interval starts at the actual new arc's exit. -/
theorem segment_successor_formula (I : Interval T F h) :
    intervalSuccessor T F h I =
      (matching T F h).edge
        ((GeometricSkeleton.repairingMatching T F).mate (intervalEnd T F h I).val) := by
  exact (matching T F h).edge_mate _

theorem segment_successor_end (I : Interval T F h) :
    intervalEnd T F h (intervalSuccessor T F h I) =
      entryProduct T F h (intervalEnd T F h I) :=
  intervalEntry_of_entry T F h _

theorem segment_predecessor_end (I : Interval T F h) :
    intervalEnd T F h (intervalPredecessor T F h I) =
      entryProductInverse T F h (intervalEnd T F h I) :=
  intervalEntry_of_entry T F h _

theorem segment_successor_start_port (I : Interval T F h) :
    (intervalStart T F h (intervalSuccessor T F h I)).val =
      (GeometricSkeleton.repairingMatching T F).mate (intervalEnd T F h I).val := by
  change (matching T F h).mate (intervalEnd T F h (intervalSuccessor T F h I)).val = _
  rw [segment_successor_end]
  exact (matching T F h).involutive _

theorem segment_successor_start (I : Interval T F h) :
    intervalStart T F h (intervalSuccessor T F h I) =
      exitProductInverse T F h (intervalStart T F h I) := by
  apply Subtype.ext
  rw [segment_successor_start_port]
  change _ = (GeometricSkeleton.repairingMatching T F).mate
    ((matching T F h).mate ((matching T F h).mate (intervalEnd T F h I).val))
  rw [(matching T F h).involutive]

/-- Iterates are defined from the interval successor itself, independently of curves. -/
noncomputable def intervalPower : Nat → Interval T F h → Interval T F h
  | 0, I => I
  | n + 1, I => intervalSuccessor T F h (intervalPower n I)

theorem interval_power_zero (I : Interval T F h) : intervalPower T F h 0 I = I := rfl

theorem interval_power_succ (n : Nat) (I : Interval T F h) :
    intervalPower T F h (n + 1) I = intervalSuccessor T F h (intervalPower T F h n I) := rfl

theorem interval_power_add (m n : Nat) (I : Interval T F h) :
    intervalPower T F h (m + n) I = intervalPower T F h m (intervalPower T F h n I) := by
  induction m with
  | zero => simp [intervalPower]
  | succ m ih =>
    simpa [Nat.succ_add, intervalPower] using congrArg (intervalSuccessor T F h) ih

theorem interval_power_end (n : Nat) (I : Interval T F h) :
    (intervalEnd T F h (intervalPower T F h n I)).val =
      (GeometricSkeleton.graph T F h).power n (intervalEnd T F h I).val := by
  induction n with
  | zero => rfl
  | succ n ih =>
    calc
      (intervalEnd T F h (intervalPower T F h (n+1) I)).val =
          (GeometricSkeleton.graph T F h).Q
            (intervalEnd T F h (intervalPower T F h n I)).val :=
        congrArg Subtype.val (segment_successor_end T F h _)
      _ = (GeometricSkeleton.graph T F h).Q
          ((GeometricSkeleton.graph T F h).power n (intervalEnd T F h I).val) :=
        congrArg (GeometricSkeleton.graph T F h).Q ih
      _ = (GeometricSkeleton.graph T F h).power (n+1) (intervalEnd T F h I).val := rfl

/-- Native common-forward-iterate relation; it does not mention connectivity. -/
def IntervalOrbit (I J : Interval T F h) : Prop :=
  ∃ m n, intervalPower T F h m I = intervalPower T F h n J

theorem interval_orbit_refl (I : Interval T F h) : IntervalOrbit T F h I I := ⟨0, 0, rfl⟩

theorem interval_orbit_symm {I J : Interval T F h} :
    IntervalOrbit T F h I J → IntervalOrbit T F h J I := by
  rintro ⟨m, n, he⟩
  exact ⟨n, m, he.symm⟩

theorem interval_orbit_trans {I J K : Interval T F h} :
    IntervalOrbit T F h I J → IntervalOrbit T F h J K → IntervalOrbit T F h I K := by
  rintro ⟨m, n, he⟩ ⟨k, l, hf⟩
  refine ⟨k+m, n+l, ?_⟩
  calc
    intervalPower T F h (k+m) I = intervalPower T F h k (intervalPower T F h m I) :=
      interval_power_add T F h _ _ _
    _ = intervalPower T F h k (intervalPower T F h n J) := congrArg (intervalPower T F h k) he
    _ = intervalPower T F h n (intervalPower T F h k J) := by
      rw [← interval_power_add, ← interval_power_add, Nat.add_comm k n]
    _ = intervalPower T F h n (intervalPower T F h l K) := congrArg (intervalPower T F h n) hf
    _ = intervalPower T F h (n+l) K := (interval_power_add T F h _ _ _).symm

def intervalOrbitSetoid : Setoid (Interval T F h) where
  r := IntervalOrbit T F h
  iseqv := ⟨interval_orbit_refl T F h, interval_orbit_symm T F h, interval_orbit_trans T F h⟩

def IntervalOrbitClass := Quotient (intervalOrbitSetoid T F h)
def intervalOrbitClass (I : Interval T F h) : IntervalOrbitClass T F h := Quotient.mk _ I

theorem intervalOrbitClass_eq_iff (I J : Interval T F h) :
    intervalOrbitClass T F h I = intervalOrbitClass T F h J ↔ IntervalOrbit T F h I J :=
  ⟨Quotient.exact, fun he => Quotient.sound (s := intervalOrbitSetoid T F h) he⟩

/-- The routing statement uses the actual two old tile arcs, with no lap/site labels. -/
theorem physical_local_routing (a c : EntryPort F) (b d : F.Port)
    (sameCell : a.val.cell = c.val.cell) (distinct : a ≠ c)
    (old_ab : (SequentialRepairing.localMatching T F).mate a.val = b)
    (old_cd : (SequentialRepairing.localMatching T F).mate c.val = d) :
    intervalSuccessor T F h (intervalOfEntry T F h a) = (matching T F h).edge d ∧
    (intervalStart T F h (intervalSuccessor T F h (intervalOfEntry T F h a))).val = d ∧
    intervalSuccessor T F h (intervalOfEntry T F h c) = (matching T F h).edge b ∧
    (intervalStart T F h (intervalSuccessor T F h (intervalOfEntry T F h c))).val = b := by
  have hac := entry_other_opposite F a c sameCell distinct
  have hca := entry_other_opposite F c a sameCell.symm (Ne.symm distinct)
  have had : (GeometricSkeleton.repairingMatching T F).mate a.val = d := by
    rw [repairing_other_old_exit, ← hac, old_cd]
  have hcb : (GeometricSkeleton.repairingMatching T F).mate c.val = b := by
    rw [repairing_other_old_exit, ← hca, old_ab]
  have enda : intervalEnd T F h (intervalOfEntry T F h a) = a := intervalEntry_of_entry T F h a
  have endc : intervalEnd T F h (intervalOfEntry T F h c) = c := intervalEntry_of_entry T F h c
  constructor
  · rw [segment_successor_formula, enda, had]
  constructor
  · rw [segment_successor_start_port, enda, had]
  constructor
  · rw [segment_successor_formula, endc, hcb]
  · rw [segment_successor_start_port, endc, hcb]

theorem parallel_interval_fixed (p : F.Port)
    (parallel : (matching T F h).mate p = (GeometricSkeleton.repairingMatching T F).mate p) :
    intervalSuccessor T F h ((matching T F h).edge p) = (matching T F h).edge p := by
  have hr : (GeometricSkeleton.repairingMatching T F).mate ((matching T F h).mate p) = p := by
    rw [parallel]
    exact (GeometricSkeleton.repairingMatching T F).involutive p
  rw [segment_successor_formula]
  change (matching T F h).edge
    ((GeometricSkeleton.repairingMatching T F).mate (normalize T F h p)) = _
  cases hp : entryFlag F p <;>
    simp [normalize, hp, hr, ← parallel, (matching T F h).edge_mate]

theorem no_interval_of_empty (empty : F.cells = []) (I : Interval T F h) : False := by
  induction I using Quotient.inductionOn with
  | h p => simpa [ExchangedCells.Contains, empty] using p.cell.property

theorem no_interval_orbit_of_empty (empty : F.cells = []) (O : IntervalOrbitClass T F h) : False := by
  induction O using Quotient.inductionOn with
  | h I => exact no_interval_of_empty T F h empty I

theorem empty_orbit_cardinality (empty : F.cells = []) :
    HasCardinality (IntervalOrbitClass T F h) 0 := by
  exact ⟨⟨fun O => False.elim (no_interval_orbit_of_empty T F h empty O),
    Fin.elim0, fun O => False.elim (no_interval_orbit_of_empty T F h empty O),
    fun i => Fin.elim0 i⟩⟩

theorem intervals_of_distinct_entries (a c : EntryPort F) (distinct : a ≠ c) :
    intervalOfEntry T F h a ≠ intervalOfEntry T F h c := by
  intro he
  have hn := congrArg (intervalEntry T F h) he
  rw [intervalEntry_of_entry, intervalEntry_of_entry] at hn
  exact distinct hn

namespace Examples
open GeometricExamples

theorem empty_labels (T : Configuration) :
    HasCardinality (Interval T empty (empty_terminates T)) 0 :=
  segment_edge_cardinality T empty (empty_terminates T)

theorem empty_native_orbits (T : Configuration) :
    HasCardinality (IntervalOrbitClass T empty (empty_terminates T)) 0 :=
  empty_orbit_cardinality T empty (empty_terminates T) rfl

theorem single_labels : HasCardinality (Interval blank single (blank_terminates single)) 2 :=
  segment_edge_cardinality blank single (blank_terminates single)

theorem adjacent_labels : HasCardinality (Interval blank adjacent (blank_terminates adjacent)) 4 :=
  segment_edge_cardinality blank adjacent (blank_terminates adjacent)

theorem adjacent_empty_entry_end :
    (intervalEnd blank adjacent (blank_terminates adjacent)
      ((matching blank adjacent (blank_terminates adjacent)).edge adjacentEast)).val = adjacentWest := by
  change normalize blank adjacent (blank_terminates adjacent) adjacentEast = adjacentWest
  have hf : entryFlag adjacent adjacentEast = false := by decide
  simp only [normalize, hf, Bool.false_eq_true, ↓reduceIte]
  exact adjacent_extracted_empty

theorem adjacent_empty_exit_start :
    (intervalStart blank adjacent (blank_terminates adjacent)
      ((matching blank adjacent (blank_terminates adjacent)).edge adjacentEast)).val = adjacentEast := by
  change (matching blank adjacent (blank_terminates adjacent)).mate
    (intervalEnd blank adjacent (blank_terminates adjacent)
      ((matching blank adjacent (blank_terminates adjacent)).edge adjacentEast)).val = _
  rw [adjacent_empty_entry_end, ← adjacent_extracted_empty]
  exact (matching blank adjacent (blank_terminates adjacent)).involutive adjacentEast

/-- The zero-length segment is an ordinary retained label with distinct directed endpoints. -/
theorem adjacent_empty_retained :
    FirstReturn blank adjacent adjacentEast adjacentWest 0 ∧
    (intervalStart blank adjacent (blank_terminates adjacent)
      ((matching blank adjacent (blank_terminates adjacent)).edge adjacentEast)).val ≠
    (intervalEnd blank adjacent (blank_terminates adjacent)
      ((matching blank adjacent (blank_terminates adjacent)).edge adjacentEast)).val :=
  ⟨adjacent_empty_segment blank, interval_endpoints_distinct blank adjacent (blank_terminates adjacent) _⟩

theorem shared_parallel_fixed (p : single.Port) :
    intervalSuccessor sharedOld single shared_terminates ((matching sharedOld single shared_terminates).edge p) =
      (matching sharedOld single shared_terminates).edge p :=
  parallel_interval_fixed sharedOld single shared_terminates p (shared_extracted_edge p)

theorem separated_labels : HasCardinality (Interval blank separated (blank_terminates separated)) 4 :=
  segment_edge_cardinality blank separated (blank_terminates separated)

theorem cluster_labels : HasCardinality (Interval blank clusters (blank_terminates clusters)) 8 :=
  segment_edge_cardinality blank clusters (blank_terminates clusters)

theorem separated_every_label (I : Interval blank separated (blank_terminates separated)) :
    (matching blank separated (blank_terminates separated)).edge
      (intervalEnd blank separated (blank_terminates separated) I).val = I ∧
    (matching blank separated (blank_terminates separated)).edge
      (intervalStart blank separated (blank_terminates separated) I).val = I :=
  ⟨interval_end_edge blank separated (blank_terminates separated) I,
    interval_start_edge blank separated (blank_terminates separated) I⟩

def singleNorthEntry : EntryPort single := ⟨origin .north, by
  change entryFlag single (origin .north) = true
  decide⟩
def singleSouthEntry : EntryPort single := ⟨origin .south, by
  change entryFlag single (origin .south) = true
  decide⟩

theorem same_cell_distinct_intervals :
    intervalOfEntry sharedOld single shared_terminates singleNorthEntry ≠
      intervalOfEntry sharedOld single shared_terminates singleSouthEntry ∧
    singleNorthEntry.val.cell.val = singleSouthEntry.val.cell.val := by
  constructor
  · apply intervals_of_distinct_entries
    intro he
    have hs := congrArg (fun p : EntryPort single => p.val.side) he
    cases hs
  · rfl

theorem same_cell_distinct_new_arcs :
    (single.switchConfiguration sharedOld).arc (single.global singleNorthEntry.val) ≠
      (single.switchConfiguration sharedOld).arc (single.global singleSouthEntry.val) ∧
    (single.switchConfiguration sharedOld).arcCell
        ((single.switchConfiguration sharedOld).arc (single.global singleNorthEntry.val)) =
      (single.switchConfiguration sharedOld).arcCell
        ((single.switchConfiguration sharedOld).arc (single.global singleSouthEntry.val)) :=
  ⟨BoundingBoxCounterexamples.same_cell_distinct_arcs.1,
    BoundingBoxCounterexamples.same_cell_distinct_arcs.2.1⟩

end Examples
end TurmiteLean.Phase2
