import TurmiteLean.TruchetOrientation

namespace TurmiteLean.Phase2
open SegmentExtraction

/-- The archived checkerboard entry convention, independent of tile values. -/
def entryFlag (F : ExchangedCells) (p : F.Port) : Bool :=
  TruchetOrientation.isEntry (F.global p)

def IsEntry (F : ExchangedCells) (p : F.Port) : Prop := entryFlag F p = true
def IsExit (F : ExchangedCells) (p : F.Port) : Prop := entryFlag F p = false
abbrev EntryPort (F : ExchangedCells) := {p : F.Port // IsEntry F p}
abbrev ExitPort (F : ExchangedCells) := {p : F.Port // IsExit F p}
abbrev Interval (T : Configuration) (F : ExchangedCells) (h : Terminates T F) :=
  (matching T F h).Edge

theorem entry_or_exit (F : ExchangedCells) (p : F.Port) : IsEntry F p ∨ IsExit F p := by
  cases he : entryFlag F p <;> simp [IsEntry, IsExit, he]

theorem entry_not_exit (F : ExchangedCells) (p : EntryPort F) : ¬ IsExit F p.val := by
  unfold IsExit
  rw [show entryFlag F p.val = true from p.property]
  decide

theorem exit_not_entry (F : ExchangedCells) (p : ExitPort F) : ¬ IsEntry F p.val := by
  unfold IsEntry
  rw [show entryFlag F p.val = false from p.property]
  decide

theorem segment_flip (T : Configuration) (F : ExchangedCells) (h : Terminates T F)
    (p : F.Port) : entryFlag F ((matching T F h).mate p) = !(entryFlag F p) :=
  TruchetOrientation.segment_entry T F h p

theorem repairing_flip (T : Configuration) (F : ExchangedCells) (p : F.Port) :
    entryFlag F ((GeometricSkeleton.repairingMatching T F).mate p) = !(entryFlag F p) := by
  unfold entryFlag
  rw [GeometricSkeleton.repairing_is_new_arc]
  exact TruchetOrientation.internal_entry (F.switchConfiguration T) (F.global p)

theorem old_pairing_flip (T : Configuration) (F : ExchangedCells) (p : F.Port) :
    entryFlag F ((SequentialRepairing.localMatching T F).mate p) = !(entryFlag F p) := by
  exact TruchetOrientation.internal_entry T (F.global p)

/-- Zero-length segments obey the same flag reversal across their shared midpoint. -/
theorem empty_cross_flip (F : ExchangedCells) (p q : F.Port)
    (hc : cross (F.global p) = F.global q) : entryFlag F q = !(entryFlag F p) := by
  unfold entryFlag
  rw [← hc]
  exact TruchetOrientation.cross_entry (F.global p)

noncomputable def segmentEntryToExit (T : Configuration) (F : ExchangedCells)
    (h : Terminates T F) (p : EntryPort F) : ExitPort F :=
  ⟨(matching T F h).mate p.val, by
    change entryFlag F ((matching T F h).mate p.val) = false
    rw [segment_flip, p.property]; rfl⟩

noncomputable def segmentExitToEntry (T : Configuration) (F : ExchangedCells)
    (h : Terminates T F) (p : ExitPort F) : EntryPort F :=
  ⟨(matching T F h).mate p.val, by
    change entryFlag F ((matching T F h).mate p.val) = true
    rw [segment_flip, p.property]; rfl⟩

noncomputable def segmentEntryExitBijection (T : Configuration) (F : ExchangedCells)
    (h : Terminates T F) : Bijection (EntryPort F) (ExitPort F) where
  toFun := segmentEntryToExit T F h
  invFun := segmentExitToEntry T F h
  left_inv p := Subtype.ext ((matching T F h).involutive p.val)
  right_inv p := Subtype.ext ((matching T F h).involutive p.val)

def repairingEntryToExit (T : Configuration) (F : ExchangedCells)
    (p : EntryPort F) : ExitPort F :=
  ⟨(GeometricSkeleton.repairingMatching T F).mate p.val, by
    change entryFlag F ((GeometricSkeleton.repairingMatching T F).mate p.val) = false
    rw [repairing_flip, p.property]; rfl⟩

def repairingExitToEntry (T : Configuration) (F : ExchangedCells)
    (p : ExitPort F) : EntryPort F :=
  ⟨(GeometricSkeleton.repairingMatching T F).mate p.val, by
    change entryFlag F ((GeometricSkeleton.repairingMatching T F).mate p.val) = true
    rw [repairing_flip, p.property]; rfl⟩

def repairingEntryExitBijection (T : Configuration) (F : ExchangedCells) :
    Bijection (EntryPort F) (ExitPort F) where
  toFun := repairingEntryToExit T F
  invFun := repairingExitToEntry T F
  left_inv p := Subtype.ext ((GeometricSkeleton.repairingMatching T F).involutive p.val)
  right_inv p := Subtype.ext ((GeometricSkeleton.repairingMatching T F).involutive p.val)

/-- Normalize endpoints before taking the S-edge quotient; no representative is chosen. -/
noncomputable def normalize (T : Configuration) (F : ExchangedCells) (h : Terminates T F)
    (p : F.Port) : F.Port :=
  if entryFlag F p = true then p else (matching T F h).mate p

theorem normalize_entry (T : Configuration) (F : ExchangedCells) (h : Terminates T F)
    (p : F.Port) : IsEntry F (normalize T F h p) := by
  cases hp : entryFlag F p <;> simp [IsEntry, normalize, hp, segment_flip]

theorem normalize_segment (T : Configuration) (F : ExchangedCells) (h : Terminates T F)
    (p : F.Port) : normalize T F h ((matching T F h).mate p) = normalize T F h p := by
  cases hp : entryFlag F p <;>
    simp [normalize, hp, segment_flip, (matching T F h).involutive]

noncomputable def normalizedEntry (T : Configuration) (F : ExchangedCells)
    (h : Terminates T F) (p : F.Port) : EntryPort F :=
  ⟨normalize T F h p, normalize_entry T F h p⟩

/-- Canonical entry end of an unoriented surviving segment. -/
noncomputable def intervalEntry (T : Configuration) (F : ExchangedCells)
    (h : Terminates T F) : Interval T F h → EntryPort F :=
  Quotient.lift (normalizedEntry T F h) (by
    intro p q hpq
    rcases hpq with hpq | hpq
    · exact congrArg (normalizedEntry T F h) hpq
    · subst q
      exact Subtype.ext (normalize_segment T F h p).symm)

noncomputable def intervalOfEntry (T : Configuration) (F : ExchangedCells)
    (h : Terminates T F) (p : EntryPort F) : Interval T F h :=
  (matching T F h).edge p.val

theorem intervalEntry_of_entry (T : Configuration) (F : ExchangedCells)
    (h : Terminates T F) (p : EntryPort F) :
    intervalEntry T F h (intervalOfEntry T F h p) = p := by
  apply Subtype.ext
  change normalize T F h p.val = p.val
  unfold normalize
  rw [show entryFlag F p.val = true from p.property]
  rfl

theorem intervalOfEntry_entry (T : Configuration) (F : ExchangedCells)
    (h : Terminates T F) (I : Interval T F h) :
    intervalOfEntry T F h (intervalEntry T F h I) = I := by
  induction I using Quotient.inductionOn with
  | h p =>
    change (matching T F h).edge (normalize T F h p) = (matching T F h).edge p
    cases hp : entryFlag F p <;> simp [normalize, hp, (matching T F h).edge_mate]

noncomputable def intervalEntryBijection (T : Configuration) (F : ExchangedCells)
    (h : Terminates T F) : Bijection (Interval T F h) (EntryPort F) where
  toFun := intervalEntry T F h
  invFun := intervalOfEntry T F h
  left_inv := intervalOfEntry_entry T F h
  right_inv := intervalEntry_of_entry T F h

noncomputable def intervalEnd (T : Configuration) (F : ExchangedCells)
    (h : Terminates T F) (I : Interval T F h) : EntryPort F := intervalEntry T F h I

noncomputable def intervalStart (T : Configuration) (F : ExchangedCells)
    (h : Terminates T F) (I : Interval T F h) : ExitPort F :=
  segmentEntryToExit T F h (intervalEnd T F h I)

noncomputable def intervalStartBijection (T : Configuration) (F : ExchangedCells)
    (h : Terminates T F) : Bijection (Interval T F h) (ExitPort F) :=
  (intervalEntryBijection T F h).trans (segmentEntryExitBijection T F h)

theorem interval_end_entry (T : Configuration) (F : ExchangedCells)
    (h : Terminates T F) (I : Interval T F h) : IsEntry F (intervalEnd T F h I).val :=
  (intervalEnd T F h I).property

theorem interval_start_exit (T : Configuration) (F : ExchangedCells)
    (h : Terminates T F) (I : Interval T F h) : IsExit F (intervalStart T F h I).val :=
  (intervalStart T F h I).property

theorem interval_end_edge (T : Configuration) (F : ExchangedCells)
    (h : Terminates T F) (I : Interval T F h) :
    (matching T F h).edge (intervalEnd T F h I).val = I := intervalOfEntry_entry T F h I

theorem interval_start_edge (T : Configuration) (F : ExchangedCells)
    (h : Terminates T F) (I : Interval T F h) :
    (matching T F h).edge (intervalStart T F h I).val = I := by
  exact ((matching T F h).edge_mate _).trans (interval_end_edge T F h I)

theorem interval_endpoints_distinct (T : Configuration) (F : ExchangedCells)
    (h : Terminates T F) (I : Interval T F h) :
    (intervalStart T F h I).val ≠ (intervalEnd T F h I).val :=
  (matching T F h).fixedPointFree _

theorem interval_entry_unique (T : Configuration) (F : ExchangedCells)
    (h : Terminates T F) (I : Interval T F h) (p : EntryPort F)
    (hp : (matching T F h).edge p.val = I) : p = intervalEnd T F h I := by
  exact (intervalEntry_of_entry T F h p).symm.trans (congrArg (intervalEntry T F h) hp)

theorem interval_exit_unique (T : Configuration) (F : ExchangedCells)
    (h : Terminates T F) (I : Interval T F h) (p : ExitPort F)
    (hp : (matching T F h).edge p.val = I) : p = intervalStart T F h I := by
  have he := interval_entry_unique T F h I (segmentExitToEntry T F h p)
    (((matching T F h).edge_mate p.val).trans hp)
  apply Subtype.ext
  have hs := congrArg (fun q : EntryPort F => (matching T F h).mate q.val) he
  exact ((matching T F h).involutive p.val).symm.trans hs

theorem interval_exactly_one_entry_exit (T : Configuration) (F : ExchangedCells)
    (h : Terminates T F) (I : Interval T F h) :
    (∃ p : EntryPort F, (matching T F h).edge p.val = I ∧
      ∀ q : EntryPort F, (matching T F h).edge q.val = I → q = p) ∧
    (∃ p : ExitPort F, (matching T F h).edge p.val = I ∧
      ∀ q : ExitPort F, (matching T F h).edge q.val = I → q = p) := by
  exact ⟨⟨intervalEnd T F h I, interval_end_edge T F h I,
    fun p hp => interval_entry_unique T F h I p hp⟩,
    ⟨intervalStart T F h I, interval_start_edge T F h I,
    fun p hp => interval_exit_unique T F h I p hp⟩⟩

theorem entry_port_cardinality (T : Configuration) (F : ExchangedCells)
    (h : Terminates T F) : HasCardinality (EntryPort F) (2 * F.size) := by
  obtain ⟨e⟩ := segment_edge_cardinality T F h
  exact ⟨(intervalEntryBijection T F h).symm.trans e⟩

theorem exit_port_cardinality (T : Configuration) (F : ExchangedCells)
    (h : Terminates T F) : HasCardinality (ExitPort F) (2 * F.size) := by
  obtain ⟨e⟩ := entry_port_cardinality T F h
  exact ⟨(segmentEntryExitBijection T F h).symm.trans e⟩

/-- The other entry of the same cell is its opposite side, not a chosen orientation. -/
def oppositePort (F : ExchangedCells) (p : F.Port) : F.Port := ⟨p.cell, p.side.opposite⟩

theorem opposite_flag (F : ExchangedCells) (p : F.Port) :
    entryFlag F (oppositePort F p) = entryFlag F p :=
  TruchetOrientation.opposite_entry p.cell.val p.side

def oppositeEntry (F : ExchangedCells) (p : EntryPort F) : EntryPort F :=
  ⟨oppositePort F p.val, (opposite_flag F p.val).trans p.property⟩

theorem oppositeEntry_distinct (F : ExchangedCells) (p : EntryPort F) :
    oppositeEntry F p ≠ p := by
  intro he
  exact p.val.side.opposite_ne (congrArg (fun q : EntryPort F => q.val.side) he)

theorem entry_other_opposite (F : ExchangedCells) (a c : EntryPort F)
    (sameCell : a.val.cell = c.val.cell) (distinct : a ≠ c) :
    c.val = oppositePort F a.val := by
  obtain ⟨⟨ac, sa⟩, ha⟩ := a
  obtain ⟨⟨cc, sc⟩, hc⟩ := c
  change ac = cc at sameCell
  subst cc
  have hd : sa ≠ sc := by
    intro he
    subst sc
    exact distinct rfl
  change TruchetOrientation.isEntry ⟨ac.val, sa⟩ = true at ha
  change TruchetOrientation.isEntry ⟨ac.val, sc⟩ = true at hc
  have flags : TruchetOrientation.isEntry ⟨ac.val, sc⟩ =
      TruchetOrientation.isEntry ⟨ac.val, sa⟩ := hc.trans ha.symm
  cases sa <;> cases sc <;>
    first
    | rfl
    | exact False.elim (hd rfl)
    | cases ho : oddColour ac.val <;> simp [TruchetOrientation.isEntry, ho] at flags

/-- Complementary physical tiles route one entry to the other old arc's exit. -/
theorem repairing_other_old_exit (T : Configuration) (F : ExchangedCells) (p : F.Port) :
    (GeometricSkeleton.repairingMatching T F).mate p =
      (SequentialRepairing.localMatching T F).mate (oppositePort F p) := by
  obtain ⟨c, s⟩ := p
  cases ht : T c.val <;> cases s <;>
    simp [GeometricSkeleton.repairingMatching, GeometricSkeleton.repairingMate,
      SequentialRepairing.localMatching, SequentialRepairing.localMate,
      oppositePort, Tile.switch, Tile.mate, Side.opposite, ht]
  all_goals rfl

end TurmiteLean.Phase2
