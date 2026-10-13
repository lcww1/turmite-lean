import TurmiteLean.Phase2.EntryPorts
import TurmiteLean.LocalSurgery

namespace TurmiteLean.Phase2
open SequentialRepairing

/-- The current physical pairing, without applying an additional full-F switch. -/
def currentEntryToExit (U : Configuration) (F : ExchangedCells) (p : EntryPort F) : ExitPort F :=
  ⟨(localMatching U F).mate p.val, by
    change entryFlag F ((localMatching U F).mate p.val) = false
    rw [old_pairing_flip, p.property]; rfl⟩

def currentExitToEntry (U : Configuration) (F : ExchangedCells) (p : ExitPort F) : EntryPort F :=
  ⟨(localMatching U F).mate p.val, by
    change entryFlag F ((localMatching U F).mate p.val) = true
    rw [old_pairing_flip, p.property]; rfl⟩

def currentPairingBijection (U : Configuration) (F : ExchangedCells) :
    Bijection (EntryPort F) (ExitPort F) where
  toFun := currentEntryToExit U F
  invFun := currentExitToEntry U F
  left_inv p := Subtype.ext ((localMatching U F).involutive p.val)
  right_inv p := Subtype.ext ((localMatching U F).involutive p.val)

/-- Boundary sides a,c are entries; b,d are the two current exits. All four
tile/parity cases are checked, including their complementary physical routing. -/
theorem physical_pairing_table (c : Cell) (t : Tile) :
    let a : Side := if oddColour c then .east else .north
    let z := a.opposite
    TruchetOrientation.isEntry ⟨c,a⟩ = true ∧
    TruchetOrientation.isEntry ⟨c,z⟩ = true ∧
    TruchetOrientation.isEntry ⟨c,t.mate a⟩ = false ∧
    TruchetOrientation.isEntry ⟨c,t.mate z⟩ = false ∧
    t.switch.mate a = t.mate z ∧ t.switch.mate z = t.mate a := by
  cases ho : oddColour c <;> cases t <;>
    simp [ho, TruchetOrientation.isEntry, Tile.mate, Tile.switch, Side.opposite]

theorem tile_toggle_right (t : Tile) (a : Side) :
    t.switch.mate a = t.mate a.opposite := by cases t <;> cases a <;> rfl

theorem tile_toggle_left (t : Tile) (a : Side) :
    t.switch.mate a = (t.mate a).opposite := by cases t <;> cases a <;> rfl

/-- Identity off x; opposite boundary side at x. No segment representative is chosen. -/
def cellOpposite (F : ExchangedCells) (x : F.CellIn) (p : F.Port) : F.Port :=
  if p.cell.val = x.val then oppositePort F p else p

theorem cell_opposite_on (F : ExchangedCells) (x : F.CellIn) (p : F.Port)
    (hit : p.cell.val = x.val) : cellOpposite F x p = oppositePort F p := by
  simp [cellOpposite, hit]

theorem cell_opposite_off (F : ExchangedCells) (x : F.CellIn) (p : F.Port)
    (off : p.cell.val ≠ x.val) : cellOpposite F x p = p := by
  simp [cellOpposite, off]

theorem cell_opposite_cell (F : ExchangedCells) (x : F.CellIn) (p : F.Port) :
    (cellOpposite F x p).cell = p.cell := by
  by_cases hit : p.cell.val = x.val <;> simp [cellOpposite, oppositePort, hit]

theorem cell_opposite_flag (F : ExchangedCells) (x : F.CellIn) (p : F.Port) :
    entryFlag F (cellOpposite F x p) = entryFlag F p := by
  by_cases hit : p.cell.val = x.val <;> simp [cellOpposite, hit, opposite_flag]

theorem cell_switch_involutive (F : ExchangedCells) (x : F.CellIn) (p : F.Port) :
    cellOpposite F x (cellOpposite F x p) = p := by
  obtain ⟨c,a⟩ := p
  by_cases hit : c.val = x.val <;>
    simp [cellOpposite, oppositePort, hit, Side.opposite_involutive]
  all_goals rfl

def cellOppositePermutation (F : ExchangedCells) (x : F.CellIn) : Bijection F.Port F.Port :=
  ⟨cellOpposite F x, cellOpposite F x, cell_switch_involutive F x, cell_switch_involutive F x⟩

theorem cell_opposite_support (F : ExchangedCells) (x : F.CellIn) (p : F.Port) :
    cellOpposite F x p ≠ p ↔ p.cell.val = x.val := by
  by_cases hit : p.cell.val = x.val
  · rw [cell_opposite_on F x p hit]
    have hn : oppositePort F p ≠ p := by
      intro he; exact p.side.opposite_ne (congrArg HalfEdge.side he)
    simp [hit, hn]
  · simp [cell_opposite_off F x p hit, hit]

def cellEntryMap (F : ExchangedCells) (x : F.CellIn) (p : EntryPort F) : EntryPort F :=
  ⟨cellOpposite F x p.val, (cell_opposite_flag F x p.val).trans p.property⟩

def cellExitMap (F : ExchangedCells) (x : F.CellIn) (p : ExitPort F) : ExitPort F :=
  ⟨cellOpposite F x p.val, (cell_opposite_flag F x p.val).trans p.property⟩

def cellEntrySwitch (F : ExchangedCells) (x : F.CellIn) : Bijection (EntryPort F) (EntryPort F) :=
  ⟨cellEntryMap F x, cellEntryMap F x, fun p => Subtype.ext (cell_switch_involutive F x p.val),
    fun p => Subtype.ext (cell_switch_involutive F x p.val)⟩

def cellExitSwitch (F : ExchangedCells) (x : F.CellIn) : Bijection (ExitPort F) (ExitPort F) :=
  ⟨cellExitMap F x, cellExitMap F x, fun p => Subtype.ext (cell_switch_involutive F x p.val),
    fun p => Subtype.ext (cell_switch_involutive F x p.val)⟩

theorem cell_entry_switch_on (F : ExchangedCells) (x : F.CellIn) (p : EntryPort F)
    (hit : p.val.cell.val = x.val) : cellEntryMap F x p = oppositeEntry F p :=
  Subtype.ext (cell_opposite_on F x p.val hit)

theorem cell_entry_switch_off (F : ExchangedCells) (x : F.CellIn) (p : EntryPort F)
    (off : p.val.cell.val ≠ x.val) : cellEntryMap F x p = p :=
  Subtype.ext (cell_opposite_off F x p.val off)

theorem cell_exit_switch_on (F : ExchangedCells) (x : F.CellIn) (p : ExitPort F)
    (hit : p.val.cell.val = x.val) : (cellExitMap F x p).val = oppositePort F p.val :=
  cell_opposite_on F x p.val hit

theorem cell_exit_switch_off (F : ExchangedCells) (x : F.CellIn) (p : ExitPort F)
    (off : p.val.cell.val ≠ x.val) : cellExitMap F x p = p :=
  Subtype.ext (cell_opposite_off F x p.val off)

theorem cell_entry_switch_support (F : ExchangedCells) (x : F.CellIn) (p : EntryPort F) :
    cellEntryMap F x p ≠ p ↔ p.val.cell.val = x.val := by
  rw [← cell_opposite_support F x p.val]
  constructor
  · intro hn he; exact hn (Subtype.ext he)
  · intro hn he; exact hn (congrArg Subtype.val he)

theorem cell_exit_switch_support (F : ExchangedCells) (x : F.CellIn) (p : ExitPort F) :
    cellExitMap F x p ≠ p ↔ p.val.cell.val = x.val := by
  rw [← cell_opposite_support F x p.val]
  constructor
  · intro hn he; exact hn (Subtype.ext he)
  · intro hn he; exact hn (congrArg Subtype.val he)

def cellFirstEntry (F : ExchangedCells) (x : F.CellIn) : EntryPort F :=
  ⟨⟨x, if oddColour x.val then .east else .north⟩, by
    change TruchetOrientation.isEntry ⟨x.val, _⟩ = true
    cases ho : oddColour x.val <;> simp [ho, TruchetOrientation.isEntry]⟩

def cellSecondEntry (F : ExchangedCells) (x : F.CellIn) : EntryPort F :=
  oppositeEntry F (cellFirstEntry F x)

def cellFirstExit (F : ExchangedCells) (x : F.CellIn) : ExitPort F :=
  ⟨⟨x, if oddColour x.val then .north else .east⟩, by
    change TruchetOrientation.isEntry ⟨x.val, _⟩ = false
    cases ho : oddColour x.val <;> simp [ho, TruchetOrientation.isEntry]⟩

def cellSecondExit (F : ExchangedCells) (x : F.CellIn) : ExitPort F :=
  ⟨oppositePort F (cellFirstExit F x).val,
    (opposite_flag F _).trans (cellFirstExit F x).property⟩

theorem cell_entries_distinct (F : ExchangedCells) (x : F.CellIn) :
    cellFirstEntry F x ≠ cellSecondEntry F x := Ne.symm (oppositeEntry_distinct F _)

theorem cell_exits_distinct (F : ExchangedCells) (x : F.CellIn) :
    cellFirstExit F x ≠ cellSecondExit F x := by
  intro he
  exact (cellFirstExit F x).val.side.opposite_ne (congrArg (fun p : ExitPort F => p.val.side) he).symm

theorem cell_entry_pair (F : ExchangedCells) (x : F.CellIn) (p : EntryPort F) :
    p.val.cell.val = x.val ↔ p = cellFirstEntry F x ∨ p = cellSecondEntry F x := by
  constructor
  · intro hit
    by_cases hp : p = cellFirstEntry F x
    · exact Or.inl hp
    · apply Or.inr; apply Subtype.ext
      exact entry_other_opposite F (cellFirstEntry F x) p
        (Subtype.ext hit.symm) (Ne.symm hp)
  · rintro (rfl | rfl) <;> rfl

theorem cell_exit_pair (F : ExchangedCells) (x : F.CellIn) (p : ExitPort F) :
    p.val.cell.val = x.val ↔ p = cellFirstExit F x ∨ p = cellSecondExit F x := by
  constructor
  · intro hit
    obtain ⟨⟨c,a⟩,ha⟩ := p
    have hc : c = x := Subtype.ext hit
    subst c
    change TruchetOrientation.isEntry ⟨x.val,a⟩ = false at ha
    cases ho : oddColour x.val <;> cases a <;>
      simp [TruchetOrientation.isEntry, ho] at ha
    all_goals first
      | left; apply Subtype.ext; simp [cellFirstExit, ho]; rfl
      | right; apply Subtype.ext; simp [cellSecondExit, cellFirstExit, oppositePort, Side.opposite, ho]; rfl
  · rintro (rfl | rfl) <;> rfl

/-- Both composition sides follow from the two actual tile matchings. -/
theorem current_pairing_toggle_right (U : Configuration) (F : ExchangedCells)
    (x : F.CellIn) (p : F.Port) :
    (localMatching (toggle U x.val) F).mate p =
      (localMatching U F).mate (cellOpposite F x p) := by
  by_cases hit : p.cell.val = x.val
  · rw [cell_opposite_on F x p hit]
    change (⟨p.cell, (toggle U x.val p.cell.val).mate p.side⟩ : F.Port) =
      ⟨p.cell, (U p.cell.val).mate p.side.opposite⟩
    rw [hit, LocalSurgery.toggle_at]
    exact congrArg (fun a => (⟨p.cell,a⟩ : F.Port)) (tile_toggle_right (U x.val) p.side)
  · rw [cell_opposite_off F x p hit]
    have hu : toggle U x.val p.cell.val = U p.cell.val :=
      LocalSurgery.toggle_outside U x.val p.cell.val (by
        simpa [SequentialRepairing.singleton, ExchangedCells.Contains] using hit)
    simp [localMatching, localMate, hu]
    rfl

theorem current_pairing_toggle_left (U : Configuration) (F : ExchangedCells)
    (x : F.CellIn) (p : F.Port) :
    (localMatching (toggle U x.val) F).mate p =
      cellOpposite F x ((localMatching U F).mate p) := by
  by_cases hit : p.cell.val = x.val
  · change (⟨p.cell, (toggle U x.val p.cell.val).mate p.side⟩ : F.Port) =
      (if p.cell.val = x.val then ⟨p.cell, ((U p.cell.val).mate p.side).opposite⟩
        else ⟨p.cell, (U p.cell.val).mate p.side⟩)
    simp only [hit, ↓reduceIte]
    rw [LocalSurgery.toggle_at]
    exact congrArg (fun a => (⟨p.cell,a⟩ : F.Port)) (tile_toggle_left (U x.val) p.side)
  · have hr := current_pairing_toggle_right U F x p
    rw [cell_opposite_off F x p hit] at hr
    exact hr.trans (cell_opposite_off F x ((localMatching U F).mate p) hit).symm

theorem current_pairing_commutes_cell_switch (U : Configuration) (F : ExchangedCells)
    (x : F.CellIn) (p : F.Port) :
    (localMatching U F).mate (cellOpposite F x p) =
      cellOpposite F x ((localMatching U F).mate p) :=
  (current_pairing_toggle_right U F x p).symm.trans (current_pairing_toggle_left U F x p)

theorem current_entry_pairing_toggle_right (U : Configuration) (F : ExchangedCells)
    (x : F.CellIn) (p : EntryPort F) :
    currentEntryToExit (toggle U x.val) F p = currentEntryToExit U F (cellEntryMap F x p) :=
  Subtype.ext (current_pairing_toggle_right U F x p.val)

theorem current_entry_pairing_toggle_left (U : Configuration) (F : ExchangedCells)
    (x : F.CellIn) (p : EntryPort F) :
    currentEntryToExit (toggle U x.val) F p = cellExitMap F x (currentEntryToExit U F p) :=
  Subtype.ext (current_pairing_toggle_left U F x p.val)

end TurmiteLean.Phase2
