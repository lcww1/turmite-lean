import TurmiteLean.Parity.TracingQueries
import TurmiteLean.Parity.PrefixOutputs

/-!
# The instrumented T_{i+2} geometry lookup

Node (5) of the frozen `M6_DEPENDENCY_GRAPH.md` traces the lap-(i+2) attached companions with the T_{i+2}
rotor field. The field is the EXISTING `StoredArcState.rotorLookup2`: on the old material the stored record
with the F0/F1 reconciliation (`materialRotor2`), and outside the material the one permitted external input,
the restricted T_i rotor oracle `{c : Cell // ¬ R.Material c} → Rotor` — no visitedness oracle, no parity
oracle, no blank, axis or mirror shortcut. Here it is instrumented:

* `lookupTiling2 R o` is the T_{i+2} tiling as the lookups see it (`Tile.ofRotor` of `rotorLookup2`);
* `lookupTile2Q R o x` is the looked-up tile together with the questions asked — none on the material, one
  rotor question off it — reusing `Query`; **exact projection** (`lookupTile2Q_fst`), the branch equations,
  **lawful domain** (`lookupTile2Q_lawful`: every emitted question is a rotor question at a cell outside the
  old material, `lookupTile2Q_rotorOnly`; stored cells ask nothing, `lookupTile2Q_material_ext`), the event
  bound (`lookupTile2Q_length`) and **finite-footprint determinism** (`lookupTile2Q_det`: an oracle returning
  the recorded answer on the recorded question gives the same tile and the same transcript).

**Timestamps.** The external answers concern T_i — `RotorOracleCorrect σ₀ hb i R o` says the oracle reports
the actual T_i rotor; the resulting tiles concern T_{i+2} (`lookupTiling2_eq`, `lookupTile2Q_tile_eq`,
through the existing `rotorLookup2_correct`). Their correspondence is the existing untouchedness result
`rotor_offMaterial`: a cell outside the material is untouched by laps i, i+1 and i+2, so its T_i rotor is its
T_{i+2} rotor (`lookupTile2Q_answer_timestamps` states both readings of every emitted answer).
-/

namespace TurmiteLean.Parity
open Classical

/-- Agreement of a rotor oracle with a recorded question: the recorded answer at a recorded rotor question;
no condition at a visitedness question (the geometry-only lookups emit none). -/
def Query.AgreesRotor (R : StoredArcState) (o' : {c : Cell // ¬ R.Material c} → Rotor) : Query → Prop
  | .rotor x r => ∀ h : ¬ R.Material x, o' ⟨x, h⟩ = r
  | .vis _ _ => True

theorem Query.agreesRotor_of_agreesWith (R : StoredArcState) (o' : {c : Cell // ¬ R.Material c} → Rotor)
    (ov' : {u : Cell // ¬ R.erase.NDom u} → Bool) (q : Query) (h : q.AgreesWith R o' ov') :
    q.AgreesRotor R o' := by
  cases q with
  | rotor x r => exact h
  | vis u b => trivial

/-- A question is a rotor question at a cell outside the material. -/
def Query.RotorOutside (R : StoredArcState) : Query → Prop
  | .rotor x _ => ¬ R.Material x
  | .vis _ _ => False

theorem Query.lawful_of_rotorOutside (R : StoredArcState) (q : Query) (h : q.RotorOutside R) : q.Lawful R := by
  cases q with
  | rotor x r => exact h
  | vis u b => exact absurd h id

section Lookup
variable (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)

/-- The T_{i+2} tiling as the lookups see it: the reconciled stored rotor on the material, the T_i oracle
outside it. -/
noncomputable def lookupTiling2 : Configuration :=
  fun x => Tile.ofRotor (oddColour x) (R.rotorLookup2 o x)

theorem lookupTiling2_apply (x : Cell) :
    lookupTiling2 R o x = Tile.ofRotor (oddColour x) (R.rotorLookup2 o x) := rfl

/-- The instrumented T_{i+2} tile lookup: the tile with the questions asked — none on the material, one
rotor question off it. -/
noncomputable def lookupTile2Q (x : Cell) : Tile × List Query :=
  if h : R.Material x then (Tile.ofRotor (oddColour x) (R.materialRotor2 x h), [])
  else (Tile.ofRotor (oddColour x) (o ⟨x, h⟩), [.rotor x (o ⟨x, h⟩)])

/-- **Exact projection**: the looked-up tile is the tile of the lookup tiling. -/
theorem lookupTile2Q_fst (x : Cell) : (lookupTile2Q R o x).1 = lookupTiling2 R o x := by
  unfold lookupTile2Q lookupTiling2
  by_cases h : R.Material x
  · simp only [h, ↓reduceDIte]
    rw [R.rotorLookup2_material o x h]
  · simp only [h, ↓reduceDIte]
    rw [R.rotorLookup2_oracle o x h]

theorem lookupTile2Q_material (x : Cell) (h : R.Material x) :
    lookupTile2Q R o x = (Tile.ofRotor (oddColour x) (R.materialRotor2 x h), []) := by
  simp only [lookupTile2Q, h, ↓reduceDIte]

theorem lookupTile2Q_oracle (x : Cell) (h : ¬ R.Material x) :
    lookupTile2Q R o x = (Tile.ofRotor (oddColour x) (o ⟨x, h⟩), [.rotor x (o ⟨x, h⟩)]) := by
  simp only [lookupTile2Q, h, ↓reduceDIte]

theorem lookupTile2Q_snd_material (x : Cell) (h : R.Material x) : (lookupTile2Q R o x).2 = [] := by
  rw [lookupTile2Q_material R o x h]

theorem lookupTile2Q_snd_oracle (x : Cell) (h : ¬ R.Material x) :
    (lookupTile2Q R o x).2 = [.rotor x (o ⟨x, h⟩)] := by
  rw [lookupTile2Q_oracle R o x h]

/-- **Lawful domain**: every emitted question is a rotor question at a cell outside the old material. -/
theorem lookupTile2Q_rotorOnly (x : Cell) :
    ∀ q ∈ (lookupTile2Q R o x).2, ∃ r, q = .rotor x r ∧ ¬ R.Material x := by
  by_cases h : R.Material x
  · rw [lookupTile2Q_snd_material R o x h]
    intro q hq
    cases hq
  · rw [lookupTile2Q_snd_oracle R o x h]
    intro q hq
    rw [List.mem_singleton] at hq
    exact ⟨o ⟨x, h⟩, hq, h⟩

theorem lookupTile2Q_rotorOutside (x : Cell) : ∀ q ∈ (lookupTile2Q R o x).2, q.RotorOutside R := by
  intro q hq
  obtain ⟨r, rfl, h⟩ := lookupTile2Q_rotorOnly R o x q hq
  exact h

theorem lookupTile2Q_lawful (x : Cell) : ∀ q ∈ (lookupTile2Q R o x).2, q.Lawful R :=
  fun q hq => Query.lawful_of_rotorOutside R q (lookupTile2Q_rotorOutside R o x q hq)

/-- At most one query event per lookup. -/
theorem lookupTile2Q_length (x : Cell) : (lookupTile2Q R o x).2.length ≤ 1 := by
  by_cases h : R.Material x
  · rw [lookupTile2Q_snd_material R o x h]
    decide
  · rw [lookupTile2Q_snd_oracle R o x h]
    simp

/-- A stored (material) cell needs no oracle: the lookup there is independent of the oracle. -/
theorem lookupTile2Q_material_ext (o' : {c : Cell // ¬ R.Material c} → Rotor) (x : Cell) (h : R.Material x) :
    lookupTile2Q R o x = lookupTile2Q R o' x := by
  rw [lookupTile2Q_material R o x h, lookupTile2Q_material R o' x h]

/-- **Finite-footprint determinism**: an oracle that returns the recorded answer on the recorded question
gives the same tile and the same transcript. -/
theorem lookupTile2Q_det (o' : {c : Cell // ¬ R.Material c} → Rotor) (x : Cell)
    (h : ∀ q ∈ (lookupTile2Q R o x).2, q.AgreesRotor R o') : lookupTile2Q R o' x = lookupTile2Q R o x := by
  by_cases hm : R.Material x
  · exact (lookupTile2Q_material_ext R o o' x hm).symm
  · rw [lookupTile2Q_snd_oracle R o x hm] at h
    have hq : (Query.rotor x (o ⟨x, hm⟩)).AgreesRotor R o' := h _ (List.mem_singleton.mpr rfl)
    have he : o' ⟨x, hm⟩ = o ⟨x, hm⟩ := hq hm
    rw [lookupTile2Q_oracle R o x hm, lookupTile2Q_oracle R o' x hm, he]

/-- The local T_{i+2} step through the looked-up tile — exit through the tile mate, then cross — is the
existing `curveGraph.Q` of the lookup tiling. -/
theorem lookupTile2Q_step (e : LatticeHalfEdge) :
    cross ⟨e.cell, (lookupTile2Q R o e.cell).1.mate e.side⟩ = (lookupTiling2 R o).curveGraph.Q e := by
  rw [lookupTile2Q_fst]
  rfl

end Lookup

/-! ## At an actual return: the T_i answers give the T_{i+2} tiles -/

section Actual
variable {R : StoredArcState} {σ₀ : SymbolField} {i : Nat}

/-- Under a correct T_i oracle the lookup tiling is the actual T_{i+2} tiling. -/
theorem lookupTiling2_eq (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o) :
    lookupTiling2 R o = tiling (lapIter (i + 2) σ₀) := by
  funext x
  show Tile.ofRotor (oddColour x) (R.rotorLookup2 o x) = _
  rw [hR.rotorLookup2_correct hb o ho x, W_returnTime_symbols σ₀ hb (i + 2), tiling_apply]

theorem lookupTile2Q_tile_eq (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o) (x : Cell) :
    (lookupTile2Q R o x).1 = tiling (lapIter (i + 2) σ₀) x := by
  rw [lookupTile2Q_fst, lookupTiling2_eq hR hb o ho]

/-- **Timestamps.** Every emitted answer is the T_i rotor of its cell (the oracle's contract), and it is
also the T_{i+2} rotor of that cell: the cell is outside the material, hence untouched by laps i, i+1 and
i+2 (`rotor_offMaterial`). -/
theorem lookupTile2Q_answer_timestamps (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o) (x : Cell) :
    ∀ q ∈ (lookupTile2Q R o x).2, ∃ r, q = .rotor x r ∧ ¬ R.Material x ∧
      r = rotorOf (lapIter i σ₀ x) ∧ r = rotorOf (lapIter (i + 2) σ₀ x) := by
  intro q hq
  obtain ⟨r, rfl, h⟩ := lookupTile2Q_rotorOnly R o x q hq
  rw [lookupTile2Q_snd_oracle R o x h, List.mem_singleton] at hq
  have hr : r = o ⟨x, h⟩ := by
    cases hq
    rfl
  have hi : o ⟨x, h⟩ = rotorOf (lapIter i σ₀ x) := by
    rw [ho ⟨x, h⟩, W_returnTime_symbols σ₀ hb i]
  refine ⟨r, rfl, h, ?_, ?_⟩
  · rw [hr, hi]
  · rw [hr, hi, (hR.rotor_offMaterial x h).2.1]

end Actual

end TurmiteLean.Parity
