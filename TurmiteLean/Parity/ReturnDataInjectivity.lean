import TurmiteLean.Parity.ReturnDataBridge
import TurmiteLean.Parity.ReturnSeparation
import TurmiteLean.Parity.DeterminationEquivalence

/-!
# Determination on R is exactly injectivity of the permitted return data (COR-DET)

Items 4 and 5 of the m6-permitted-data-bridge commission (`docs/m6_permitted_data_bridge_instruction_verbatim.md`).

**The injectivity property** (item 4). `OddBlankReturnDataInjective` states: for every i and j, if both are odd and
their data satisfy the relation `BlankReturnDataEq i j` of `ReturnDataBridge.lean`, then i = j. Its quantifiers are
independent and its content is equality of the permitted return data only: it is defined neither through crossing
labels nor through `DeterminedByData`. `oddBlankReturnDataInjective_iff` unfolds it.

**The conditional witnesses** (item 5). `collision_label_witness`: an ordered pair i < j of returns satisfying the
relation has SOME half-edge whose actual crossing labels differ — the reviewed `returns_label_separation` (REC,
`ReturnSeparation.lean`) applied to the relation's rotor equality; the half-edge is existential.
`collision_package_witness`: such a pair yields the common authentic package of
`commonPackage_of_blankReturnDataEq` together with that half-edge — the explicit conditional counter-instance. Both
are conditional: neither asserts that any such pair exists.

**COR-DET** (`DeterminedByData`, `DeterminationEquivalence.lean`, unchanged and not restated).
`determinedByData_of_oddBlankReturnDataInjective`: COR-BRIDGE forward gives the relation between the two returns of
the determination hypothesis, injectivity gives equal indices, and the labels at the shared half-edge are then equal.
`not_determinedByData_of_collision`: an ordered pair i < j of odd returns satisfying the relation refutes
`DeterminedByData`, which is instantiated at the common package (both oracle pairs the same, agreement by
reflexivity) and AT THE HALF-EDGE SUPPLIED BY `collision_label_witness`. This quantifier step is essential:
separation is existential in the half-edge, and nothing here claims that two distinct compatible returns disagree at
every half-edge or at any preselected request. `oddBlankReturnDataInjective_of_determinedByData`: for odd i and j
satisfying the relation, trichotomy; i < j contradicts the previous theorem, and j < i contradicts it for the reversed
pair through `blankReturnDataEq_symm`; hence i = j. `determinedByData_iff_oddBlankReturnDataInjective` is COR-DET,
both directions. `not_determinedByData_iff_collision` is its negated form: `DeterminedByData` fails exactly when an
ordered pair i < j of odd blank returns satisfying the relation exists (the forward direction by contradiction, using
the injectivity direction above).

These are equivalences of properties and conditional statements. Neither injectivity nor determination is
established, and neither is refuted: no collision is constructed and none is excluded, no theorem here asserts that
such a pair exists, no algorithm for recovering the return index is constructed, and no M6/M7 residual input is
eliminated. Nothing is evaluated.
-/

namespace TurmiteLean.Parity

/-- **The injectivity property of the permitted return data** (item 4): two odd blank returns whose data satisfy
`BlankReturnDataEq` are the same return. Independent quantifiers; the content is equality of the permitted return
data only (no crossing label, no determination property). -/
def OddBlankReturnDataInjective : Prop :=
  ∀ (i j : Nat), i % 2 = 1 → j % 2 = 1 → BlankReturnDataEq i j → i = j

/-- The injectivity property, unfolded. -/
theorem oddBlankReturnDataInjective_iff : OddBlankReturnDataInjective ↔
    ∀ (i j : Nat), i % 2 = 1 → j % 2 = 1 → BlankReturnDataEq i j → i = j :=
  Iff.rfl

/-- **The conditional label witness.** An ordered pair i < j of returns satisfying the relation has some half-edge
with different actual crossing labels (REC applied to the relation's rotor equality). Existential in the half-edge;
it asserts no pair. -/
theorem collision_label_witness : ∀ (i j : Nat), i < j → BlankReturnDataEq i j →
    ∃ e : LatticeHalfEdge,
      historyParity blank blank_blockAligned i e ≠ historyParity blank blank_blockAligned j e := by
  intro i j hij h
  obtain ⟨_, hrot, _⟩ := h
  exact returns_label_separation blank blank_blockAligned i j hij hrot

/-- **The conditional counter-instance.** An ordered pair i < j satisfying the relation yields one common authentic
package (one record, one restricted oracle pair correct at both returns) together with a half-edge whose labels at
the two returns differ. It asserts no pair. -/
theorem collision_package_witness : ∀ (i j : Nat), i < j → BlankReturnDataEq i j →
    ∃ (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
      (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (e : LatticeHalfEdge),
      RealisesArcs R blank i ∧ RotorOracleCorrect blank blank_blockAligned i R o ∧
      VisOracleCorrect blank blank_blockAligned i R.erase ov ∧
      RealisesArcs R blank j ∧ RotorOracleCorrect blank blank_blockAligned j R o ∧
      VisOracleCorrect blank blank_blockAligned j R.erase ov ∧
      historyParity blank blank_blockAligned i e ≠ historyParity blank blank_blockAligned j e := by
  intro i j hij h
  obtain ⟨R, o, ov, hR₁, ho₁, hov₁, hR₂, ho₂, hov₂⟩ := commonPackage_of_blankReturnDataEq i j h
  obtain ⟨e, he⟩ := collision_label_witness i j hij h
  exact ⟨R, o, ov, e, hR₁, ho₁, hov₁, hR₂, ho₂, hov₂, he⟩

/-- **COR-DET, injectivity to determination.** The two authentic odd returns of the determination hypothesis share
one record and agreeing oracle pairs, so COR-BRIDGE forward gives the relation; injectivity gives equal indices; the
labels at the shared half-edge are then equal. -/
theorem determinedByData_of_oddBlankReturnDataInjective : OddBlankReturnDataInjective → DeterminedByData := by
  intro hinj j₁ j₂ R o₁ o₂ ov₁ ov₂ e hj₁ hj₂ hR₁ ho₁ hov₁ hR₂ ho₂ hov₂ hoeq hoveq
  exact congrArg (fun k => historyParity blank blank_blockAligned k e)
    (hinj j₁ j₂ hj₁ hj₂
      (blankReturnDataEq_of_package j₁ j₂ R o₁ o₂ ov₁ ov₂ hR₁ ho₁ hov₁ hR₂ ho₂ hov₂ hoeq hoveq))

/-- **A collision refutes determination.** For an ordered pair i < j of odd returns satisfying the relation,
`DeterminedByData` is instantiated at the common package (both oracle pairs the same, agreement by reflexivity) and at
the half-edge SUPPLIED BY `collision_label_witness`, whose labels differ. -/
theorem not_determinedByData_of_collision : ∀ (i j : Nat), i < j → i % 2 = 1 → j % 2 = 1 → BlankReturnDataEq i j → ¬ DeterminedByData := by
  intro i j hij hi hj h hD
  obtain ⟨R, o, ov, hR₁, ho₁, hov₁, hR₂, ho₂, hov₂⟩ := commonPackage_of_blankReturnDataEq i j h
  obtain ⟨e, he⟩ := collision_label_witness i j hij h
  exact he (hD i j R o o ov ov e hi hj hR₁ ho₁ hov₁ hR₂ ho₂ hov₂ (fun _ => rfl) (fun _ => rfl))

/-- **COR-DET, determination to injectivity.** For odd i and j satisfying the relation, trichotomy: either strict
order contradicts `not_determinedByData_of_collision` (the reversed order through the symmetry of the relation). -/
theorem oddBlankReturnDataInjective_of_determinedByData : DeterminedByData → OddBlankReturnDataInjective := by
  intro hD i j hi hj h
  rcases Nat.lt_trichotomy i j with hij | hij | hij
  · exact (not_determinedByData_of_collision i j hij hi hj h hD).elim
  · exact hij
  · exact (not_determinedByData_of_collision j i hij hj hi (blankReturnDataEq_symm i j h) hD).elim

/-- **COR-DET**: the unchanged `DeterminedByData` is equivalent to the injectivity property (an equivalence of
properties; neither side is established). -/
theorem determinedByData_iff_oddBlankReturnDataInjective : DeterminedByData ↔ OddBlankReturnDataInjective :=
  ⟨oddBlankReturnDataInjective_of_determinedByData, determinedByData_of_oddBlankReturnDataInjective⟩

/-- **COR-DET, negated form**: `DeterminedByData` fails exactly when an ordered pair i < j of odd blank returns
satisfying the relation exists. Forward by contradiction: without such a pair the injectivity property holds
(trichotomy and symmetry), hence determination. It asserts no pair. -/
theorem not_determinedByData_iff_collision : ¬ DeterminedByData ↔ ∃ (i j : Nat), i < j ∧ i % 2 = 1 ∧ j % 2 = 1 ∧ BlankReturnDataEq i j := by
  constructor
  · intro hnD
    apply Classical.byContradiction
    intro hno
    apply hnD
    apply determinedByData_of_oddBlankReturnDataInjective
    intro i j hi hj h
    rcases Nat.lt_trichotomy i j with hij | hij | hij
    · exact (hno ⟨i, j, hij, hi, hj, h⟩).elim
    · exact hij
    · exact (hno ⟨j, i, hij, hj, hi, blankReturnDataEq_symm i j h⟩).elim
  · intro hex
    obtain ⟨i, j, hij, hi, hj, h⟩ := hex
    exact not_determinedByData_of_collision i j hij hi hj h

end TurmiteLean.Parity
