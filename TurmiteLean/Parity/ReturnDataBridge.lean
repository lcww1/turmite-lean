import TurmiteLean.Parity.SemanticState
import TurmiteLean.Parity.StageRecord

/-!
# The permitted-data bridge on the blank trajectory (COR-BRIDGE)

Items 2 and 3 of the m6-permitted-data-bridge commission (`docs/m6_permitted_data_bridge_instruction_verbatim.md`).

**The semantic relation** (item 2). `BlankReturnDataEq i j` is, for arbitrary return indices i and j of the blank
start, the conjunction of exactly three equalities, in the orientation of the hypotheses of the reviewed
`blank_returns_classification` (`ReflectionReturns.lean`): the visited sets `visitedIter i blank emptyVisited` and
`visitedIter j blank emptyVisited` are equal; the rotor fields agree at every cell, the rotor of
`lapIter j blank x` being that of `lapIter i blank x`; and the COMPLETE stored records of the two stage states,
`stageRecord (lapIter i blank) (visitedIter i blank emptyVisited)` and
`stageRecord (lapIter j blank) (visitedIter j blank emptyVisited)`, are equal: all ten fields of `StoredArcState`,
the dependent N and π included, with the reviewed timestamps of `stageRecord` (arcs0, c0, F0 and arcsAtt describe the
stage at the return; arcs1, c1, F1 and arcsFos the next stage). Neither the erasure of the record nor a field-wise or
finite criterion replaces the record equality. The relation is semantic, not an operational equality test: it is a
proposition about two returns of the actual walk, with no decidability instance and no Boolean test. Oddness is kept
separate from it; the injectivity property of `ReturnDataInjectivity.lean` adds it. `blankReturnDataEq_iff` unfolds
the relation; `blankReturnDataEq_refl` and `blankReturnDataEq_symm` are its reflexivity and symmetry.

**COR-BRIDGE, forward** (`blankReturnDataEq_of_package`, item 3). Two authentic blank returns i and j realising ONE
stored record `R`, with restricted rotor oracles on the original domain `{c : Cell // ¬ R.Material c}` and restricted
visitedness oracles on the original domain `{u : Cell // ¬ R.erase.NDom u}`, each correct at its own return, the two
rotor oracles agreeing pointwise on their entire domain and so the two visitedness oracles, give the relation.
Route, every link reviewed: the visited sets by `visitedLookup_correct_arcs` at i and at j, `visitedLookup_ext` and
`W_returnTime_visited` at both returns; the rotor fields by `rotorLookup_ext_returns` (both starts blank) and
`W_returnTime_symbols` at both returns; the records by `RealisesArcs.eq_observeArcs` and `observeArcs_eq_stageRecord`
at both returns. No hypothesis relates i and j; no oddness, crossing label or full symbol field is assumed; the
agreement is agreement of the whole oracle functions, never agreement on a finite footprint.

**COR-BRIDGE, converse** (`commonPackage_of_blankReturnDataEq`). The relation gives one common record and one
restricted oracle pair correct at both returns. The record is the reviewed semantic projection of the return i,
realising i (`observeArcs_realises`) and j (`realisesArcs_iff_eq`, through `observeArcs_eq_stageRecord` at both
returns and the record equality). The oracles are the reviewed actual-oracle witnesses of `SemanticState.lean` at i,
correct at i by definition and at j by transporting correctness through the supplied equalities: the rotor equality
with `W_returnTime_symbols`, the visited-set equality with `W_returnTime_visited`. These canonical actual oracles read
actual history: they are witnesses inside these semantic proofs, not implementations from stored data, and they occur
in no statement and no definition of this module.

**The two iffs.** `blankReturnDataEq_iff_commonPackage`: the relation holds exactly when a common authentic package
exists (one record and one restricted oracle pair, correct at both returns); `blankReturnDataEq_iff_agreeingPackages`:
exactly when one record and two correct restricted oracle pairs agreeing pointwise on their entire domains exist. The
bridge itself requires no oddness.

Not claimed: anything about which pairs of returns satisfy the relation. Nothing here is evaluated; no return index is
recovered and no collision is constructed.
-/

namespace TurmiteLean.Parity

/-- **The semantic equality of blank-return data** (item 2), for arbitrary return indices i and j: equal visited
sets, equal rotor fields and equal COMPLETE stored records (`stageRecord`: all ten fields with their reviewed
timestamps, the dependent N and π included). A semantic relation, not an operational test; oddness is not part of
it. -/
def BlankReturnDataEq (i j : Nat) : Prop :=
  visitedIter i blank emptyVisited = visitedIter j blank emptyVisited ∧
  (∀ x, rotorOf (lapIter j blank x) = rotorOf (lapIter i blank x)) ∧
  stageRecord (lapIter i blank) (visitedIter i blank emptyVisited) =
    stageRecord (lapIter j blank) (visitedIter j blank emptyVisited)

/-- The relation, unfolded: exactly its three equalities. -/
theorem blankReturnDataEq_iff : ∀ (i j : Nat), BlankReturnDataEq i j ↔
    (visitedIter i blank emptyVisited = visitedIter j blank emptyVisited ∧
     (∀ x, rotorOf (lapIter j blank x) = rotorOf (lapIter i blank x)) ∧
     stageRecord (lapIter i blank) (visitedIter i blank emptyVisited) =
       stageRecord (lapIter j blank) (visitedIter j blank emptyVisited)) :=
  fun _ _ => Iff.rfl

/-- Reflexivity of the relation. -/
theorem blankReturnDataEq_refl : ∀ (i : Nat), BlankReturnDataEq i i :=
  fun _ => ⟨rfl, fun _ => rfl, rfl⟩

/-- Symmetry of the relation (each equality reversed). -/
theorem blankReturnDataEq_symm : ∀ (i j : Nat), BlankReturnDataEq i j → BlankReturnDataEq j i := by
  intro i j h
  obtain ⟨hV, hrot, hrec⟩ := h
  exact ⟨hV.symm, fun x => (hrot x).symm, hrec.symm⟩

/-- **COR-BRIDGE, forward.** Two authentic blank returns i and j realising one record `R`, with correct restricted
oracle pairs on the original domains agreeing pointwise on those ENTIRE domains, satisfy the relation: the visited
sets through the visitedness lookups and their extensionality, the rotor fields through the rotor lookups across
returns, the records through the uniqueness of the realised record and the stage-record identity. No oddness, no
hypothesis relating i and j. -/
theorem blankReturnDataEq_of_package : ∀ (i j : Nat) (R : StoredArcState)
    (o₁ o₂ : {c : Cell // ¬ R.Material c} → Rotor) (ov₁ ov₂ : {u : Cell // ¬ R.erase.NDom u} → Bool),
    RealisesArcs R blank i → RotorOracleCorrect blank blank_blockAligned i R o₁ →
    VisOracleCorrect blank blank_blockAligned i R.erase ov₁ →
    RealisesArcs R blank j → RotorOracleCorrect blank blank_blockAligned j R o₂ →
    VisOracleCorrect blank blank_blockAligned j R.erase ov₂ →
    (∀ c, o₁ c = o₂ c) → (∀ u, ov₁ u = ov₂ u) → BlankReturnDataEq i j := by
  intro i j R o₁ o₂ ov₁ ov₂ hR₁ ho₁ hov₁ hR₂ ho₂ hov₂ ho hov
  refine ⟨?_, ?_, ?_⟩
  · have h₁ := visitedLookup_correct_arcs blank blank_blockAligned i R hR₁ ov₁ hov₁
    have h₂ := visitedLookup_correct_arcs blank blank_blockAligned j R hR₂ ov₂ hov₂
    rw [W_returnTime_visited blank blank_blockAligned i] at h₁
    rw [W_returnTime_visited blank blank_blockAligned j] at h₂
    funext u
    rw [← h₁ u, ← h₂ u]
    exact visitedLookup_ext R.erase ov₁ ov₂ u (fun hu => hov ⟨u, hu⟩)
  · intro x
    have hx := rotorLookup_ext_returns blank blank blank_blockAligned blank_blockAligned i j R hR₁ hR₂ o₁ o₂
      ho₁ ho₂ x (fun hm => ho ⟨x, hm⟩)
    rw [W_returnTime_symbols blank blank_blockAligned i, W_returnTime_symbols blank blank_blockAligned j] at hx
    exact hx.symm
  · exact (observeArcs_eq_stageRecord blank i).symm.trans
      ((RealisesArcs.eq_observeArcs hR₁).symm.trans
        ((RealisesArcs.eq_observeArcs hR₂).trans (observeArcs_eq_stageRecord blank j)))

/-- **COR-BRIDGE, converse.** The relation gives one common record, realising both returns, and one restricted
oracle pair on its original domains, correct at both returns. The witnesses (the semantic projection of the return i
and the actual restricted oracles at i) are chosen inside this proof; correctness at j is transported through the
record, rotor and visited-set equalities. -/
theorem commonPackage_of_blankReturnDataEq : ∀ (i j : Nat), BlankReturnDataEq i j →
    ∃ (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
      (ov : {u : Cell // ¬ R.erase.NDom u} → Bool),
      RealisesArcs R blank i ∧ RotorOracleCorrect blank blank_blockAligned i R o ∧
      VisOracleCorrect blank blank_blockAligned i R.erase ov ∧
      RealisesArcs R blank j ∧ RotorOracleCorrect blank blank_blockAligned j R o ∧
      VisOracleCorrect blank blank_blockAligned j R.erase ov := by
  intro i j h
  obtain ⟨hV, hrot, hrec⟩ := h
  have hR : observeArcs blank i = observeArcs blank j :=
    ((observeArcs_eq_stageRecord blank i).trans hrec).trans (observeArcs_eq_stageRecord blank j).symm
  refine ⟨observeArcs blank i, actualRotorOracle blank blank_blockAligned i (observeArcs blank i),
    actualVisOracle blank blank_blockAligned i (observeArcs blank i).erase, observeArcs_realises blank i,
    actualRotorOracle_correct blank blank_blockAligned i (observeArcs blank i),
    actualVisOracle_correct blank blank_blockAligned i (observeArcs blank i).erase, ?_, ?_, ?_⟩
  · exact (realisesArcs_iff_eq (observeArcs blank i) blank j).mpr hR
  · intro c
    rw [actualRotorOracle_eq_lapIter blank blank_blockAligned i (observeArcs blank i) c,
      W_returnTime_symbols blank blank_blockAligned j]
    exact (hrot c.val).symm
  · intro u
    rw [actualVisOracle_correct blank blank_blockAligned i (observeArcs blank i).erase u,
      W_returnTime_visited blank blank_blockAligned i, W_returnTime_visited blank blank_blockAligned j, hV]

/-- **The relation is equivalent to a common authentic package**: one record realising both returns and one
restricted oracle pair on its original domains, correct at both returns. -/
theorem blankReturnDataEq_iff_commonPackage : ∀ (i j : Nat), BlankReturnDataEq i j ↔
    ∃ (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
      (ov : {u : Cell // ¬ R.erase.NDom u} → Bool),
      RealisesArcs R blank i ∧ RotorOracleCorrect blank blank_blockAligned i R o ∧
      VisOracleCorrect blank blank_blockAligned i R.erase ov ∧
      RealisesArcs R blank j ∧ RotorOracleCorrect blank blank_blockAligned j R o ∧
      VisOracleCorrect blank blank_blockAligned j R.erase ov := by
  intro i j
  constructor
  · exact commonPackage_of_blankReturnDataEq i j
  · intro hp
    obtain ⟨R, o, ov, hR₁, ho₁, hov₁, hR₂, ho₂, hov₂⟩ := hp
    exact blankReturnDataEq_of_package i j R o o ov ov hR₁ ho₁ hov₁ hR₂ ho₂ hov₂ (fun _ => rfl) (fun _ => rfl)

/-- **The relation is equivalent to two agreeing authentic packages**: one record realising both returns and two
restricted oracle pairs on its original domains, each correct at its return, agreeing pointwise on their entire
domains. -/
theorem blankReturnDataEq_iff_agreeingPackages : ∀ (i j : Nat), BlankReturnDataEq i j ↔
    ∃ (R : StoredArcState) (o₁ o₂ : {c : Cell // ¬ R.Material c} → Rotor)
      (ov₁ ov₂ : {u : Cell // ¬ R.erase.NDom u} → Bool),
      RealisesArcs R blank i ∧ RotorOracleCorrect blank blank_blockAligned i R o₁ ∧
      VisOracleCorrect blank blank_blockAligned i R.erase ov₁ ∧
      RealisesArcs R blank j ∧ RotorOracleCorrect blank blank_blockAligned j R o₂ ∧
      VisOracleCorrect blank blank_blockAligned j R.erase ov₂ ∧
      (∀ c, o₁ c = o₂ c) ∧ (∀ u, ov₁ u = ov₂ u) := by
  intro i j
  constructor
  · intro h
    obtain ⟨R, o, ov, hR₁, ho₁, hov₁, hR₂, ho₂, hov₂⟩ := commonPackage_of_blankReturnDataEq i j h
    exact ⟨R, o, o, ov, ov, hR₁, ho₁, hov₁, hR₂, ho₂, hov₂, fun _ => rfl, fun _ => rfl⟩
  · intro hp
    obtain ⟨R, o₁, o₂, ov₁, ov₂, hR₁, ho₁, hov₁, hR₂, ho₂, hov₂, ho, hov⟩ := hp
    exact blankReturnDataEq_of_package i j R o₁ o₂ ov₁ ov₂ hR₁ ho₁ hov₁ hR₂ ho₂ hov₂ ho hov

end TurmiteLean.Parity
