import TurmiteLean.Parity.NonRepetition
import TurmiteLean.Parity.ReflectionReturns
import TurmiteLean.Parity.BoundedReturns

/-!
# Distinct returns: distinct symbol fields and distinct crossing labels (REC, COR-FIELDS)

Item 4 of the m6-return-separation commission (`docs/m6_return_separation_instruction_verbatim.md`), for a
block-aligned start σ₀ — needed for the return times T_i := `returnTime σ₀ hb.finiteRotorSupport i` and the
history identification — through the reviewed return-time identities and their strict ordering.

* `returns_symbols_ne`: two returns i < j have different full symbol fields — A0 (`core_state_no_repeat`,
  `NonRepetition.lean`) at T_i < T_j (`returnTime_lt_of_lt`), both states at (0, 0) heading north
  (`atOrigin_W_returnTime`).
* `stage_field_injective`: for a block-aligned start the stage field `lapIter i σ₀`, the symbol field at T_i
  (`W_returnTime_symbols`), determines i; `blank_stage_field_injective` (COR-FIELDS, verbatim from Appendix B
  of `docs/m6_actual_return_collisions_report.md`) is its blank-start specialisation.
* `returns_label_separation` (REC, the commissioned statement, verbatim from Appendix B): two returns i < j
  with equal full rotor fields have a half-edge whose actual crossing labels (`historyParity`) differ. Route:
  if every label agreed, the difference would be `fun _ => 0` (`parity_double`), and `returns_field` with
  `changedField_zero` would give equal stage fields, against `stage_field_injective`. Its hypotheses are
  exactly `BlockAligned σ₀`, i < j and the rotor equality: no oddness, reflection invariance, equal visited
  sets, equal records, request existence or nonzero-label premise.

Kept unchanged and not used here: `DeterminedByData` (`DeterminationEquivalence.lean`). Deferred by the
commission and not formalised: COR-BRIDGE (the assembly, as one named theorem, of the bridge from the
permitted-data package to the three equalities of the return classification) and COR-DET (that
`DeterminedByData` holds exactly when no two distinct odd blank returns share their permitted data) — a paper
consequence only. Determination on R is neither proved nor refuted; no collision is constructed; no duration
bound and no convex-corner statement is formalised; nothing is evaluated.
-/

namespace TurmiteLean.Parity

/-- Two distinct returns of a block-aligned start have different full symbol fields (A0 at the returns). -/
theorem returns_symbols_ne : ∀ (σ₀ : SymbolField) (hb : BlockAligned σ₀) (i j : Nat), i < j →
    (W σ₀ (returnTime σ₀ hb.finiteRotorSupport i)).symbols ≠
      (W σ₀ (returnTime σ₀ hb.finiteRotorSupport j)).symbols := by
  intro σ₀ hb i j hij
  have hi := atOrigin_W_returnTime σ₀ hb i
  have hj := atOrigin_W_returnTime σ₀ hb j
  exact core_state_no_repeat σ₀ _ _ (returnTime_lt_of_lt σ₀ hb.finiteRotorSupport hij)
    (hi.1.trans hj.1.symm) (hi.2.trans hj.2.symm)

/-- **Injectivity of the full stage symbol field at returns**, for a block-aligned start. -/
theorem stage_field_injective : ∀ (σ₀ : SymbolField), BlockAligned σ₀ →
    ∀ (i j : Nat), lapIter i σ₀ = lapIter j σ₀ → i = j := by
  intro σ₀ hb i j h
  rcases Nat.lt_trichotomy i j with hij | hij | hij
  · exfalso
    apply returns_symbols_ne σ₀ hb i j hij
    rw [W_returnTime_symbols σ₀ hb i, W_returnTime_symbols σ₀ hb j]
    exact h
  · exact hij
  · exfalso
    apply returns_symbols_ne σ₀ hb j i hij
    rw [W_returnTime_symbols σ₀ hb i, W_returnTime_symbols σ₀ hb j]
    exact h.symm

/-- **COR-FIELDS.** No two returns of the blank start share a full symbol field. -/
theorem blank_stage_field_injective : ∀ i j : Nat, lapIter i blank = lapIter j blank → i = j :=
  stage_field_injective blank blank_blockAligned

/-- **REC.** Two returns `i < j` of a block-aligned start with equal full rotor fields have some half-edge whose
actual crossing labels differ. -/
theorem returns_label_separation : ∀ (σ₀ : SymbolField) (hb : BlockAligned σ₀) (i j : Nat), i < j →
    (∀ x, rotorOf (lapIter j σ₀ x) = rotorOf (lapIter i σ₀ x)) →
    ∃ e : LatticeHalfEdge,
      historyParity σ₀ hb i e ≠ historyParity σ₀ hb j e := by
  intro σ₀ hb i j hij hrot
  apply Classical.byContradiction
  intro hall
  have heq : ∀ e, historyParity σ₀ hb i e = historyParity σ₀ hb j e := by
    intro e
    apply Classical.byContradiction
    intro hne
    exact hall ⟨e, hne⟩
  have hδ : (fun q => historyParity σ₀ hb i q + historyParity σ₀ hb j q) = (fun _ => (0 : Parity)) := by
    funext q
    rw [heq q]
    exact parity_double _
  have hf : lapIter j σ₀ = lapIter i σ₀ :=
    ((returns_field σ₀ σ₀ hb hb i j hrot).trans (congrArg (changedField (lapIter i σ₀)) hδ)).trans
      (changedField_zero (lapIter i σ₀))
  have hji := stage_field_injective σ₀ hb j i hf
  omega

end TurmiteLean.Parity
