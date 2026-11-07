import TurmiteLean.Parity.ObservationCorrectness

/-!
# Full-data determination is equivalent to finite-observation determination on the blank trajectory

Item 5 of the finite-observations commission: the achievements (a) and (b) of §4.2 of
`docs/m6_current_data_determination_report.md`, as propositions on the blank trajectory R, and their equivalence.

**The class.** A situation is (j, R, o, ov, e) with j odd, `RealisesArcs R blank j`,
`RotorOracleCorrect blank blank_blockAligned j R o` and `VisOracleCorrect blank blank_blockAligned j R.erase ov`; its
label is the actual crossing parity `historyParity blank blank_blockAligned j e`. Whole-record equality
R_{S₁} = R_{S₂} is a HYPOTHESIS of the comparison of situations, exactly as in (a) and (b): here it is already
substituted, both situations sharing ONE record variable `R`, which is what makes the two oracle domains, derived from
the record, coincide as types. The observer never decides equality of records. The representative half-edge is one
shared `e`; the comparison indices are independent.

* `DeterminedByData` is (a)_R and `DeterminedByFiniteObservations` is (b)_R.
* `determinedByData_imp_finite` proves (a) ⇒ (b) through a completed observer transcript and the full-oracle theorem
  `observed_oracles_eq`: this is the converse that §4.3 of the report did not have ("No converse is claimed" there,
  where only (c) ⇒ (b) ⇒ (a) was recorded).
* `finite_imp_determinedByData` proves (b) ⇒ (a): equal whole functions agree on every finite list.
* `determination_equiv` states (a)_R ⇔ (b)_R.

**What this does not prove.** It is an equivalence of PROPERTIES. It proves neither property, does not establish that
Λ is a singleton, and computes no parity label. The vacuity warning of §4.3 applies: on R alone, if
i ↦ (R_i, o_i, ov_i) is injective on odd i, (a)_R holds trivially — two situations with equal data are the same
situation — and recovers nothing; that injectivity is not established here and nothing depends on it, and by the
equivalence (b)_R would then hold as well, equally without a recovery rule. No blank-walk replay, M2 interpretation,
candidate enumeration, C2 comparison or achievement (c) occurs. The pointwise classical domain decisions that remain
in the mathematical operational model are exactly `R.erase.NDom u` inside `visitedLookupQ` and `R.Material x` inside
`rotorLookupQ`, Prop-valued tests decided by `Classical.propDecidable`; the tests `y ∈ s.discovered` and
`(exploration R ov fuel).queue = []` and the Boolean answers are decidable and computable. The stored reads are the
reviewed record functions (the stored N on dom(N); on the material, `StoredArcState.materialRotor`, whose own classical
content is that of `recoverTile` and `tileFrom` in `StoredArcs.lean`). U1, an executable representation of the record
with decidable membership, is unresolved.
-/

namespace TurmiteLean.Parity

/-- **(a)_R — determination by the entire permitted data**, on the blank trajectory (§4.2 (a) of the current-data
determination report). At two authentic odd blank returns j₁ and j₂ realising the same stored record, with correct
restricted oracle pairs (o₁, ov₁) and (o₂, ov₂), equality of the ENTIRE permitted data — the record (substituted: one
`R`), both whole oracle functions and the representative half-edge (one `e`) — implies equality of the actual
crossing-parity labels. The report's quantifiers: "the return indices i₁, i₂ are arbitrary odd numbers (not required
equal: i is not permitted data)"; "the oracle agreement required is equality of the FULL functions". No hypothesis
relates j₁ and j₂. -/
def DeterminedByData : Prop :=
  ∀ (j₁ j₂ : Nat) (R : StoredArcState) (o₁ o₂ : {c : Cell // ¬ R.Material c} → Rotor)
    (ov₁ ov₂ : {u : Cell // ¬ R.erase.NDom u} → Bool) (e : LatticeHalfEdge),
    j₁ % 2 = 1 → j₂ % 2 = 1 →
    RealisesArcs R blank j₁ → RotorOracleCorrect blank blank_blockAligned j₁ R o₁ →
    VisOracleCorrect blank blank_blockAligned j₁ R.erase ov₁ →
    RealisesArcs R blank j₂ → RotorOracleCorrect blank blank_blockAligned j₂ R o₂ →
    VisOracleCorrect blank blank_blockAligned j₂ R.erase ov₂ →
    (∀ c, o₁ c = o₂ c) → (∀ u, ov₁ u = ov₂ u) →
    historyParity blank blank_blockAligned j₁ e = historyParity blank blank_blockAligned j₂ e

/-- **(b)_R — determination by finitely many lawful observations**, on the blank trajectory (§4.2 (b) of the report).
For every authentic odd blank-return situation S₁ = (j₁, R, o₁, ov₁, e) there is a finite list Q of reviewed queries,
each lawful for R and CARRYING S₁'S ANSWERS (`q.AgreesWith R o₁ ov₁`: without this conjunct Q could be unsatisfiable
and the property vacuous), such that every authentic odd blank-return situation S₂ = (j₂, R, o₂, ov₂, e) with the same
record and representative half-edge that merely AGREES ON Q has the same label. The report's quantifiers: "a finite
list Q of questions q with `q.Lawful R` (R := R_{S₁}), carrying S₁'s answers, such that every S₂ ∈ 𝒮 with
R_{S₂} = R, e_{S₂} = e_{S₁} and `q.AgreesWith R o' ov'` for every q ∈ Q, where (o', ov') := (o_{S₂}, ov_{S₂}), has
λ_{S₂} = λ_{S₁}". Agreement on the finite list is NOT replaced by equality of whole functions, and j₂ is independent of
j₁. -/
def DeterminedByFiniteObservations : Prop :=
  ∀ (j₁ : Nat) (R : StoredArcState) (o₁ : {c : Cell // ¬ R.Material c} → Rotor)
    (ov₁ : {u : Cell // ¬ R.erase.NDom u} → Bool) (e : LatticeHalfEdge),
    j₁ % 2 = 1 → RealisesArcs R blank j₁ → RotorOracleCorrect blank blank_blockAligned j₁ R o₁ →
    VisOracleCorrect blank blank_blockAligned j₁ R.erase ov₁ →
    ∃ Q : List Query, (∀ q ∈ Q, q.Lawful R ∧ q.AgreesWith R o₁ ov₁) ∧
      ∀ (j₂ : Nat) (o₂ : {c : Cell // ¬ R.Material c} → Rotor) (ov₂ : {u : Cell // ¬ R.erase.NDom u} → Bool),
        j₂ % 2 = 1 → RealisesArcs R blank j₂ → RotorOracleCorrect blank blank_blockAligned j₂ R o₂ →
        VisOracleCorrect blank blank_blockAligned j₂ R.erase ov₂ →
        (∀ q ∈ Q, q.AgreesWith R o₂ ov₂) →
        historyParity blank blank_blockAligned j₂ e = historyParity blank blank_blockAligned j₁ e

/-- **(a)_R ⇒ (b)_R**, through a completed observer transcript. Given S₁, sufficient fuel is obtained INSIDE this proof
from `exploration_terminates` (a classical witness; the observer never receives it); Q is the combined transcript of
`observation R o₁ ov₁ fuel`, lawful (`observation_transcript_lawful`) and carrying S₁'s answers
(`agreesWith_of_oracles_eq` with the pair itself); a situation S₂ agreeing on Q has, by `observed_oracles_eq`, both
oracle functions equal to S₁'s, and (a)_R gives the labels equal. -/
theorem determinedByData_imp_finite : DeterminedByData → DeterminedByFiniteObservations := by
  intro hA j₁ R o₁ ov₁ e hj₁ hR₁ ho₁ hov₁
  obtain ⟨fuel, hc⟩ := exploration_terminates blank blank_blockAligned j₁ R ov₁ hR₁ hov₁
  refine ⟨(observation R o₁ ov₁ fuel).transcript, fun q hq => ⟨observation_transcript_lawful R o₁ ov₁ fuel q hq,
    agreesWith_of_oracles_eq R o₁ o₁ ov₁ ov₁ fuel (fun _ => rfl) (fun _ => rfl) q hq⟩, ?_⟩
  intro j₂ o₂ ov₂ hj₂ hR₂ ho₂ hov₂ hagree
  obtain ⟨hv, hr⟩ := observed_oracles_eq j₁ j₂ R o₁ o₂ ov₁ ov₂ fuel hR₁ ho₁ hov₁ hR₂ ho₂ hov₂ hc hagree
  exact (hA j₁ j₂ R o₁ o₂ ov₁ ov₂ e hj₁ hj₂ hR₁ ho₁ hov₁ hR₂ ho₂ hov₂ (fun c => (hr c).symm)
    (fun u => (hv u).symm)).symm

/-- **(b)_R ⇒ (a)_R**: take Q from (b) at S₁; S₂, whose oracle functions equal S₁'s, agrees with every question
carrying S₁'s answers (`Query.agreesWith_of_eq`). -/
theorem finite_imp_determinedByData : DeterminedByFiniteObservations → DeterminedByData := by
  intro hB j₁ j₂ R o₁ o₂ ov₁ ov₂ e hj₁ hj₂ hR₁ ho₁ hov₁ hR₂ ho₂ hov₂ hoeq hoveq
  obtain ⟨Q, hQ, hdet⟩ := hB j₁ R o₁ ov₁ e hj₁ hR₁ ho₁ hov₁
  exact (hdet j₂ o₂ ov₂ hj₂ hR₂ ho₂ hov₂
    (fun q hq => Query.agreesWith_of_eq R o₁ o₂ ov₁ ov₂ hoeq hoveq q (hQ q hq).2)).symm

/-- **(a)_R ⇔ (b)_R** on the blank trajectory: an equivalence of properties, neither of which is proved here. -/
theorem determination_equiv : DeterminedByData ↔ DeterminedByFiniteObservations :=
  ⟨determinedByData_imp_finite, finite_imp_determinedByData⟩

end TurmiteLean.Parity
