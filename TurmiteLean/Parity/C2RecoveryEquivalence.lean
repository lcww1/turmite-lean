import TurmiteLean.Parity.C2SearchCorrectness

/-!
# C2 recovery, part 5: the precise conditional recovery equivalence

Item 6 of the m6-c2-recovery commission.

**The concrete eventual-recovery property.** `C2EventualRecovery` states, for the explicitly constructed selector
composition `c2Recover` of part 1: for every authentic odd blank-return situation (i odd, `RealisesArcs R blank i`,
both original restricted oracles correct at i) there exists N such that every fuel at least N returns `some` of that
situation's actual crossing label `historyParity blank blank_blockAligned i e`.

**The equivalences.** `determinedByData_iff_c2EventualRecovery : DeterminedByData ↔ C2EventualRecovery`. The forward
direction is the reviewed eventual-singleton theorem `determinedByData_eventually_singleton` (through
`determinedByData_c2Recover_eventually`). The converse compares two authentic odd situations sharing R and e with
pointwise-equal restricted oracle functions: the two return indices are arbitrary (NO equal-index assumption); the
oracle functions are identified by function extensionality; at the common fuel `max N₁ N₂` (a witness of the proof)
the rule has ONE answer, which is `some` of both actual labels, so the labels are equal. Through the reviewed
`determination_equiv`, `determinedByFiniteObservations_iff_c2EventualRecovery` relates the property to the unchanged
`DeterminedByFiniteObservations`.

**What this is and is not.** An equivalence of PROPERTIES for the explicitly constructed mathematical rule: none of
`DeterminedByData`, `DeterminedByFiniteObservations` and `C2EventualRecovery` is proved true (or false) here. It is
not identified with an executable or elementary-step interpretation of achievement (c), and the established M1/M2
access contract is preserved (no new contract is introduced).

Scope. The adopted M2 construction and the M1 reading (individual pointwise stored-field or domain reads, all inside
the reviewed boundary `c2ReadsOf`, reused unchanged) are continued within their recorded scope; the established M1/M2
access contract is preserved and no new contract is introduced. U1 remains unresolved: this is a mathematical
operational model, not a claim of executable stored-record access, and resolving U1 is not needed to prove these
results in the existing mathematical access model. Everything is symbolic: no concrete trajectory or candidate is
evaluated, the search is not executed, and no synthetic witness, Golly run, extraction, empirical validation, push,
amendment of earlier commits or Addendum 4 work is involved. The correctness theorems are conditional on input
authenticity: `none` is not an authenticity rejection (it covers incompleteness, the completed-empty result and the
completed two-label result), and neither readiness nor a labelled result is an authenticity test. The trial fuel, the
search limit, the number of attempts and elementary execution time are four different quantities, none equated with
another: no running-time bound and no executable implementation is claimed. None of `DeterminedByData`,
`DeterminedByFiniteObservations` and `C2EventualRecovery` is proved true or false, and neither a singleton nor a
two-label occurrence on R is established; nothing here is an executable or elementary-step reading of achievement
(c). Stop line: no execution of the search, no universal determination or non-determination on R, no resolution of
U1, no selector integrated into M6/M7, no elimination of the transducer's residual inputs, no empirical execution and
no Addendum 4.
-/

namespace TurmiteLean.Parity

/-! ## The concrete eventual-recovery property -/

/-- **Eventual recovery by the concrete selector composition `c2Recover`**: for every authentic odd blank-return
situation (i odd, R realising the blank return i, both original restricted oracles correct at i, and the half-edge
e) there exists N such that every fuel at least N returns `some` of that situation's actual crossing label. A
statement-side proposition: it is neither proved nor refuted here. -/
def C2EventualRecovery : Prop :=
  ∀ (i : Nat) (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (e : LatticeHalfEdge),
    i % 2 = 1 → RealisesArcs R blank i → RotorOracleCorrect blank blank_blockAligned i R o →
    VisOracleCorrect blank blank_blockAligned i R.erase ov →
    ∃ N, ∀ fuel, N ≤ fuel → (c2Recover R o ov e fuel).answer = some (historyParity blank blank_blockAligned i e)

/-- The definition of `C2EventualRecovery`, unfolded. -/
theorem c2EventualRecovery_iff :
    C2EventualRecovery ↔
      ∀ (i : Nat) (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
        (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (e : LatticeHalfEdge),
        i % 2 = 1 → RealisesArcs R blank i → RotorOracleCorrect blank blank_blockAligned i R o →
        VisOracleCorrect blank blank_blockAligned i R.erase ov →
        ∃ N, ∀ fuel, N ≤ fuel → (c2Recover R o ov e fuel).answer = some (historyParity blank blank_blockAligned i e) :=
  Iff.rfl

/-! ## Both directions -/

/-- **Forward**: `DeterminedByData` gives eventual recovery (the reviewed eventual-singleton theorem, through
`determinedByData_c2Recover_eventually`). -/
theorem determinedByData_imp_c2EventualRecovery : DeterminedByData → C2EventualRecovery :=
  fun hD i R o ov e hi hR ho hov => determinedByData_c2Recover_eventually hD i R o ov e hi hR ho hov

/-- **Converse**: eventual recovery gives `DeterminedByData`. Two authentic odd situations share R and e and have
pointwise-equal restricted oracle functions; their return indices are arbitrary (no equal-index assumption). After
identifying the oracle functions, the rule at the common fuel `max N₁ N₂` (a witness of the proof) has one answer,
`some` of both actual labels. -/
theorem c2EventualRecovery_imp_determinedByData : C2EventualRecovery → DeterminedByData := by
  intro hRec j₁ j₂ R o₁ o₂ ov₁ ov₂ e hj₁ hj₂ hR₁ ho₁ hov₁ hR₂ ho₂ hov₂ hoeq hoveq
  have ho : o₁ = o₂ := funext hoeq
  have hov : ov₁ = ov₂ := funext hoveq
  subst ho
  subst hov
  obtain ⟨N₁, h₁⟩ := hRec j₁ R o₁ ov₁ e hj₁ hR₁ ho₁ hov₁
  obtain ⟨N₂, h₂⟩ := hRec j₂ R o₁ ov₁ e hj₂ hR₂ ho₂ hov₂
  exact Option.some.inj ((h₁ (max N₁ N₂) (Nat.le_max_left N₁ N₂)).symm.trans (h₂ (max N₁ N₂) (Nat.le_max_right N₁ N₂)))

/-! ## The equivalences -/

/-- **`DeterminedByData` is equivalent to eventual recovery by the concrete selector composition** (an equivalence of
properties; neither side is proved). -/
theorem determinedByData_iff_c2EventualRecovery : DeterminedByData ↔ C2EventualRecovery :=
  ⟨determinedByData_imp_c2EventualRecovery, c2EventualRecovery_imp_determinedByData⟩

/-- **The unchanged `DeterminedByFiniteObservations` is equivalent to eventual recovery**, through the reviewed
`determination_equiv` (an equivalence of properties; neither side is proved). -/
theorem determinedByFiniteObservations_iff_c2EventualRecovery : DeterminedByFiniteObservations ↔ C2EventualRecovery :=
  determination_equiv.symm.trans determinedByData_iff_c2EventualRecovery

end TurmiteLean.Parity
