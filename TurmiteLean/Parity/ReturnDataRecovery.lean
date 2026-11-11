import TurmiteLean.Parity.ReturnDataInjectivity
import TurmiteLean.Parity.C2RecoveryEquivalence

/-!
# The reduction connected to the reviewed recovery results

Item 6 of the m6-permitted-data-bridge commission (`docs/m6_permitted_data_bridge_instruction_verbatim.md`), through
the reviewed equivalences `determination_equiv` (`DeterminationEquivalence.lean`) and
`determinedByData_iff_c2EventualRecovery` (`C2RecoveryEquivalence.lean`) and COR-DET
(`determinedByData_iff_oddBlankReturnDataInjective`, `ReturnDataInjectivity.lean`):

* `determinedByFiniteObservations_iff_oddBlankReturnDataInjective`: the unchanged `DeterminedByFiniteObservations`
  holds exactly when the injectivity property `OddBlankReturnDataInjective` holds;
* `c2EventualRecovery_iff_oddBlankReturnDataInjective`: the unchanged `C2EventualRecovery` holds exactly when the
  injectivity property holds.

The three existing propositions `DeterminedByData`, `DeterminedByFiniteObservations` and `C2EventualRecovery` and
their definitions are unchanged. These are equivalences of properties. Neither injectivity nor determination is
established. No algorithm for recovering the return index is constructed, and no M6/M7 residual input is eliminated.
No collision is constructed. The C2 and replay budgets are unchanged; U1 is unresolved; duration bounds and
convex-corner avoidance are not formalised; recovery is not integrated into M6/M7; nothing is evaluated.
-/

namespace TurmiteLean.Parity

/-- **Finite-observation determination is equivalent to the injectivity property** (through the reviewed
`determination_equiv` and COR-DET; an equivalence of properties, neither side established). -/
theorem determinedByFiniteObservations_iff_oddBlankReturnDataInjective : DeterminedByFiniteObservations ↔ OddBlankReturnDataInjective :=
  determination_equiv.symm.trans determinedByData_iff_oddBlankReturnDataInjective

/-- **Eventual recovery by the concrete selector composition is equivalent to the injectivity property** (through
the reviewed `determinedByData_iff_c2EventualRecovery` and COR-DET; an equivalence of properties, neither side
established). -/
theorem c2EventualRecovery_iff_oddBlankReturnDataInjective : C2EventualRecovery ↔ OddBlankReturnDataInjective :=
  determinedByData_iff_c2EventualRecovery.symm.trans determinedByData_iff_oddBlankReturnDataInjective

end TurmiteLean.Parity
