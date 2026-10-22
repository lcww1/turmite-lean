import TurmiteLean.Parity.RequestScheduleD
import TurmiteLean.Parity.CompletionProvenanceD
import TurmiteLean.Parity.VectorInterface

/-!
# The empty-cache D-aware vector interface: conditional actual-history correctness recovered

The semantic premise `VecCorrect` on a finite answer vector is reused on the D-aware schedule:
`answersCorrectOn_foldD_of_vec` derives the answer-correctness premise for the reconstructed answer function
on the requests the D-aware fold actually emits — through the first schedule position of each request, so
no injectivity is needed for this direction. From it and the completed D-aware soundness proofs: decision
correctness for the empty-cache vector interface (`vectorD_decisions_correct`), completion under adequate
supplied budgets (`vectorD_complete`, `vectorD_complete_correct`), unchanged explicit exhaustion without that
premise (`vectorD_exhaustion_explicit`), explicit D outcomes with their witnesses, value 0 and no input
(`vectorD_axis_explicit`), provenance identifying every supplied label with its recorded vector coordinate and
every D root with its state and witness (`vectorD_provenance`, `vectorD_input_root_coordinate`), D's label
and decision bit from the axis theorem alone — no vector correctness (`vectorD_axis_history`,
`vectorD_axis_decision`), the request population off the mirror line (`vectorD_requests_not_meetsLine`) and
the no-request guarantee for components meeting the line under adequate budgets
(`vectorD_meetsLine_no_request`), and determinism combined with soundness across two actual returns with two
correct vectors (`vectorD_decisions_ext`). Nothing encodes correct decisions in the vector or the schedule:
the vector is a free finite input, the schedule a function of the permitted operational inputs, and
correctness a premise. The block-aligned reflection-invariant return (odd where the decision formulas
require it), the realising record, the correct restricted oracles and the valid supplied contexts remain
explicit semantic premises; nothing is extended to nonsymmetric starts or arbitrary class-𝒜 certificates.
-/

namespace TurmiteLean.Parity
open Classical

/-- The answer-correctness premise on the D-aware fold's emitted requests follows from vector correctness on
the D-aware schedule. -/
theorem answersCorrectOn_foldD_of_vec (σ₀ : SymbolField) (hb : BlockAligned σ₀) (i : Nat) (R : StoredArcState)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ov : {u : Cell // ¬ R.erase.NDom u} → Bool)
    (items : List (DecisionContext × Nat)) (vec : Fin (scheduleD R o ov items).length → Parity)
    (hvec : VecCorrect σ₀ hb i (scheduleD R o ov items) vec) :
    AnswersCorrectOn σ₀ hb i (decode (scheduleD R o ov items) vec)
      (ReceiptDX.requests (foldDX R o ov (decode (scheduleD R o ov items) vec) items CurveCache.empty).1) := by
  intro req hreq
  apply answersCorrectOn_of_vec σ₀ hb i _ vec hvec req
  rw [← scheduleD_eq R o ov (decode (scheduleD R o ov items) vec) items]
  exact hreq

/-- Every recorded input of a D-aware receipt list is a scheduled request carrying its coordinate. -/
def InputsAreCoordinatesD (sched : List ParityRequest) (vec : Fin sched.length → Parity) (rs : List ReceiptDX) : Prop :=
  ∀ rc ∈ rs, ∀ (req : ParityRequest) (v : Parity), rc.result.input = some (req, v) →
    ∃ j : Fin sched.length, sched[j.1]'j.2 = req ∧ v = vec j

section Operational
variable (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
  (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (items : List (DecisionContext × Nat))

/-- **Exhaustion stays explicit** in the vector fold, without any budget premise. -/
theorem vectorD_exhaustion_explicit (vec : Fin (scheduleD R o ov items).length → Parity) :
    ∀ rc ∈ (foldDXFromEmpty R o ov (decode (scheduleD R o ov items) vec) items).1, ∀ (e : LatticeHalfEdge) (s : Nat),
      rc.result.raw.outcome = .exhausted e s →
      rc.result.input = none ∧ rc.result.value = none ∧ rc.result.cache = rc.cacheBefore :=
  foldDX_exhaustion_explicit R o ov _ items CurveCache.empty

/-- **D outcomes are explicit** in the vector fold: no input, value 0, the recorded state within the budget
with its endpoint witness. -/
theorem vectorD_axis_explicit (vec : Fin (scheduleD R o ov items).length → Parity) :
    ∀ rc ∈ (foldDXFromEmpty R o ov (decode (scheduleD R o ov items) vec) items).1, ∀ (e' : LatticeHalfEdge) (w : AxisEnd),
      rc.result.raw.outcome = .foundAxis e' w →
      rc.result.input = none ∧ rc.result.value = some 0 ∧
      rc.result.cache = rc.cacheBefore.insert rc.result.raw.path 0 ∧
      ∃ n, n ≤ rc.fuel ∧ (lookupTiling R o).curveGraph.power n (normalise R o rc.ctx.start) = e' ∧
        rc.cacheBefore.lookup e' = none ∧ AxisWitness R o e' w :=
  foldDX_axis_explicit R o ov _ items CurveCache.empty

/-- **Provenance with coordinates.** Every final entry and every cache-hit value of the vector fold has a
derivation from core anchors, E, D and recorded inputs (no initial root), and every recorded input is a
scheduled request with its coordinate as the supplied label. -/
theorem vectorD_provenance (vec : Fin (scheduleD R o ov items).length → Parity) :
    (∀ p ∈ (foldDXFromEmpty R o ov (decode (scheduleD R o ov items) vec) items).2.1.entries,
      ProvDXE (foldDXFromEmpty R o ov (decode (scheduleD R o ov items) vec) items).1
        (foldDXFromEmpty R o ov (decode (scheduleD R o ov items) vec) items).1.length p.1 p.2) ∧
    (∀ (j : Nat) (rc : ReceiptDX), (foldDXFromEmpty R o ov (decode (scheduleD R o ov items) vec) items).1[j]? = some rc →
      ∀ (e' : LatticeHalfEdge) (v : Parity), rc.result.raw.outcome = .cacheHit e' v →
        ProvDXE (foldDXFromEmpty R o ov (decode (scheduleD R o ov items) vec) items).1 j e' v) ∧
    InputsAreCoordinatesD (scheduleD R o ov items) vec (foldDXFromEmpty R o ov (decode (scheduleD R o ov items) vec) items).1 :=
  ⟨(foldDXFromEmpty_prov R o ov _ items).1, (foldDXFromEmpty_prov R o ov _ items).2,
    foldDX_vector_inputs R o ov items vec⟩

/-- An input root of a derivation (a receipt at index j with a recorded input) carries a vector coordinate. -/
theorem vectorD_input_root_coordinate (vec : Fin (scheduleD R o ov items).length → Parity) (j : Nat) (rc : ReceiptDX)
    (hj : (foldDXFromEmpty R o ov (decode (scheduleD R o ov items) vec) items).1[j]? = some rc)
    (req : ParityRequest) (v : Parity) (hin : rc.result.input = some (req, v)) :
    ∃ i : Fin (scheduleD R o ov items).length, (scheduleD R o ov items)[i.1]'i.2 = req ∧ v = vec i :=
  foldDX_vector_inputs R o ov items vec rc (mem_of_getElemOpt _ _ _ hj) req v hin

/-- A D root of a derivation carries the recorded state, its endpoint witness and the label 0. -/
theorem vectorD_axis_root (vec : Fin (scheduleD R o ov items).length → Parity) (j : Nat) (rc : ReceiptDX)
    (hj : (foldDXFromEmpty R o ov (decode (scheduleD R o ov items) vec) items).1[j]? = some rc)
    (e' : LatticeHalfEdge) (w : AxisEnd) (hout : rc.result.raw.outcome = .foundAxis e' w) :
    rc.result.input = none ∧ rc.result.value = some 0 ∧
      ∃ n, n ≤ rc.fuel ∧ (lookupTiling R o).curveGraph.power n (normalise R o rc.ctx.start) = e' ∧
        AxisWitness R o e' w :=
  receiptDX_axis_root R o ov _ items CurveCache.empty j rc hj e' w hout

end Operational

section Actual
variable {R : StoredArcState} {σ₀ : SymbolField} {i : Nat}

/-- **Decision correctness of the empty-cache D-aware vector interface**: under the actual-return premises
(reflection invariance for D), valid contexts, correct oracles and vector correctness ON THE D-AWARE SCHEDULE,
every returned label gives the receiving context's decision bit through its kind's `bitOf`. -/
theorem vectorD_decisions_correct (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hi : i % 2 = 1)
    (hρ : ReflInvariant σ₀) (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (hov : VisOracleCorrect σ₀ hb i R.erase ov)
    (items : List (DecisionContext × Nat)) (hvalid : ∀ x ∈ items, ValidContext σ₀ i x.1)
    (vec : Fin (scheduleD R o ov items).length → Parity) (hvec : VecCorrect σ₀ hb i (scheduleD R o ov items) vec) :
    ∀ rc ∈ (foldDXFromEmpty R o ov (decode (scheduleD R o ov items) vec) items).1, ∀ v, rc.result.value = some v →
      decisionParity σ₀ i rc.ctx = rc.ctx.kind.bitOf v :=
  foldDXFromEmpty_decisions_correct hR hb hi hρ o ho ov hov _ items hvalid
    (answersCorrectOn_foldD_of_vec σ₀ hb i R o ov items vec hvec)

/-- **Completion** under adequate supplied budgets (established externally): every supplied context receives
a value. -/
theorem vectorD_complete (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (items : List (DecisionContext × Nat))
    (vec : Fin (scheduleD R o ov items).length → Parity)
    (hbudget : ∀ x ∈ items, ∃ L : CurvePeriod (tiling (lapIter i σ₀)) (normalise R o x.1.start), L.length ≤ x.2) :
    ∀ rc ∈ (foldDXFromEmpty R o ov (decode (scheduleD R o ov items) vec) items).1, ∃ v, rc.result.value = some v :=
  foldDX_complete hR hb o ho ov _ items CurveCache.empty hbudget

/-- Completion with correctness: every supplied context receives its correct decision bit. -/
theorem vectorD_complete_correct (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hi : i % 2 = 1)
    (hρ : ReflInvariant σ₀) (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (hov : VisOracleCorrect σ₀ hb i R.erase ov)
    (items : List (DecisionContext × Nat)) (hvalid : ∀ x ∈ items, ValidContext σ₀ i x.1)
    (vec : Fin (scheduleD R o ov items).length → Parity) (hvec : VecCorrect σ₀ hb i (scheduleD R o ov items) vec)
    (hbudget : ∀ x ∈ items, ∃ L : CurvePeriod (tiling (lapIter i σ₀)) (normalise R o x.1.start), L.length ≤ x.2) :
    ∀ rc ∈ (foldDXFromEmpty R o ov (decode (scheduleD R o ov items) vec) items).1, ∃ v, rc.result.value = some v ∧
      decisionParity σ₀ i rc.ctx = rc.ctx.kind.bitOf v :=
  foldDX_complete_correct hR hb hi hρ o ho ov hov _ items CurveCache.empty hvalid
    (answersCorrectOn_foldD_of_vec σ₀ hb i R o ov items vec hvec)
    (CurveCache.empty_sound σ₀ hb i) CurveCache.empty_keysEntry hbudget

/-- Every derived label of the vector fold is the actual crossing parity of its key. -/
theorem vectorD_prov_history (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hi : i % 2 = 1)
    (hρ : ReflInvariant σ₀) (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (hov : VisOracleCorrect σ₀ hb i R.erase ov)
    (items : List (DecisionContext × Nat)) (hvalid : ∀ x ∈ items, ValidContext σ₀ i x.1)
    (vec : Fin (scheduleD R o ov items).length → Parity) (hvec : VecCorrect σ₀ hb i (scheduleD R o ov items) vec)
    {b : Nat} {k : LatticeHalfEdge} {v : Parity}
    (h : ProvDX CurveCache.empty (foldDXFromEmpty R o ov (decode (scheduleD R o ov items) vec) items).1 b k v) :
    historyParity σ₀ hb i k = v :=
  provDX_history hR hb hi hρ o ho ov hov _ items CurveCache.empty hvalid
    (answersCorrectOn_foldD_of_vec σ₀ hb i R o ov items vec hvec)
    (CurveCache.empty_sound σ₀ hb i) CurveCache.empty_keysEntry h

/-- **D's label and decision bit need no vector correctness**: a D-resolved context's starting other arc has
actual parity 0 and decision bit `bitOf 0`, from the axis theorem alone. -/
theorem vectorD_axis_history (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hρ : ReflInvariant σ₀)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (items : List (DecisionContext × Nat))
    (hvalid : ∀ x ∈ items, ValidContext σ₀ i x.1) (vec : Fin (scheduleD R o ov items).length → Parity) :
    ∀ rc ∈ (foldDXFromEmpty R o ov (decode (scheduleD R o ov items) vec) items).1, ∀ (e' : LatticeHalfEdge) (w : AxisEnd),
      rc.result.raw.outcome = .foundAxis e' w →
      historyParity σ₀ hb i rc.ctx.start = 0 ∧ rc.result.value = some 0 :=
  foldDX_axis_history hR hb hρ o ho ov _ items CurveCache.empty hvalid

theorem vectorD_axis_decision (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hi : i % 2 = 1)
    (hρ : ReflInvariant σ₀) (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (items : List (DecisionContext × Nat))
    (hvalid : ∀ x ∈ items, ValidContext σ₀ i x.1) (vec : Fin (scheduleD R o ov items).length → Parity) :
    ∀ rc ∈ (foldDXFromEmpty R o ov (decode (scheduleD R o ov items) vec) items).1, ∀ (e' : LatticeHalfEdge) (w : AxisEnd),
      rc.result.raw.outcome = .foundAxis e' w →
      rc.result.value = some 0 ∧ decisionParity σ₀ i rc.ctx = rc.ctx.kind.bitOf 0 :=
  foldDX_axis_decision hR hb hi hρ o ho ov _ items CurveCache.empty hvalid

/-- **The request population of the vector fold lies off the mirror line** (actual geometry only). -/
theorem vectorD_requests_not_meetsLine (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (items : List (DecisionContext × Nat))
    (vec : Fin (scheduleD R o ov items).length → Parity) :
    ∀ rc ∈ (foldDXFromEmpty R o ov (decode (scheduleD R o ov items) vec) items).1,
      ∀ (req : ParityRequest) (v : Parity), rc.result.input = some (req, v) →
        ¬ MeetsLine (tiling (lapIter i σ₀)) rc.ctx.start ∧ ¬ MeetsLine (tiling (lapIter i σ₀)) req.entry :=
  foldDX_requests_not_meetsLine hR hb o ho ov _ items CurveCache.empty

/-- Under adequate budgets, a context whose component meets the line emits no request in the vector fold. -/
theorem vectorD_meetsLine_no_request (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (items : List (DecisionContext × Nat))
    (vec : Fin (scheduleD R o ov items).length → Parity)
    (hbudget : ∀ x ∈ items, ∃ L : CurvePeriod (tiling (lapIter i σ₀)) (normalise R o x.1.start), L.length ≤ x.2) :
    ∀ rc ∈ (foldDXFromEmpty R o ov (decode (scheduleD R o ov items) vec) items).1,
      MeetsLine (tiling (lapIter i σ₀)) rc.ctx.start → rc.result.input = none ∧ ∃ v, rc.result.value = some v :=
  foldDX_meetsLine_no_request_of_budget hR hb o ho ov _ items CurveCache.empty hbudget

end Actual

/-- **Determinism combined with soundness for two vectors.** Two actual returns realising the same record, the
same supplied contexts valid in both, both oracle pairs correct for their own return, two vectors each correct
for its own D-aware schedule, and agreement of the second oracle pair and reconstructed answers on the first
execution's complete recorded footprint: the executions are identical and every resolved decision is the same
correct bit in both. -/
theorem vectorD_decisions_ext {R : StoredArcState} {σ₀ σ₀' : SymbolField} {i i' : Nat}
    (hR : RealisesArcs R σ₀ i) (hR' : RealisesArcs R σ₀' i') (hb : BlockAligned σ₀) (hb' : BlockAligned σ₀')
    (hi : i % 2 = 1) (hi' : i' % 2 = 1) (hρ : ReflInvariant σ₀) (hρ' : ReflInvariant σ₀')
    (o o' : {c : Cell // ¬ R.Material c} → Rotor)
    (ho : RotorOracleCorrect σ₀ hb i R o) (ho' : RotorOracleCorrect σ₀' hb' i' R o')
    (ov ov' : {u : Cell // ¬ R.erase.NDom u} → Bool) (hov : VisOracleCorrect σ₀ hb i R.erase ov)
    (hov' : VisOracleCorrect σ₀' hb' i' R.erase ov') (items : List (DecisionContext × Nat))
    (hvalid : ∀ x ∈ items, ValidContext σ₀ i x.1) (hvalid' : ∀ x ∈ items, ValidContext σ₀' i' x.1)
    (vec : Fin (scheduleD R o ov items).length → Parity) (vec' : Fin (scheduleD R o' ov' items).length → Parity)
    (hvec : VecCorrect σ₀ hb i (scheduleD R o ov items) vec) (hvec' : VecCorrect σ₀' hb' i' (scheduleD R o' ov' items) vec')
    (hagree : ∀ ev ∈ (foldDX R o ov (decode (scheduleD R o ov items) vec) items CurveCache.empty).2.2,
      ev.AgreesWith R o' ov' (decode (scheduleD R o' ov' items) vec')) :
    foldDX R o' ov' (decode (scheduleD R o' ov' items) vec') items CurveCache.empty =
      foldDX R o ov (decode (scheduleD R o ov items) vec) items CurveCache.empty ∧
    ∀ rc ∈ (foldDX R o ov (decode (scheduleD R o ov items) vec) items CurveCache.empty).1, ∀ v, rc.result.value = some v →
      decisionParity σ₀ i rc.ctx = rc.ctx.kind.bitOf v ∧ decisionParity σ₀' i' rc.ctx = rc.ctx.kind.bitOf v :=
  foldDX_decisions_ext hR hR' hb hb' hi hi' hρ hρ' o o' ho ho' ov ov' hov hov' _ _ items CurveCache.empty hvalid hvalid'
    (answersCorrectOn_foldD_of_vec σ₀ hb i R o ov items vec hvec)
    (answersCorrectOn_foldD_of_vec σ₀' hb' i' R o' ov' items vec' hvec')
    (CurveCache.empty_sound σ₀ hb i) (CurveCache.empty_sound σ₀' hb' i') CurveCache.empty_keysEntry hagree

end TurmiteLean.Parity
