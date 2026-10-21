import TurmiteLean.Parity.RequestSchedule

/-!
# The empty-cache vector interface: conditional actual-history correctness recovered

`VecCorrect σ₀ hb i sched vec` is the semantic premise on a finite answer vector, stated separately from every
operational definition: each coordinate equals the actual crossing parity of its scheduled request's entry
at the fixed return T_i. `answersCorrectOn_of_vec` derives the existing answer-correctness premise for the
reconstructed answer function on the schedule from this finite condition — through the first schedule
position of each request, so no injectivity is needed for this direction. From it and the completed
soundness proofs: decision correctness for the empty-cache vector interface (`vector_decisions_correct`),
completion under adequate supplied budgets (`vector_complete`, `vector_complete_correct`), unchanged explicit
exhaustion behaviour without that budget premise (`vector_exhaustion_explicit`), provenance identifying every
supplied label with its recorded vector coordinate (`vector_provenance`, `vector_input_root_coordinate`), and
determinism combined with soundness across two actual returns with two correct vectors
(`vector_decisions_ext`). Nothing encodes correct decisions in the vector or the schedule: the vector is a
free finite input, the schedule a function of the permitted operational inputs, and correctness a premise.
The odd block-aligned return, the realising record, the correct restricted oracles and the valid supplied
contexts remain explicit semantic premises.
-/

namespace TurmiteLean.Parity
open Classical

/-- **Vector correctness** (a semantic premise): each coordinate is the actual crossing parity of its scheduled
request's entry at the fixed return. -/
def VecCorrect (σ₀ : SymbolField) (hb : BlockAligned σ₀) (i : Nat) (sched : List ParityRequest)
    (vec : Fin sched.length → Parity) : Prop :=
  ∀ j : Fin sched.length, historyParity σ₀ hb i (sched[j.1]'j.2).entry = vec j

/-- The existing answer-correctness premise on the schedule follows from vector correctness. -/
theorem answersCorrectOn_of_vec (σ₀ : SymbolField) (hb : BlockAligned σ₀) (i : Nat) (sched : List ParityRequest)
    (vec : Fin sched.length → Parity) (hvec : VecCorrect σ₀ hb i sched vec) :
    AnswersCorrectOn σ₀ hb i (decode sched vec) sched := by
  intro req hreq
  obtain ⟨j, hj⟩ := indexOfOpt_of_mem sched req hreq
  obtain ⟨hlt, hget⟩ := indexOfOpt_some sched req j hj
  show historyParity σ₀ hb i req.entry = decode sched vec req
  rw [decode_of_index sched vec req j hj hlt, ← hget]
  exact hvec ⟨j, hlt⟩

/-- The same premise in the form the fold theorems take (the fold from the empty cache). -/
theorem answersCorrectOn_fold_of_vec (σ₀ : SymbolField) (hb : BlockAligned σ₀) (i : Nat) (R : StoredArcState)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ov : {u : Cell // ¬ R.erase.NDom u} → Bool)
    (items : List (DecisionContext × Nat)) (vec : Fin (schedule R o ov items).length → Parity)
    (hvec : VecCorrect σ₀ hb i (schedule R o ov items) vec) :
    AnswersCorrectOn σ₀ hb i (decode (schedule R o ov items) vec)
      (ReceiptX.requests (foldX R o ov (decode (schedule R o ov items) vec) items CurveCache.empty).1) := by
  intro req hreq
  apply answersCorrectOn_of_vec σ₀ hb i _ vec hvec req
  rw [← schedule_eq R o ov (decode (schedule R o ov items) vec) items]
  exact hreq

/-- Every recorded input of a receipt list is a scheduled request carrying its coordinate. -/
def InputsAreCoordinates (sched : List ParityRequest) (vec : Fin sched.length → Parity) (rs : List ReceiptX) : Prop :=
  ∀ rc ∈ rs, ∀ (req : ParityRequest) (v : Parity), rc.result.input = some (req, v) →
    ∃ j : Fin sched.length, sched[j.1]'j.2 = req ∧ v = vec j

section Operational
variable (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
  (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (items : List (DecisionContext × Nat))

/-- **Exhaustion stays explicit** in the vector fold, without any budget premise. -/
theorem vector_exhaustion_explicit (vec : Fin (schedule R o ov items).length → Parity) :
    ∀ rc ∈ (foldXFromEmpty R o ov (decode (schedule R o ov items) vec) items).1, ∀ (e : LatticeHalfEdge) (s : Nat),
      rc.result.raw.outcome = .exhausted e s →
      rc.result.input = none ∧ rc.result.value = none ∧ rc.result.cache = rc.cacheBefore :=
  foldX_exhaustion_explicit R o ov _ items CurveCache.empty

/-- **Provenance with coordinates.** Every final entry and every cache-hit value of the vector fold has a
derivation from core anchors, E and recorded inputs (no initial root), and every recorded input is a
scheduled request with its coordinate as the supplied label. -/
theorem vector_provenance (vec : Fin (schedule R o ov items).length → Parity) :
    (∀ p ∈ (foldXFromEmpty R o ov (decode (schedule R o ov items) vec) items).2.1.entries,
      ProvXE (foldXFromEmpty R o ov (decode (schedule R o ov items) vec) items).1
        (foldXFromEmpty R o ov (decode (schedule R o ov items) vec) items).1.length p.1 p.2) ∧
    (∀ (j : Nat) (rc : ReceiptX), (foldXFromEmpty R o ov (decode (schedule R o ov items) vec) items).1[j]? = some rc →
      ∀ (e' : LatticeHalfEdge) (v : Parity), rc.result.raw.outcome = .cacheHit e' v →
        ProvXE (foldXFromEmpty R o ov (decode (schedule R o ov items) vec) items).1 j e' v) ∧
    InputsAreCoordinates (schedule R o ov items) vec (foldXFromEmpty R o ov (decode (schedule R o ov items) vec) items).1 :=
  ⟨(foldXFromEmpty_prov R o ov _ items).1, (foldXFromEmpty_prov R o ov _ items).2,
    foldX_vector_inputs R o ov items vec⟩

/-- An input root of a derivation (a receipt at index j with a recorded input) carries a vector coordinate. -/
theorem vector_input_root_coordinate (vec : Fin (schedule R o ov items).length → Parity) (j : Nat) (rc : ReceiptX)
    (hj : (foldXFromEmpty R o ov (decode (schedule R o ov items) vec) items).1[j]? = some rc)
    (req : ParityRequest) (v : Parity) (hin : rc.result.input = some (req, v)) :
    ∃ i : Fin (schedule R o ov items).length, (schedule R o ov items)[i.1]'i.2 = req ∧ v = vec i :=
  foldX_vector_inputs R o ov items vec rc (mem_of_getElemOpt _ _ _ hj) req v hin

end Operational

section Actual
variable {R : StoredArcState} {σ₀ : SymbolField} {i : Nat}

/-- **Decision correctness of the empty-cache vector interface**: under the actual-return premises, valid
contexts, correct oracles and vector correctness, every returned label gives the receiving context's decision
bit through its kind's `bitOf`. -/
theorem vector_decisions_correct (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hi : i % 2 = 1)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (hov : VisOracleCorrect σ₀ hb i R.erase ov)
    (items : List (DecisionContext × Nat)) (hvalid : ∀ x ∈ items, ValidContext σ₀ i x.1)
    (vec : Fin (schedule R o ov items).length → Parity) (hvec : VecCorrect σ₀ hb i (schedule R o ov items) vec) :
    ∀ rc ∈ (foldXFromEmpty R o ov (decode (schedule R o ov items) vec) items).1, ∀ v, rc.result.value = some v →
      decisionParity σ₀ i rc.ctx = rc.ctx.kind.bitOf v :=
  foldXFromEmpty_decisions_correct hR hb hi o ho ov hov _ items hvalid
    (answersCorrectOn_fold_of_vec σ₀ hb i R o ov items vec hvec)

/-- **Completion** under adequate supplied budgets (established externally): every supplied context receives
a value. -/
theorem vector_complete (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (items : List (DecisionContext × Nat))
    (vec : Fin (schedule R o ov items).length → Parity)
    (hbudget : ∀ x ∈ items, ∃ L : CurvePeriod (tiling (lapIter i σ₀)) (normalise R o x.1.start), L.length ≤ x.2) :
    ∀ rc ∈ (foldXFromEmpty R o ov (decode (schedule R o ov items) vec) items).1, ∃ v, rc.result.value = some v :=
  foldX_complete hR hb o ho ov _ items CurveCache.empty hbudget

/-- Completion with correctness: every supplied context receives its correct decision bit. -/
theorem vector_complete_correct (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hi : i % 2 = 1)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (hov : VisOracleCorrect σ₀ hb i R.erase ov)
    (items : List (DecisionContext × Nat)) (hvalid : ∀ x ∈ items, ValidContext σ₀ i x.1)
    (vec : Fin (schedule R o ov items).length → Parity) (hvec : VecCorrect σ₀ hb i (schedule R o ov items) vec)
    (hbudget : ∀ x ∈ items, ∃ L : CurvePeriod (tiling (lapIter i σ₀)) (normalise R o x.1.start), L.length ≤ x.2) :
    ∀ rc ∈ (foldXFromEmpty R o ov (decode (schedule R o ov items) vec) items).1, ∃ v, rc.result.value = some v ∧
      decisionParity σ₀ i rc.ctx = rc.ctx.kind.bitOf v :=
  foldX_complete_correct hR hb hi o ho ov hov _ items CurveCache.empty hvalid
    (answersCorrectOn_fold_of_vec σ₀ hb i R o ov items vec hvec)
    (CurveCache.empty_sound σ₀ hb i) CurveCache.empty_keysEntry hbudget

/-- Every derived label of the vector fold is the actual crossing parity of its key. -/
theorem vector_prov_history (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hi : i % 2 = 1)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (hov : VisOracleCorrect σ₀ hb i R.erase ov)
    (items : List (DecisionContext × Nat)) (hvalid : ∀ x ∈ items, ValidContext σ₀ i x.1)
    (vec : Fin (schedule R o ov items).length → Parity) (hvec : VecCorrect σ₀ hb i (schedule R o ov items) vec)
    {b : Nat} {k : LatticeHalfEdge} {v : Parity}
    (h : ProvX CurveCache.empty (foldXFromEmpty R o ov (decode (schedule R o ov items) vec) items).1 b k v) :
    historyParity σ₀ hb i k = v :=
  provX_history hR hb hi o ho ov hov _ items CurveCache.empty hvalid
    (answersCorrectOn_fold_of_vec σ₀ hb i R o ov items vec hvec)
    (CurveCache.empty_sound σ₀ hb i) CurveCache.empty_keysEntry h

end Actual

/-- **Determinism combined with soundness for two vectors.** Two actual returns realising the same record, the
same supplied contexts valid in both, both oracle pairs correct for their own return, two vectors each correct
for its own return, and agreement of the second oracle pair and reconstructed answers on the first execution's
complete recorded footprint: the executions are identical and every resolved decision is the same correct bit
in both. -/
theorem vector_decisions_ext {R : StoredArcState} {σ₀ σ₀' : SymbolField} {i i' : Nat}
    (hR : RealisesArcs R σ₀ i) (hR' : RealisesArcs R σ₀' i') (hb : BlockAligned σ₀) (hb' : BlockAligned σ₀')
    (hi : i % 2 = 1) (hi' : i' % 2 = 1) (o o' : {c : Cell // ¬ R.Material c} → Rotor)
    (ho : RotorOracleCorrect σ₀ hb i R o) (ho' : RotorOracleCorrect σ₀' hb' i' R o')
    (ov ov' : {u : Cell // ¬ R.erase.NDom u} → Bool) (hov : VisOracleCorrect σ₀ hb i R.erase ov)
    (hov' : VisOracleCorrect σ₀' hb' i' R.erase ov') (items : List (DecisionContext × Nat))
    (hvalid : ∀ x ∈ items, ValidContext σ₀ i x.1) (hvalid' : ∀ x ∈ items, ValidContext σ₀' i' x.1)
    (vec : Fin (schedule R o ov items).length → Parity) (vec' : Fin (schedule R o' ov' items).length → Parity)
    (hvec : VecCorrect σ₀ hb i (schedule R o ov items) vec) (hvec' : VecCorrect σ₀' hb' i' (schedule R o' ov' items) vec')
    (hagree : ∀ ev ∈ (foldX R o ov (decode (schedule R o ov items) vec) items CurveCache.empty).2.2,
      ev.AgreesWith R o' ov' (decode (schedule R o' ov' items) vec')) :
    foldX R o' ov' (decode (schedule R o' ov' items) vec') items CurveCache.empty =
      foldX R o ov (decode (schedule R o ov items) vec) items CurveCache.empty ∧
    ∀ rc ∈ (foldX R o ov (decode (schedule R o ov items) vec) items CurveCache.empty).1, ∀ v, rc.result.value = some v →
      decisionParity σ₀ i rc.ctx = rc.ctx.kind.bitOf v ∧ decisionParity σ₀' i' rc.ctx = rc.ctx.kind.bitOf v :=
  foldX_decisions_ext hR hR' hb hb' hi hi' o o' ho ho' ov ov' hov hov' _ _ items CurveCache.empty hvalid hvalid'
    (answersCorrectOn_fold_of_vec σ₀ hb i R o ov items vec hvec)
    (answersCorrectOn_fold_of_vec σ₀' hb' i' R o' ov' items vec' hvec')
    (CurveCache.empty_sound σ₀ hb i) (CurveCache.empty_sound σ₀' hb' i') CurveCache.empty_keysEntry hagree

end TurmiteLean.Parity
