import TurmiteLean.Parity.ContactParity
import TurmiteLean.Parity.SemanticState

/-!
# Last contact IV: the last-contact certificate of an emitted request

**From an emitted request, nothing assumed beside it.** For an actually emitted request — a recorded input
`hin : (traceDX R o ov a ctx c fuel).input = some (req, v)` — the geometric certificate of the request's component
comes from the reviewed `traceDX_input_certificate`, and the visitedness of its cells at T_i from the reviewed
`traceDX_input_visited`, which needs a correct visitedness oracle (`hov`); that visitedness is what gives a prior
contact. Hence (`traceDX_input_lastContact`): the request's component has a last contact j, with a contact witness,
and the actual crossing parity of `req.entry` at T_i, and at T_{i+1}, T_{i+2}, T_{i+3} through the certificate, is
the historical value `contactValue σ₀ j w s`. `traceDX_input_lastContact_unique`: the index is unique and every
contact witness at it gives that value. `traceDX_input_start_lastContact`: the context's start lies on the same
component (`traceDX_input_closure`), with the same last contact and value. No adequate-budget or fuel hypothesis is
added: the emitted request is the premise.

**The raw label, not a supplied answer.** These theorems identify the ACTUAL raw curve label
`historyParity σ₀ hb i req.entry`. The recorded value `v` (which is `a req` for the supplied answer function) need
not equal it: equating `v` with the historical value is exactly the reviewed answer-correctness premise
(`answerCorrect_iff_contactValue`, `traceDX_input_answer_correct_iff`). Likewise an answer function, a full vector or
a compressed vector is equated with the historical values only under the reviewed `AnswersCorrectOn`, `VecCorrect`
or schedule-scoped `CompCorrect` premise (`scheduleD_answersCorrectOn_value`, `scheduleD_vecCorrect_value`,
`compCorrect_value`).

**Schedule and compressed representatives.** `scheduleD_request_lastContact` through the reviewed provenance
`scheduleD_request_origin` (with `dummyAnswer`) and `receiptDX_exec`; `compressed_representative_lastContact` at the
representative position `repFin sched k` of every coordinate k, a schedule member by `List.getElem_mem`.

**Decision parity** (`traceDX_input_decisionParity`, the one theorem with `hi : i % 2 = 1` and
`hv : ValidContext σ₀ i ctx`, besides its blank specialisations): through the reviewed `ValidContext.decisionParity_eq`,
`decisionParity σ₀ i ctx = ctx.kind.bitOf (contactValue σ₀ j w s)` — the kind's bit applied exactly once.

**The blank start.** `blank_traceDX_input_lastContact`, `blank_traceDX_input_decisionParity`,
`blank_scheduleD_request_lastContact`, `blank_compressed_representative_lastContact`: the general statements at
σ₀ := `blank`, hb := `blank_blockAligned`. `blank_semantic_request_lastContact` and
`blank_semantic_request_decisionParity`: with the semantic record `observeArcs blank i` and the actual oracles
`actualRotorOracle` and `actualVisOracle` (correct by `observeArcs_realises`, `actualRotorOracle_correct`,
`actualVisOracle_correct`), the emitted request is the only hypothesis (with the validity and the oddness of i for
the decision form). They restrict any request so emitted; they do not assert that one is emitted.

**Unchanged execution.** An additive proof layer: no oracle question, transcript, cache operation, packet field or
operational evaluator is added (the one value function of the layer, `contactValue`, is a noncomputable
abbreviation of the historical expression, not an evaluator of the execution); the reviewed determinism and
footprint results apply unchanged (`traceDX_det`, `foldDX_det`, `scheduleD_det`, `compressedFold_footprint_det`,
`traceDX_events_lawful`, `foldDX_lawful`).

**A historical certificate.** The index j and the predicates inside `contactValue σ₀ j w s` concern the earlier
actual state T_j. Nothing here claims that they are recoverable from the stored state S_i, the present rotor oracle
or the present visitedness oracle, that requests exist on the blank trajectory, that they are necessary, or that
the residual is eliminated.
-/

namespace TurmiteLean.Parity

/-! ## An emitted request -/

section Requests
variable {R : StoredArcState} {σ₀ : SymbolField} {i : Nat}

/-- **The last-contact certificate of an emitted request.** From the recorded input alone (with the geometric
hypotheses and a correct visitedness oracle `hov`, which yields the visitedness at T_i of the component's cells and
hence a prior contact): the request's component has a last contact j with a witness ⟨w, s⟩ on Γ_j, and the actual
crossing parity of `req.entry` at T_i and at the returns i + k, k ≤ 3 (through `traceDX_input_certificate`), is the
historical value `contactValue σ₀ j w s`. The actual raw label, not the recorded value `v`. -/
theorem traceDX_input_lastContact (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (hov : VisOracleCorrect σ₀ hb i R.erase ov)
    (a : ParityRequest → Parity) (ctx : DecisionContext) (c : CurveCache) (fuel : Nat) (req : ParityRequest)
    (v : Parity) (hin : (traceDX R o ov a ctx c fuel).input = some (req, v)) :
    ∃ (j : Nat) (w : Cell) (s : Side), LastContact σ₀ i req.entry j ∧
      (tiling (lapIter i σ₀)).CurveConnected req.entry ⟨w, s⟩ ∧ GammaCells σ₀ j w ∧
      historyParity σ₀ hb i req.entry = contactValue σ₀ j w s ∧
      ∀ k, k ≤ 3 → historyParity σ₀ hb (i + k) req.entry = contactValue σ₀ j w s := by
  have hC := (traceDX_input_certificate hR hb o ho ov a ctx c fuel req v hin).2
  have hv := (traceDX_input_visited hR hb o ho ov hov a ctx c fuel req v hin req.entry.cell req.entry.side
    (.refl _)).2
  obtain ⟨j, w, s, hj, hw, hg, hval⟩ :=
    exists_lastContact_value σ₀ hb i req.entry ⟨req.entry.cell, req.entry.side, .refl _, hv⟩
  exact ⟨j, w, s, hj, hw, hg, hval, hC.lastContact_historyParity_later hb hj w s hw hg⟩

/-- **Uniqueness and independence for an emitted request**: the last contact of the request's component is unique,
and every contact witness at it gives the actual crossing parity of `req.entry` at T_i. -/
theorem traceDX_input_lastContact_unique (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (hov : VisOracleCorrect σ₀ hb i R.erase ov)
    (a : ParityRequest → Parity) (ctx : DecisionContext) (c : CurveCache) (fuel : Nat) (req : ParityRequest)
    (v : Parity) (hin : (traceDX R o ov a ctx c fuel).input = some (req, v)) :
    ∃ j, LastContact σ₀ i req.entry j ∧ (∀ j', LastContact σ₀ i req.entry j' → j' = j) ∧
      ∀ (w : Cell) (s : Side), (tiling (lapIter i σ₀)).CurveConnected req.entry ⟨w, s⟩ → GammaCells σ₀ j w →
        historyParity σ₀ hb i req.entry = contactValue σ₀ j w s := by
  obtain ⟨j, _, _, hj, _⟩ := traceDX_input_lastContact hR hb o ho ov hov a ctx c fuel req v hin
  exact ⟨j, hj, fun _ hj' => lastContact_unique hj' hj,
    fun w s hw hg => lastContact_historyParity σ₀ hb i req.entry j hj w s hw hg⟩

/-- **The context's start**: it lies on the request's component (`traceDX_input_closure`), so it has the same last
contact, and its actual crossing parity at T_i and at the returns i + k, k ≤ 3 (through the certificate of the
start, `traceDX_input_certificate`), is the same historical value. -/
theorem traceDX_input_start_lastContact (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (hov : VisOracleCorrect σ₀ hb i R.erase ov)
    (a : ParityRequest → Parity) (ctx : DecisionContext) (c : CurveCache) (fuel : Nat) (req : ParityRequest)
    (v : Parity) (hin : (traceDX R o ov a ctx c fuel).input = some (req, v)) :
    ∃ (j : Nat) (w : Cell) (s : Side), LastContact σ₀ i ctx.start j ∧ LastContact σ₀ i req.entry j ∧
      (tiling (lapIter i σ₀)).CurveConnected ctx.start ⟨w, s⟩ ∧ GammaCells σ₀ j w ∧
      historyParity σ₀ hb i ctx.start = contactValue σ₀ j w s ∧
      ∀ k, k ≤ 3 → historyParity σ₀ hb (i + k) ctx.start = contactValue σ₀ j w s := by
  obtain ⟨_, _, _, _, hse, _⟩ := traceDX_input_closure hR hb o ho ov a ctx c fuel req v hin
  have hC := (traceDX_input_certificate hR hb o ho ov a ctx c fuel req v hin).1
  obtain ⟨j, w, s, hj, hw, hg, _⟩ := traceDX_input_lastContact hR hb o ho ov hov a ctx c fuel req v hin
  have hj' : LastContact σ₀ i ctx.start j := (lastContact_iff_of_connected hse j).mpr hj
  have hw' : (tiling (lapIter i σ₀)).CurveConnected ctx.start ⟨w, s⟩ :=
    (tiling (lapIter i σ₀)).curveGraph.connected_trans hse hw
  exact ⟨j, w, s, hj', hj, hw', hg, lastContact_historyParity σ₀ hb i ctx.start j hj' w s hw' hg,
    hC.lastContact_historyParity_later hb hj' w s hw' hg⟩

/-! ## Supplied answers and vectors -/

/-- **Answer correctness is equality with the historical value**: for a last contact of the request's component and
a contact witness, the reviewed `AnswerCorrect σ₀ hb i req v` holds exactly when `v = contactValue σ₀ j w s`. An
arbitrary supplied `v` need not satisfy it; no request, oracle or record is assumed here. -/
theorem answerCorrect_iff_contactValue {σ₀ : SymbolField} (hb : BlockAligned σ₀) {i : Nat} (req : ParityRequest)
    (v : Parity) (j : Nat) (hj : LastContact σ₀ i req.entry j) (w : Cell) (s : Side)
    (hw : (tiling (lapIter i σ₀)).CurveConnected req.entry ⟨w, s⟩) (hg : GammaCells σ₀ j w) :
    AnswerCorrect σ₀ hb i req v ↔ v = contactValue σ₀ j w s := by
  have h := lastContact_historyParity σ₀ hb i req.entry j hj w s hw hg
  show historyParity σ₀ hb i req.entry = v ↔ v = contactValue σ₀ j w s
  rw [h]
  exact ⟨Eq.symm, Eq.symm⟩

/-- **The recorded value of an emitted request, for the obtained witness**: `v = a req` (`traceDX_input_closure`),
and `v` is answer-correct exactly when it equals the historical value. The recorded value itself is whatever the
supplied answer function returned; it need not be correct. -/
theorem traceDX_input_answer_correct_iff (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (hov : VisOracleCorrect σ₀ hb i R.erase ov)
    (a : ParityRequest → Parity) (ctx : DecisionContext) (c : CurveCache) (fuel : Nat) (req : ParityRequest)
    (v : Parity) (hin : (traceDX R o ov a ctx c fuel).input = some (req, v)) :
    ∃ (j : Nat) (w : Cell) (s : Side), LastContact σ₀ i req.entry j ∧
      (tiling (lapIter i σ₀)).CurveConnected req.entry ⟨w, s⟩ ∧ GammaCells σ₀ j w ∧ v = a req ∧
      (AnswerCorrect σ₀ hb i req v ↔ v = contactValue σ₀ j w s) := by
  obtain ⟨_, _, _, hva, _⟩ := traceDX_input_closure hR hb o ho ov a ctx c fuel req v hin
  obtain ⟨j, w, s, hj, hw, hg, _⟩ := traceDX_input_lastContact hR hb o ho ov hov a ctx c fuel req v hin
  exact ⟨j, w, s, hj, hw, hg, hva, answerCorrect_iff_contactValue hb req v j hj w s hw hg⟩

/-! ## The schedule and the compressed representatives -/

/-- **Every scheduled request** has the last-contact certificate: the reviewed `scheduleD_request_origin` (with
`dummyAnswer`) gives its originating receipt with recorded input `(req, v)`, and the reviewed `receiptDX_exec`
identifies that receipt's result with the execution `traceDX` at its actual incoming cache `rc.cacheBefore`. -/
theorem scheduleD_request_lastContact (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (hov : VisOracleCorrect σ₀ hb i R.erase ov)
    (items : List (DecisionContext × Nat)) (req : ParityRequest) (hreq : req ∈ scheduleD R o ov items) :
    ∃ (j : Nat) (w : Cell) (s : Side), LastContact σ₀ i req.entry j ∧
      (tiling (lapIter i σ₀)).CurveConnected req.entry ⟨w, s⟩ ∧ GammaCells σ₀ j w ∧
      historyParity σ₀ hb i req.entry = contactValue σ₀ j w s ∧
      ∀ k, k ≤ 3 → historyParity σ₀ hb (i + k) req.entry = contactValue σ₀ j w s := by
  obtain ⟨rc, hrc, v, hin, _⟩ := scheduleD_request_origin hR hb o ho ov items dummyAnswer req hreq
  rw [receiptDX_exec R o ov dummyAnswer items CurveCache.empty rc hrc] at hin
  exact traceDX_input_lastContact hR hb o ho ov hov dummyAnswer rc.ctx rc.cacheBefore rc.fuel req v hin

/-- **An answer function correct on the schedule** (the reviewed `AnswersCorrectOn`) returns the historical value at
every scheduled request. Without that premise nothing is said about `a req`. -/
theorem scheduleD_answersCorrectOn_value (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (hov : VisOracleCorrect σ₀ hb i R.erase ov)
    (items : List (DecisionContext × Nat)) (a : ParityRequest → Parity)
    (ha : AnswersCorrectOn σ₀ hb i a (scheduleD R o ov items)) (req : ParityRequest)
    (hreq : req ∈ scheduleD R o ov items) :
    ∃ (j : Nat) (w : Cell) (s : Side), LastContact σ₀ i req.entry j ∧
      (tiling (lapIter i σ₀)).CurveConnected req.entry ⟨w, s⟩ ∧ GammaCells σ₀ j w ∧
      a req = contactValue σ₀ j w s := by
  obtain ⟨j, w, s, hj, hw, hg, hval, _⟩ := scheduleD_request_lastContact hR hb o ho ov hov items req hreq
  have h1 : historyParity σ₀ hb i req.entry = a req := ha req hreq
  exact ⟨j, w, s, hj, hw, hg, h1.symm.trans hval⟩

/-- **A full vector correct on the schedule** (the reviewed `VecCorrect`) has the historical value of its request at
every position. Without that premise nothing is said about a vector entry. -/
theorem scheduleD_vecCorrect_value (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (hov : VisOracleCorrect σ₀ hb i R.erase ov)
    (items : List (DecisionContext × Nat)) (vec : Fin (scheduleD R o ov items).length → Parity)
    (hvec : VecCorrect σ₀ hb i (scheduleD R o ov items) vec) (a : Fin (scheduleD R o ov items).length) :
    ∃ (j : Nat) (w : Cell) (s : Side), LastContact σ₀ i ((scheduleD R o ov items)[a.1]'a.2).entry j ∧
      (tiling (lapIter i σ₀)).CurveConnected ((scheduleD R o ov items)[a.1]'a.2).entry ⟨w, s⟩ ∧
      GammaCells σ₀ j w ∧ vec a = contactValue σ₀ j w s := by
  obtain ⟨j, w, s, hj, hw, hg, hval, _⟩ :=
    scheduleD_request_lastContact hR hb o ho ov hov items _ (List.getElem_mem a.2)
  have h1 : historyParity σ₀ hb i ((scheduleD R o ov items)[a.1]'a.2).entry = vec a := hvec a
  exact ⟨j, w, s, hj, hw, hg, h1.symm.trans hval⟩

/-- **The request at the representative position of every compressed coordinate** has the last-contact certificate
(it is a schedule member, `List.getElem_mem`). Positions, representatives and coordinates stay distinct. -/
theorem compressed_representative_lastContact (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (hov : VisOracleCorrect σ₀ hb i R.erase ov)
    (items : List (DecisionContext × Nat)) (k : Fin (cdim (scheduleD R o ov items))) :
    ∃ (j : Nat) (w : Cell) (s : Side),
      LastContact σ₀ i ((scheduleD R o ov items)[(repFin (scheduleD R o ov items) k).1]'
        (repFin (scheduleD R o ov items) k).2).entry j ∧
      (tiling (lapIter i σ₀)).CurveConnected ((scheduleD R o ov items)[(repFin (scheduleD R o ov items) k).1]'
        (repFin (scheduleD R o ov items) k).2).entry ⟨w, s⟩ ∧ GammaCells σ₀ j w ∧
      historyParity σ₀ hb i ((scheduleD R o ov items)[(repFin (scheduleD R o ov items) k).1]'
        (repFin (scheduleD R o ov items) k).2).entry = contactValue σ₀ j w s ∧
      ∀ n, n ≤ 3 → historyParity σ₀ hb (i + n) ((scheduleD R o ov items)[(repFin (scheduleD R o ov items) k).1]'
        (repFin (scheduleD R o ov items) k).2).entry = contactValue σ₀ j w s :=
  scheduleD_request_lastContact hR hb o ho ov hov items _ (List.getElem_mem (repFin (scheduleD R o ov items) k).2)

/-- **A compressed vector correct on the schedule** (the reviewed, schedule-scoped `CompCorrect`) has, at every
coordinate k, the historical value of the request at the representative position `repFin sched k`. Without that
premise nothing is said about a coordinate's value. -/
theorem compCorrect_value (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (hov : VisOracleCorrect σ₀ hb i R.erase ov)
    (items : List (DecisionContext × Nat)) (w : Fin (cdim (scheduleD R o ov items)) → Parity)
    (hw : CompCorrect σ₀ hb i (scheduleD R o ov items) w) (k : Fin (cdim (scheduleD R o ov items))) :
    ∃ (j : Nat) (y : Cell) (s : Side),
      LastContact σ₀ i ((scheduleD R o ov items)[(repFin (scheduleD R o ov items) k).1]'
        (repFin (scheduleD R o ov items) k).2).entry j ∧
      (tiling (lapIter i σ₀)).CurveConnected ((scheduleD R o ov items)[(repFin (scheduleD R o ov items) k).1]'
        (repFin (scheduleD R o ov items) k).2).entry ⟨y, s⟩ ∧ GammaCells σ₀ j y ∧
      w k = contactValue σ₀ j y s := by
  obtain ⟨j, y, s, hj, hy, hg, hval, _⟩ := compressed_representative_lastContact hR hb o ho ov hov items k
  have h1 : historyParity σ₀ hb i ((scheduleD R o ov items)[(repFin (scheduleD R o ov items) k).1]'
      (repFin (scheduleD R o ov items) k).2).entry = w k := hw k
  exact ⟨j, y, s, hj, hy, hg, h1.symm.trans hval⟩

/-! ## Decision parity -/

/-- **The decision parity of an emitted request's context, at an odd return and for a valid context**: through the
reviewed `ValidContext.decisionParity_eq`, the constancy of actual crossing parity on the component
(`historyParity_eq_of_connected`, from the start to the entry) and the last-contact value,
`decisionParity σ₀ i ctx = ctx.kind.bitOf (contactValue σ₀ j w s)` — the kind's bit applied exactly once. Of this
layer, only this statement and its blank specialisations take `hi` and `hv`. -/
theorem traceDX_input_decisionParity (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hi : i % 2 = 1)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (hov : VisOracleCorrect σ₀ hb i R.erase ov)
    (a : ParityRequest → Parity) (ctx : DecisionContext) (hv : ValidContext σ₀ i ctx) (c : CurveCache)
    (fuel : Nat) (req : ParityRequest) (v : Parity) (hin : (traceDX R o ov a ctx c fuel).input = some (req, v)) :
    ∃ (j : Nat) (w : Cell) (s : Side), LastContact σ₀ i req.entry j ∧ LastContact σ₀ i ctx.start j ∧
      (tiling (lapIter i σ₀)).CurveConnected req.entry ⟨w, s⟩ ∧ GammaCells σ₀ j w ∧
      decisionParity σ₀ i ctx = ctx.kind.bitOf (contactValue σ₀ j w s) := by
  obtain ⟨_, _, _, _, hse, _⟩ := traceDX_input_closure hR hb o ho ov a ctx c fuel req v hin
  obtain ⟨j, w, s, hj, hw, hg, hval, _⟩ := traceDX_input_lastContact hR hb o ho ov hov a ctx c fuel req v hin
  refine ⟨j, w, s, hj, (lastContact_iff_of_connected hse j).mpr hj, hw, hg, ?_⟩
  rw [hv.decisionParity_eq hb hi, historyParity_eq_of_connected σ₀ hb i hse, hval]

end Requests

/-! ## The blank start -/

section Blank
variable {R : StoredArcState} {i : Nat}

/-- `traceDX_input_lastContact` at σ₀ := `blank`, hb := `blank_blockAligned`. -/
theorem blank_traceDX_input_lastContact (hR : RealisesArcs R blank i)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect blank blank_blockAligned i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (hov : VisOracleCorrect blank blank_blockAligned i R.erase ov)
    (a : ParityRequest → Parity) (ctx : DecisionContext) (c : CurveCache) (fuel : Nat) (req : ParityRequest)
    (v : Parity) (hin : (traceDX R o ov a ctx c fuel).input = some (req, v)) :
    ∃ (j : Nat) (w : Cell) (s : Side), LastContact blank i req.entry j ∧
      (tiling (lapIter i blank)).CurveConnected req.entry ⟨w, s⟩ ∧ GammaCells blank j w ∧
      historyParity blank blank_blockAligned i req.entry = contactValue blank j w s ∧
      ∀ k, k ≤ 3 → historyParity blank blank_blockAligned (i + k) req.entry = contactValue blank j w s :=
  traceDX_input_lastContact hR blank_blockAligned o ho ov hov a ctx c fuel req v hin

/-- `traceDX_input_decisionParity` at σ₀ := `blank`, hb := `blank_blockAligned`. -/
theorem blank_traceDX_input_decisionParity (hR : RealisesArcs R blank i) (hi : i % 2 = 1)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect blank blank_blockAligned i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (hov : VisOracleCorrect blank blank_blockAligned i R.erase ov)
    (a : ParityRequest → Parity) (ctx : DecisionContext) (hv : ValidContext blank i ctx) (c : CurveCache)
    (fuel : Nat) (req : ParityRequest) (v : Parity) (hin : (traceDX R o ov a ctx c fuel).input = some (req, v)) :
    ∃ (j : Nat) (w : Cell) (s : Side), LastContact blank i req.entry j ∧ LastContact blank i ctx.start j ∧
      (tiling (lapIter i blank)).CurveConnected req.entry ⟨w, s⟩ ∧ GammaCells blank j w ∧
      decisionParity blank i ctx = ctx.kind.bitOf (contactValue blank j w s) :=
  traceDX_input_decisionParity hR blank_blockAligned hi o ho ov hov a ctx hv c fuel req v hin

/-- `scheduleD_request_lastContact` at σ₀ := `blank`, hb := `blank_blockAligned`. -/
theorem blank_scheduleD_request_lastContact (hR : RealisesArcs R blank i)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect blank blank_blockAligned i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (hov : VisOracleCorrect blank blank_blockAligned i R.erase ov)
    (items : List (DecisionContext × Nat)) (req : ParityRequest) (hreq : req ∈ scheduleD R o ov items) :
    ∃ (j : Nat) (w : Cell) (s : Side), LastContact blank i req.entry j ∧
      (tiling (lapIter i blank)).CurveConnected req.entry ⟨w, s⟩ ∧ GammaCells blank j w ∧
      historyParity blank blank_blockAligned i req.entry = contactValue blank j w s ∧
      ∀ k, k ≤ 3 → historyParity blank blank_blockAligned (i + k) req.entry = contactValue blank j w s :=
  scheduleD_request_lastContact hR blank_blockAligned o ho ov hov items req hreq

/-- `compressed_representative_lastContact` at σ₀ := `blank`, hb := `blank_blockAligned`. -/
theorem blank_compressed_representative_lastContact (hR : RealisesArcs R blank i)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect blank blank_blockAligned i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (hov : VisOracleCorrect blank blank_blockAligned i R.erase ov)
    (items : List (DecisionContext × Nat)) (k : Fin (cdim (scheduleD R o ov items))) :
    ∃ (j : Nat) (w : Cell) (s : Side),
      LastContact blank i ((scheduleD R o ov items)[(repFin (scheduleD R o ov items) k).1]'
        (repFin (scheduleD R o ov items) k).2).entry j ∧
      (tiling (lapIter i blank)).CurveConnected ((scheduleD R o ov items)[(repFin (scheduleD R o ov items) k).1]'
        (repFin (scheduleD R o ov items) k).2).entry ⟨w, s⟩ ∧ GammaCells blank j w ∧
      historyParity blank blank_blockAligned i ((scheduleD R o ov items)[(repFin (scheduleD R o ov items) k).1]'
        (repFin (scheduleD R o ov items) k).2).entry = contactValue blank j w s ∧
      ∀ n, n ≤ 3 → historyParity blank blank_blockAligned (i + n)
        ((scheduleD R o ov items)[(repFin (scheduleD R o ov items) k).1]'
          (repFin (scheduleD R o ov items) k).2).entry = contactValue blank j w s :=
  compressed_representative_lastContact hR blank_blockAligned o ho ov hov items k

end Blank

/-! ## The semantic blank instance -/

/-- **The blank trajectory with the semantic stored state and both actual oracles**: an emitted request's component
has the last-contact certificate — the only hypothesis is the emitted request (`blank_traceDX_input_lastContact`
with R := `observeArcs blank i`, `observeArcs_realises`, `actualRotorOracle_correct`, `actualVisOracle_correct`). It
restricts any request so emitted; it does not assert that one is emitted. -/
theorem blank_semantic_request_lastContact (i : Nat) (a : ParityRequest → Parity) (ctx : DecisionContext)
    (c : CurveCache) (fuel : Nat) (req : ParityRequest) (v : Parity)
    (hin : (traceDX (observeArcs blank i) (actualRotorOracle blank blank_blockAligned i (observeArcs blank i))
      (actualVisOracle blank blank_blockAligned i (observeArcs blank i).erase) a ctx c fuel).input = some (req, v)) :
    ∃ (j : Nat) (w : Cell) (s : Side), LastContact blank i req.entry j ∧
      (tiling (lapIter i blank)).CurveConnected req.entry ⟨w, s⟩ ∧ GammaCells blank j w ∧
      historyParity blank blank_blockAligned i req.entry = contactValue blank j w s ∧
      ∀ k, k ≤ 3 → historyParity blank blank_blockAligned (i + k) req.entry = contactValue blank j w s :=
  blank_traceDX_input_lastContact (observeArcs_realises blank i) _
    (actualRotorOracle_correct blank blank_blockAligned i (observeArcs blank i)) _
    (actualVisOracle_correct blank blank_blockAligned i (observeArcs blank i).erase) a ctx c fuel req v hin

/-- **The decision parity on the semantic blank instance**, for an odd return and a valid context
(`blank_traceDX_input_decisionParity` with the semantic record and both actual oracles). -/
theorem blank_semantic_request_decisionParity (i : Nat) (hi : i % 2 = 1) (a : ParityRequest → Parity)
    (ctx : DecisionContext) (hv : ValidContext blank i ctx) (c : CurveCache) (fuel : Nat) (req : ParityRequest)
    (v : Parity)
    (hin : (traceDX (observeArcs blank i) (actualRotorOracle blank blank_blockAligned i (observeArcs blank i))
      (actualVisOracle blank blank_blockAligned i (observeArcs blank i).erase) a ctx c fuel).input = some (req, v)) :
    ∃ (j : Nat) (w : Cell) (s : Side), LastContact blank i req.entry j ∧ LastContact blank i ctx.start j ∧
      (tiling (lapIter i blank)).CurveConnected req.entry ⟨w, s⟩ ∧ GammaCells blank j w ∧
      decisionParity blank i ctx = ctx.kind.bitOf (contactValue blank j w s) :=
  blank_traceDX_input_decisionParity (observeArcs_realises blank i) hi _
    (actualRotorOracle_correct blank blank_blockAligned i (observeArcs blank i)) _
    (actualVisOracle_correct blank blank_blockAligned i (observeArcs blank i).erase) a ctx hv c fuel req v hin

end TurmiteLean.Parity
