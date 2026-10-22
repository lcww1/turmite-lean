import TurmiteLean.Parity.ErasureD
import TurmiteLean.Parity.RequestSchedule

/-!
# The answer-independent D-aware request schedule and the finite parity-input factorisation of the
completed D-aware fold

`scheduleD R o ov items` is the empty-cache request schedule of the D-aware fold: the ordered request list of
`foldDXFromEmpty`, determined by the record, the restricted geometry and visitedness oracles, the supplied
contexts and the budgets — and by nothing else: `scheduleD_eq` shows it equals the requests of
`foldDXFromEmpty` for EVERY answer function (from `foldDX_requests_indep`). The constant `dummyAnswer` is the
mathematical device that names the schedule after answer-independence has been proved; it is never asserted
to be correct. `requestsD_position` accounts for request order. Under the actual-return and correct-geometry
premises the schedule is positionally injective (`scheduleD_posInjective`, from the NEW request-uniqueness
theorem `foldDX_requests_distinct_entries` — the D-aware schedule needs its own indexing proof, and its
coordinates are NOT identified with the C-aware schedule's), and every scheduled request's entry lies on a
component that does not meet the mirror line (`scheduleD_not_meetsLine`).

**The finite factorisation.** The generic `encode`, `decode`, `indexOfOpt` and `PosInjective` helpers are
reused on the new schedule. `foldDX_decode_encode`: encoding then reconstructing reproduces the COMPLETE
original fold result — receipts with their D witnesses, supplied answers, decisions, cache and transcript;
`foldDX_ext` / `foldDX_ext_schedule`: answer functions agreeing on the finite schedule produce identical
completed executions (`decodeD_outside_irrelevant`: the default outside the schedule is irrelevant); for
arbitrary vectors, `foldDX_vector_requests`, `foldDX_vector_inputs`, `foldDX_vector_coordinate` and
`foldDX_vector_order` give the correspondence between coordinates and emitted requests under the positional
injectivity premise. No claim of one bit per mirror pair, of a literal subsequence of the C-aware schedule,
or of measured savings is made.
-/

namespace TurmiteLean.Parity
open Classical

/-! ## The schedule -/

/-- The empty-cache D-aware request schedule. -/
noncomputable def scheduleD (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (items : List (DecisionContext × Nat)) : List ParityRequest :=
  ReceiptDX.requests (foldDXFromEmpty R o ov dummyAnswer items).1

/-- **The schedule is the request list of the empty-cache D-aware fold for every answer function.** -/
theorem scheduleD_eq (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (a : ParityRequest → Parity) (items : List (DecisionContext × Nat)) :
    ReceiptDX.requests (foldDXFromEmpty R o ov a items).1 = scheduleD R o ov items :=
  foldDX_requests_indep R o ov a dummyAnswer items CurveCache.empty CurveCache.empty rfl

/-- The schedule is bounded by the number of supplied contexts. -/
theorem scheduleD_length (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (items : List (DecisionContext × Nat)) :
    (scheduleD R o ov items).length ≤ items.length :=
  foldDX_requests_length R o ov dummyAnswer items CurveCache.empty

/-! ## Request order -/

/-- The number of requests emitted by the first j receipts. -/
def requestsBeforeD (rs : List ReceiptDX) (j : Nat) : Nat := (ReceiptDX.requests (rs.take j)).length

/-- **Request order.** The request of the receipt at position j is the request at position
`requestsBeforeD rs j` of the ordered request list. -/
theorem requestsD_position (rs : List ReceiptDX) (j : Nat) (rc : ReceiptDX) (hj : rs[j]? = some rc)
    (req : ParityRequest) (v : Parity) (hin : rc.result.input = some (req, v)) :
    (ReceiptDX.requests rs)[requestsBeforeD rs j]? = some req := by
  obtain ⟨hlt, hget⟩ := List.getElem?_eq_some_iff.mp hj
  have hsplit : rs = rs.take j ++ (rc :: rs.drop (j + 1)) := by
    rw [← hget, ← List.drop_eq_getElem_cons hlt, List.take_append_drop]
  have hreq : rc.result.requests = [req] := by
    unfold CompletedD.requests
    rw [hin]
    rfl
  have hreqs : ReceiptDX.requests rs =
      ReceiptDX.requests (rs.take j) ++ (req :: ReceiptDX.requests (rs.drop (j + 1))) := by
    have h1 : ReceiptDX.requests rs = ReceiptDX.requests (rs.take j ++ (rc :: rs.drop (j + 1))) :=
      congrArg ReceiptDX.requests hsplit
    have h2 : ReceiptDX.requests (rc :: rs.drop (j + 1)) = req :: ReceiptDX.requests (rs.drop (j + 1)) := by
      show rc.result.requests ++ _ = _
      rw [hreq]
      rfl
    rw [h1, mem_requestsD_append, h2]
  rw [hreqs]
  unfold requestsBeforeD
  rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
  rfl

/-! ## Positional injectivity: the uniqueness needed for indexing -/

/-- Receipts whose requests at distinct receipt positions are distinct have a positionally injective request
list. -/
theorem requestsD_posInjective : ∀ (rs : List ReceiptDX),
    (∀ (j j' : Nat) (rc rc' : ReceiptDX) (req req' : ParityRequest) (v v' : Parity), j < j' →
      rs[j]? = some rc → rs[j']? = some rc' → rc.result.input = some (req, v) →
      rc'.result.input = some (req', v') → req ≠ req') →
    PosInjective (ReceiptDX.requests rs)
  | [], _ => posInjective_nil
  | rc :: rs, hd => by
    have hd' : ∀ (j j' : Nat) (rc₁ rc₂ : ReceiptDX) (req req' : ParityRequest) (v v' : Parity), j < j' →
        rs[j]? = some rc₁ → rs[j']? = some rc₂ → rc₁.result.input = some (req, v) →
        rc₂.result.input = some (req', v') → req ≠ req' := by
      intro j j' rc₁ rc₂ req req' v v' hjj hj hj' hin hin'
      exact hd (j + 1) (j' + 1) rc₁ rc₂ req req' v v' (by omega)
        (by rw [List.getElem?_cons_succ]; exact hj) (by rw [List.getElem?_cons_succ]; exact hj') hin hin'
    have ih := requestsD_posInjective rs hd'
    show PosInjective (rc.result.requests ++ ReceiptDX.requests rs)
    cases hin₀ : rc.result.input with
    | none =>
      have hreq : rc.result.requests = [] := by
        unfold CompletedD.requests
        rw [hin₀]
        rfl
      rw [hreq, List.nil_append]
      exact ih
    | some p =>
      obtain ⟨req₀, v₀⟩ := p
      have hreq : rc.result.requests = [req₀] := by
        unfold CompletedD.requests
        rw [hin₀]
        rfl
      rw [hreq, List.singleton_append]
      have htail : ∀ (k : Nat) (hk : k < (ReceiptDX.requests rs).length), (ReceiptDX.requests rs)[k] ≠ req₀ := by
        intro k hk heq
        have hmem : (ReceiptDX.requests rs)[k] ∈ ReceiptDX.requests rs := List.getElem_mem hk
        obtain ⟨rc', hrc', v', hin'⟩ := (mem_requestsD_iff rs _).mp hmem
        obtain ⟨j', hj'⟩ := List.getElem?_of_mem hrc'
        exact hd 0 (j' + 1) rc rc' req₀ _ v₀ v' (by omega) List.getElem?_cons_zero
          (by rw [List.getElem?_cons_succ]; exact hj') hin₀ hin' heq.symm
      intro i j hi hj heq
      cases i with
      | zero =>
        cases j with
        | zero => rfl
        | succ j =>
          exfalso
          rw [List.getElem_cons_zero, List.getElem_cons_succ] at heq
          exact htail j (by simp only [List.length_cons] at hj; omega) heq.symm
      | succ i =>
        cases j with
        | zero =>
          exfalso
          rw [List.getElem_cons_succ, List.getElem_cons_zero] at heq
          exact htail i (by simp only [List.length_cons] at hi; omega) heq
        | succ j =>
          rw [List.getElem_cons_succ, List.getElem_cons_succ] at heq
          have := ih i j (by simp only [List.length_cons] at hi; omega) (by simp only [List.length_cons] at hj; omega) heq
          omega

section Actual
variable {R : StoredArcState} {σ₀ : SymbolField} {i : Nat}

/-- **Uniqueness for indexing** (actual return, correct rotor oracle): the D-aware schedule is positionally
injective, from the D-aware distinct-component theorem. No answer correctness enters. -/
theorem scheduleD_posInjective (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (items : List (DecisionContext × Nat)) :
    PosInjective (scheduleD R o ov items) :=
  requestsD_posInjective _ (fun j j' rc rc' req req' v v' hjj hj hj' hin hin' heq =>
    foldDX_requests_distinct_entries hR hb o ho ov dummyAnswer items CurveCache.empty j j' hjj rc rc' hj hj'
      req req' v v' hin hin' (congrArg ParityRequest.entry heq))

/-- **Every scheduled request's entry lies on a component that does not meet the mirror line** (actual
geometry only). -/
theorem scheduleD_not_meetsLine (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (items : List (DecisionContext × Nat)) :
    ∀ req ∈ scheduleD R o ov items, ¬ MeetsLine (tiling (lapIter i σ₀)) req.entry :=
  foldDX_scheduled_not_meetsLine hR hb o ho ov dummyAnswer items CurveCache.empty

end Actual

/-! ## The factorisation of the completed D-aware fold -/

section Factor
variable (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
  (ov : {u : Cell // ¬ R.erase.NDom u} → Bool)

/-- A step depends on the answer function only at its own request. -/
theorem traceDX_ext (a a' : ParityRequest → Parity) (ctx : DecisionContext) (c : CurveCache) (fuel : Nat)
    (h : ∀ req, requestOfD (traceDQ R o ov ctx c fuel).1 = some req → a req = a' req) :
    traceDX R o ov a' ctx c fuel = traceDX R o ov a ctx c fuel := by
  cases hr : requestOfD (traceDQ R o ov ctx c fuel).1 with
  | none => rw [traceDX_open R o ov a' ctx c fuel hr, traceDX_open R o ov a ctx c fuel hr]
  | some req =>
    rw [traceDX_closed R o ov a' ctx c fuel req hr, traceDX_closed R o ov a ctx c fuel req hr, h req hr]

/-- **Answer functions agreeing on the fold's own requests produce identical completed executions.** -/
theorem foldDX_ext (a a' : ParityRequest → Parity) : ∀ (items : List (DecisionContext × Nat)) (c : CurveCache),
    (∀ req ∈ ReceiptDX.requests (foldDX R o ov a items c).1, a req = a' req) →
    foldDX R o ov a' items c = foldDX R o ov a items c := by
  intro items
  induction items with
  | nil => intro c _; rfl
  | cons x rest ih =>
    intro c h
    obtain ⟨ctx, fuel⟩ := x
    rw [foldDX_cons] at h
    have h' : ∀ req ∈ (traceDX R o ov a ctx c fuel).requests ++
        ReceiptDX.requests (foldDX R o ov a rest (traceDX R o ov a ctx c fuel).cache).1, a req = a' req := h
    have hhead : ∀ req, requestOfD (traceDQ R o ov ctx c fuel).1 = some req → a req = a' req := by
      intro req hr
      have hin : (traceDX R o ov a ctx c fuel).input = some (req, a req) := by
        rw [traceDX_closed R o ov a ctx c fuel req hr]
      have hmem : req ∈ (traceDX R o ov a ctx c fuel).requests := (CompletedD.mem_requests _ req).mpr ⟨a req, hin⟩
      exact h' req (List.mem_append.mpr (Or.inl hmem))
    have hrest : ∀ req ∈ ReceiptDX.requests (foldDX R o ov a rest (traceDX R o ov a ctx c fuel).cache).1, a req = a' req :=
      fun req hreq => h' req (List.mem_append.mpr (Or.inr hreq))
    have hx := traceDX_ext R o ov a a' ctx c fuel hhead
    rw [foldDX_cons, foldDX_cons, hx, ih _ hrest]

/-- **Agreement on the finite schedule suffices**: values outside the schedule are irrelevant. -/
theorem foldDX_ext_schedule (items : List (DecisionContext × Nat)) (a a' : ParityRequest → Parity)
    (h : ∀ req ∈ scheduleD R o ov items, a req = a' req) :
    foldDXFromEmpty R o ov a' items = foldDXFromEmpty R o ov a items :=
  foldDX_ext R o ov a a' items CurveCache.empty
    (fun req hreq => h req (by rw [← scheduleD_eq R o ov a items]; exact hreq))

/-- **Encoding then reconstructing reproduces the complete original fold result** — receipts with their D
witnesses, supplied answers, decisions, cache and transcript. -/
theorem foldDX_decode_encode (items : List (DecisionContext × Nat)) (a : ParityRequest → Parity) :
    foldDXFromEmpty R o ov (decode (scheduleD R o ov items) (encode (scheduleD R o ov items) a)) items =
      foldDXFromEmpty R o ov a items :=
  foldDX_ext_schedule R o ov items a _ (fun req hreq => (decode_encode _ a req hreq).symm)

/-- The default outside the schedule is irrelevant: any answer function agreeing with a reconstruction on the
schedule gives the same execution. -/
theorem decodeD_outside_irrelevant (items : List (DecisionContext × Nat))
    (vec : Fin (scheduleD R o ov items).length → Parity) (a' : ParityRequest → Parity)
    (h : ∀ req ∈ scheduleD R o ov items, decode (scheduleD R o ov items) vec req = a' req) :
    foldDXFromEmpty R o ov a' items = foldDXFromEmpty R o ov (decode (scheduleD R o ov items) vec) items :=
  foldDX_ext_schedule R o ov items _ a' h

/-- For every vector, the fold emits exactly the scheduled requests, in order. -/
theorem foldDX_vector_requests (items : List (DecisionContext × Nat)) (vec : Fin (scheduleD R o ov items).length → Parity) :
    ReceiptDX.requests (foldDXFromEmpty R o ov (decode (scheduleD R o ov items) vec) items).1 = scheduleD R o ov items :=
  scheduleD_eq R o ov _ items

/-- **Coordinates of emitted requests.** Every recorded input of the vector fold is a scheduled request with
the coordinate at its first schedule position as its answer. -/
theorem foldDX_vector_inputs (items : List (DecisionContext × Nat)) (vec : Fin (scheduleD R o ov items).length → Parity) :
    ∀ rc ∈ (foldDXFromEmpty R o ov (decode (scheduleD R o ov items) vec) items).1,
      ∀ (req : ParityRequest) (v : Parity), rc.result.input = some (req, v) →
        ∃ i : Fin (scheduleD R o ov items).length, (scheduleD R o ov items)[i.1]'i.2 = req ∧ v = vec i := by
  intro rc h req v hin
  have hexec := receiptDX_exec R o ov _ items CurveCache.empty rc h
  rw [hexec] at hin
  obtain ⟨_, _, _, hv⟩ := traceDX_input_some R o ov _ rc.ctx rc.cacheBefore rc.fuel req v hin
  have hmem : req ∈ scheduleD R o ov items := by
    rw [← foldDX_vector_requests R o ov items vec]
    exact (mem_requestsD_iff _ req).mpr ⟨rc, h, v, by rw [hexec]; exact hin⟩
  obtain ⟨i, hi⟩ := indexOfOpt_of_mem _ req hmem
  obtain ⟨hlt, hget⟩ := indexOfOpt_some _ req i hi
  refine ⟨⟨i, hlt⟩, hget, ?_⟩
  rw [hv, decode_of_index _ vec req i hi hlt]

/-- **Every coordinate is used** (positional injectivity): the i-th scheduled request is emitted by some
receipt with the i-th coordinate as its recorded answer. -/
theorem foldDX_vector_coordinate (items : List (DecisionContext × Nat)) (hinj : PosInjective (scheduleD R o ov items))
    (vec : Fin (scheduleD R o ov items).length → Parity) (i : Fin (scheduleD R o ov items).length) :
    ∃ rc ∈ (foldDXFromEmpty R o ov (decode (scheduleD R o ov items) vec) items).1,
      rc.result.input = some ((scheduleD R o ov items)[i.1]'i.2, vec i) := by
  have hmem : (scheduleD R o ov items)[i.1]'i.2 ∈
      ReceiptDX.requests (foldDXFromEmpty R o ov (decode (scheduleD R o ov items) vec) items).1 := by
    rw [foldDX_vector_requests R o ov items vec]
    exact List.getElem_mem i.2
  obtain ⟨rc, hrc, v, hin⟩ := (mem_requestsD_iff _ _).mp hmem
  refine ⟨rc, hrc, ?_⟩
  have hexec := receiptDX_exec R o ov _ items CurveCache.empty rc hrc
  rw [hexec] at hin
  obtain ⟨_, _, _, hv⟩ := traceDX_input_some R o ov _ rc.ctx rc.cacheBefore rc.fuel _ v hin
  rw [hexec, hin, hv, decode_getElem _ hinj vec i.1 i.2]

/-- **Order.** The request recorded by the receipt at position j is the scheduled request at position
`requestsBeforeD receipts j`. -/
theorem foldDX_vector_order (items : List (DecisionContext × Nat)) (vec : Fin (scheduleD R o ov items).length → Parity)
    (j : Nat) (rc : ReceiptDX) (hj : (foldDXFromEmpty R o ov (decode (scheduleD R o ov items) vec) items).1[j]? = some rc)
    (req : ParityRequest) (v : Parity) (hin : rc.result.input = some (req, v)) :
    (scheduleD R o ov items)[requestsBeforeD (foldDXFromEmpty R o ov (decode (scheduleD R o ov items) vec) items).1 j]? = some req := by
  have h := requestsD_position _ j rc hj req v hin
  rw [foldDX_vector_requests R o ov items vec] at h
  exact h

end Factor

end TurmiteLean.Parity
