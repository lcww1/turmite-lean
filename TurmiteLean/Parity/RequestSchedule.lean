import TurmiteLean.Parity.Erasure

/-!
# The answer-independent request schedule and the finite parity-input factorisation

`schedule R o ov items` is the empty-cache request schedule: the ordered request list of the completed fold,
determined by the record, the restricted geometry and visitedness oracles, the supplied contexts and the
budgets — and by nothing else: `schedule_eq` shows it equals the requests of `foldXFromEmpty` for EVERY answer
function (from `foldX_requests_indep`). The constant `dummyAnswer` is a mathematical construction used only
to name the schedule after answer-independence has been proved; it is never evaluated on trajectory data and
never asserted to be correct. `requests_position` accounts for request order: the request of the receipt at
position j sits at position `requestsBefore rs j` of the request list. Under the actual-return and
correct-geometry premises the schedule is positionally injective (`schedule_posInjective`, from
`foldX_requests_distinct_entries`) — the uniqueness needed to index requests; nothing assumes it silently.

**The finite factorisation.** With n the schedule length, an answer vector `Fin n → Parity` is indexed by
the ordered schedule. `encode` reads an answer function on the scheduled requests; `decode` reconstructs an
answer function from a vector on the scheduled requests (a default outside the schedule, proved irrelevant by
`foldX_ext_schedule`). `decode_encode` and `foldX_decode_encode`: encoding then reconstructing reproduces the
COMPLETE original fold result — receipts, supplied answers, decisions, cache and transcript; `foldX_ext` /
`foldX_ext_schedule`: answer functions agreeing on the finite schedule produce identical completed executions;
for arbitrary vectors, `foldX_vector_requests`, `foldX_vector_inputs`, `foldX_vector_coordinate` and
`foldX_vector_order` give the correspondence between coordinates and emitted requests under the positional
injectivity premise, with indexing and request order explicit.

This is a mathematical factorisation of the operational model. It claims no executable implementation, no
cheaper execution and no free preliminary geometry pass: the transcript of the existing fold is the work the
fold records, and any work a future implementation would perform to construct the schedule is not described
here. The request population is the curves unresolved by the implemented core/E/cache search; the axis
anchor D and the mirror reduction remain deferred.
-/

namespace TurmiteLean.Parity
open Classical

/-! ## The schedule -/

/-- A constant answer: a mathematical construction used only to NAME the schedule, after answer-independence
is proved; never evaluated on trajectory data, never asserted correct. -/
def dummyAnswer : ParityRequest → Parity := fun _ => 0

/-- The empty-cache request schedule, determined by the record, the restricted oracles, the supplied contexts
and the budgets. -/
noncomputable def schedule (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (items : List (DecisionContext × Nat)) : List ParityRequest :=
  ReceiptX.requests (foldXFromEmpty R o ov dummyAnswer items).1

/-- **The schedule is the request list of the empty-cache fold for every answer function.** -/
theorem schedule_eq (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (a : ParityRequest → Parity) (items : List (DecisionContext × Nat)) :
    ReceiptX.requests (foldXFromEmpty R o ov a items).1 = schedule R o ov items :=
  foldX_requests_indep R o ov a dummyAnswer items CurveCache.empty CurveCache.empty rfl

/-! ## Request order -/

/-- The number of requests emitted by the first j receipts. -/
def requestsBefore (rs : List ReceiptX) (j : Nat) : Nat := (ReceiptX.requests (rs.take j)).length

/-- **Request order.** The request of the receipt at position j is the request at position
`requestsBefore rs j` of the ordered request list. -/
theorem requests_position (rs : List ReceiptX) (j : Nat) (rc : ReceiptX) (hj : rs[j]? = some rc)
    (req : ParityRequest) (v : Parity) (hin : rc.result.input = some (req, v)) :
    (ReceiptX.requests rs)[requestsBefore rs j]? = some req := by
  obtain ⟨hlt, hget⟩ := List.getElem?_eq_some_iff.mp hj
  have hsplit : rs = rs.take j ++ (rc :: rs.drop (j + 1)) := by
    rw [← hget, ← List.drop_eq_getElem_cons hlt, List.take_append_drop]
  have hreq : rc.result.requests = [req] := by
    unfold Completed.requests
    rw [hin]
    rfl
  have hreqs : ReceiptX.requests rs =
      ReceiptX.requests (rs.take j) ++ (req :: ReceiptX.requests (rs.drop (j + 1))) := by
    have h1 : ReceiptX.requests rs = ReceiptX.requests (rs.take j ++ (rc :: rs.drop (j + 1))) :=
      congrArg ReceiptX.requests hsplit
    have h2 : ReceiptX.requests (rc :: rs.drop (j + 1)) = req :: ReceiptX.requests (rs.drop (j + 1)) := by
      show rc.result.requests ++ _ = _
      rw [hreq]
      rfl
    rw [h1, mem_requests_append, h2]
  rw [hreqs]
  unfold requestsBefore
  rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
  rfl

/-! ## Positional injectivity: the uniqueness needed for indexing -/

/-- Positional injectivity of a request list: equal entries at two positions force equal positions. -/
def PosInjective (l : List ParityRequest) : Prop :=
  ∀ (i j : Nat) (hi : i < l.length) (hj : j < l.length), l[i] = l[j] → i = j

theorem posInjective_nil : PosInjective [] := fun i _ hi _ _ => absurd hi (Nat.not_lt_zero i)

theorem posInjective_of_cons {x : ParityRequest} {l : List ParityRequest} (h : PosInjective (x :: l)) :
    PosInjective l := by
  intro a b ha hb hab
  have := h (a + 1) (b + 1) (by simp only [List.length_cons]; omega) (by simp only [List.length_cons]; omega)
    (by rw [List.getElem_cons_succ, List.getElem_cons_succ]; exact hab)
  omega

/-- Receipts whose requests at distinct receipt positions are distinct have a positionally injective request
list. -/
theorem requests_posInjective : ∀ (rs : List ReceiptX),
    (∀ (j j' : Nat) (rc rc' : ReceiptX) (req req' : ParityRequest) (v v' : Parity), j < j' →
      rs[j]? = some rc → rs[j']? = some rc' → rc.result.input = some (req, v) →
      rc'.result.input = some (req', v') → req ≠ req') →
    PosInjective (ReceiptX.requests rs)
  | [], _ => posInjective_nil
  | rc :: rs, hd => by
    have hd' : ∀ (j j' : Nat) (rc₁ rc₂ : ReceiptX) (req req' : ParityRequest) (v v' : Parity), j < j' →
        rs[j]? = some rc₁ → rs[j']? = some rc₂ → rc₁.result.input = some (req, v) →
        rc₂.result.input = some (req', v') → req ≠ req' := by
      intro j j' rc₁ rc₂ req req' v v' hjj hj hj' hin hin'
      exact hd (j + 1) (j' + 1) rc₁ rc₂ req req' v v' (by omega)
        (by rw [List.getElem?_cons_succ]; exact hj) (by rw [List.getElem?_cons_succ]; exact hj') hin hin'
    have ih := requests_posInjective rs hd'
    show PosInjective (rc.result.requests ++ ReceiptX.requests rs)
    cases hin₀ : rc.result.input with
    | none =>
      have hreq : rc.result.requests = [] := by
        unfold Completed.requests
        rw [hin₀]
        rfl
      rw [hreq, List.nil_append]
      exact ih
    | some p =>
      obtain ⟨req₀, v₀⟩ := p
      have hreq : rc.result.requests = [req₀] := by
        unfold Completed.requests
        rw [hin₀]
        rfl
      rw [hreq, List.singleton_append]
      -- a request of the tail list comes from a later receipt, hence differs from req₀
      have htail : ∀ (k : Nat) (hk : k < (ReceiptX.requests rs).length), (ReceiptX.requests rs)[k] ≠ req₀ := by
        intro k hk heq
        have hmem : (ReceiptX.requests rs)[k] ∈ ReceiptX.requests rs := List.getElem_mem hk
        obtain ⟨rc', hrc', v', hin'⟩ := (mem_requests_iff rs _).mp hmem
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

/-- **Uniqueness for indexing** (actual return, correct rotor oracle): the schedule is positionally injective,
from the completed distinct-component theorem. -/
theorem schedule_posInjective {R : StoredArcState} {σ₀ : SymbolField} {i : Nat} (hR : RealisesArcs R σ₀ i)
    (hb : BlockAligned σ₀) (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (items : List (DecisionContext × Nat)) :
    PosInjective (schedule R o ov items) :=
  requests_posInjective _ (fun j j' rc rc' req req' v v' hjj hj hj' hin hin' heq =>
    foldX_requests_distinct_entries hR hb o ho ov dummyAnswer items CurveCache.empty j j' hjj rc rc' hj hj'
      req req' v v' hin hin' (congrArg ParityRequest.entry heq))

/-! ## Indexing the schedule -/

/-- The first position of a request in a list. -/
noncomputable def indexOfOpt : List ParityRequest → ParityRequest → Option Nat
  | [], _ => none
  | y :: l, x => if y = x then some 0 else (indexOfOpt l x).map (· + 1)

theorem indexOfOpt_some : ∀ (l : List ParityRequest) (x : ParityRequest) (i : Nat),
    indexOfOpt l x = some i → ∃ h : i < l.length, l[i] = x
  | [], _, _, h => by cases h
  | y :: l, x, i, h => by
    unfold indexOfOpt at h
    by_cases hy : y = x
    · simp only [hy, ↓reduceIte] at h
      cases h
      exact ⟨Nat.succ_pos _, hy⟩
    · simp only [hy, ↓reduceIte] at h
      cases hrec : indexOfOpt l x with
      | none =>
        rw [hrec] at h
        cases h
      | some i' =>
        rw [hrec] at h
        have h' : i' + 1 = i := Option.some.inj h
        obtain ⟨hlt, hget⟩ := indexOfOpt_some l x i' hrec
        subst h'
        refine ⟨by simp only [List.length_cons]; omega, ?_⟩
        rw [List.getElem_cons_succ]
        exact hget

theorem indexOfOpt_of_mem : ∀ (l : List ParityRequest) (x : ParityRequest), x ∈ l → ∃ i, indexOfOpt l x = some i
  | [], _, h => by cases h
  | y :: l, x, h => by
    unfold indexOfOpt
    by_cases hy : y = x
    · simp only [hy, ↓reduceIte]
      exact ⟨0, rfl⟩
    · simp only [hy, ↓reduceIte]
      rcases List.mem_cons.mp h with h | h
      · exact absurd h.symm hy
      · obtain ⟨i, hi⟩ := indexOfOpt_of_mem l x h
        exact ⟨i + 1, by rw [hi]; rfl⟩

/-- On a positionally injective list, the first position of the entry at i is i. -/
theorem indexOfOpt_getElem : ∀ (l : List ParityRequest), PosInjective l → ∀ (i : Nat) (hi : i < l.length),
    indexOfOpt l l[i] = some i
  | [], _, i, hi => absurd hi (Nat.not_lt_zero i)
  | y :: l, hinj, i, hi => by
    unfold indexOfOpt
    cases i with
    | zero =>
      rw [List.getElem_cons_zero]
      simp only [↓reduceIte]
    | succ i =>
      have hi' : i < l.length := by simp only [List.length_cons] at hi; omega
      rw [List.getElem_cons_succ]
      by_cases hy : y = l[i]'hi'
      · exfalso
        have := hinj 0 (i + 1) (Nat.succ_pos _) hi
          (by rw [List.getElem_cons_zero, List.getElem_cons_succ]; exact hy)
        omega
      · simp only [hy, ↓reduceIte]
        rw [indexOfOpt_getElem l (posInjective_of_cons hinj) i hi']
        rfl

/-! ## Encoding and reconstruction -/

/-- The answer vector of an answer function on the ordered schedule. -/
noncomputable def encode (sched : List ParityRequest) (a : ParityRequest → Parity) : Fin sched.length → Parity :=
  fun i => a (sched[i.1]'i.2)

/-- The answer function reconstructed from a vector: the coordinate of the request's first position; a
default (0) outside the schedule, proved irrelevant to the fold. -/
noncomputable def decode (sched : List ParityRequest) (vec : Fin sched.length → Parity) : ParityRequest → Parity :=
  fun req =>
    match indexOfOpt sched req with
    | some i => if h : i < sched.length then vec ⟨i, h⟩ else 0
    | none => 0

theorem decode_of_index (sched : List ParityRequest) (vec : Fin sched.length → Parity) (req : ParityRequest)
    (i : Nat) (hidx : indexOfOpt sched req = some i) (hi : i < sched.length) :
    decode sched vec req = vec ⟨i, hi⟩ := by
  unfold decode
  rw [hidx]
  simp only [hi, ↓reduceDIte]

/-- **Reconstruction after encoding agrees with the original on every scheduled request.** -/
theorem decode_encode (sched : List ParityRequest) (a : ParityRequest → Parity) (req : ParityRequest)
    (hreq : req ∈ sched) : decode sched (encode sched a) req = a req := by
  obtain ⟨i, hi⟩ := indexOfOpt_of_mem sched req hreq
  obtain ⟨hlt, hget⟩ := indexOfOpt_some sched req i hi
  rw [decode_of_index sched _ req i hi hlt]
  show a (sched[i]'hlt) = a req
  rw [hget]

/-- On a positionally injective schedule, the reconstructed answer at the i-th request is the i-th
coordinate. -/
theorem decode_getElem (sched : List ParityRequest) (hinj : PosInjective sched) (vec : Fin sched.length → Parity)
    (i : Nat) (hi : i < sched.length) : decode sched vec (sched[i]) = vec ⟨i, hi⟩ :=
  decode_of_index sched vec _ i (indexOfOpt_getElem sched hinj i hi) hi

/-- Outside the schedule the reconstruction is the default. -/
theorem decode_default (sched : List ParityRequest) (vec : Fin sched.length → Parity) (req : ParityRequest)
    (h : req ∉ sched) : decode sched vec req = 0 := by
  unfold decode
  cases hidx : indexOfOpt sched req with
  | none => rfl
  | some i =>
    exfalso
    obtain ⟨hlt, hget⟩ := indexOfOpt_some sched req i hidx
    apply h
    rw [← hget]
    exact List.getElem_mem hlt

/-! ## The factorisation of the completed fold -/

section Factor
variable (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
  (ov : {u : Cell // ¬ R.erase.NDom u} → Bool)

/-- A step depends on the answer function only at its own request. -/
theorem traceCX_ext (a a' : ParityRequest → Parity) (ctx : DecisionContext) (c : CurveCache) (fuel : Nat)
    (h : ∀ req, requestOf (traceCQ R o ov ctx c fuel).1 = some req → a req = a' req) :
    traceCX R o ov a' ctx c fuel = traceCX R o ov a ctx c fuel := by
  cases hr : requestOf (traceCQ R o ov ctx c fuel).1 with
  | none => rw [traceCX_open R o ov a' ctx c fuel hr, traceCX_open R o ov a ctx c fuel hr]
  | some req =>
    rw [traceCX_closed R o ov a' ctx c fuel req hr, traceCX_closed R o ov a ctx c fuel req hr, h req hr]

/-- **Answer functions agreeing on the fold's own requests produce identical completed executions.** -/
theorem foldX_ext (a a' : ParityRequest → Parity) : ∀ (items : List (DecisionContext × Nat)) (c : CurveCache),
    (∀ req ∈ ReceiptX.requests (foldX R o ov a items c).1, a req = a' req) →
    foldX R o ov a' items c = foldX R o ov a items c := by
  intro items
  induction items with
  | nil => intro c _; rfl
  | cons x rest ih =>
    intro c h
    obtain ⟨ctx, fuel⟩ := x
    rw [foldX_cons] at h
    have h' : ∀ req ∈ (traceCX R o ov a ctx c fuel).requests ++
        ReceiptX.requests (foldX R o ov a rest (traceCX R o ov a ctx c fuel).cache).1, a req = a' req := h
    have hhead : ∀ req, requestOf (traceCQ R o ov ctx c fuel).1 = some req → a req = a' req := by
      intro req hr
      have hin : (traceCX R o ov a ctx c fuel).input = some (req, a req) := by
        rw [traceCX_closed R o ov a ctx c fuel req hr]
      have hmem : req ∈ (traceCX R o ov a ctx c fuel).requests := (Completed.mem_requests _ req).mpr ⟨a req, hin⟩
      exact h' req (List.mem_append.mpr (Or.inl hmem))
    have hrest : ∀ req ∈ ReceiptX.requests (foldX R o ov a rest (traceCX R o ov a ctx c fuel).cache).1, a req = a' req :=
      fun req hreq => h' req (List.mem_append.mpr (Or.inr hreq))
    have hx := traceCX_ext R o ov a a' ctx c fuel hhead
    rw [foldX_cons, foldX_cons, hx, ih _ hrest]

/-- **Agreement on the finite schedule suffices**: values outside the schedule are irrelevant. -/
theorem foldX_ext_schedule (items : List (DecisionContext × Nat)) (a a' : ParityRequest → Parity)
    (h : ∀ req ∈ schedule R o ov items, a req = a' req) :
    foldXFromEmpty R o ov a' items = foldXFromEmpty R o ov a items :=
  foldX_ext R o ov a a' items CurveCache.empty
    (fun req hreq => h req (by rw [← schedule_eq R o ov a items]; exact hreq))

/-- **Encoding then reconstructing reproduces the complete original fold result** — receipts, supplied
answers, decisions, cache and transcript. -/
theorem foldX_decode_encode (items : List (DecisionContext × Nat)) (a : ParityRequest → Parity) :
    foldXFromEmpty R o ov (decode (schedule R o ov items) (encode (schedule R o ov items) a)) items =
      foldXFromEmpty R o ov a items :=
  foldX_ext_schedule R o ov items a _ (fun req hreq => (decode_encode _ a req hreq).symm)

/-- The default outside the schedule is irrelevant: any answer function agreeing with a reconstruction on the
schedule gives the same execution. -/
theorem decode_outside_irrelevant (items : List (DecisionContext × Nat)) (vec : Fin (schedule R o ov items).length → Parity)
    (a' : ParityRequest → Parity) (h : ∀ req ∈ schedule R o ov items, decode (schedule R o ov items) vec req = a' req) :
    foldXFromEmpty R o ov a' items = foldXFromEmpty R o ov (decode (schedule R o ov items) vec) items :=
  foldX_ext_schedule R o ov items _ a' h

/-- For every vector, the fold emits exactly the scheduled requests, in order. -/
theorem foldX_vector_requests (items : List (DecisionContext × Nat)) (vec : Fin (schedule R o ov items).length → Parity) :
    ReceiptX.requests (foldXFromEmpty R o ov (decode (schedule R o ov items) vec) items).1 = schedule R o ov items :=
  schedule_eq R o ov _ items

/-- **Coordinates of emitted requests.** Every recorded input of the vector fold is a scheduled request with
the coordinate at its first schedule position as its answer. -/
theorem foldX_vector_inputs (items : List (DecisionContext × Nat)) (vec : Fin (schedule R o ov items).length → Parity) :
    ∀ rc ∈ (foldXFromEmpty R o ov (decode (schedule R o ov items) vec) items).1,
      ∀ (req : ParityRequest) (v : Parity), rc.result.input = some (req, v) →
        ∃ i : Fin (schedule R o ov items).length, (schedule R o ov items)[i.1]'i.2 = req ∧ v = vec i := by
  intro rc h req v hin
  have hexec := receiptX_exec R o ov _ items CurveCache.empty rc h
  rw [hexec] at hin
  obtain ⟨_, _, _, hv⟩ := traceCX_input_some R o ov _ rc.ctx rc.cacheBefore rc.fuel req v hin
  have hmem : req ∈ schedule R o ov items := by
    rw [← foldX_vector_requests R o ov items vec]
    exact (mem_requests_iff _ req).mpr ⟨rc, h, v, by rw [hexec]; exact hin⟩
  obtain ⟨i, hi⟩ := indexOfOpt_of_mem _ req hmem
  obtain ⟨hlt, hget⟩ := indexOfOpt_some _ req i hi
  refine ⟨⟨i, hlt⟩, hget, ?_⟩
  rw [hv, decode_of_index _ vec req i hi hlt]

/-- **Every coordinate is used** (positional injectivity): the i-th scheduled request is emitted by some
receipt with the i-th coordinate as its recorded answer. -/
theorem foldX_vector_coordinate (items : List (DecisionContext × Nat)) (hinj : PosInjective (schedule R o ov items))
    (vec : Fin (schedule R o ov items).length → Parity) (i : Fin (schedule R o ov items).length) :
    ∃ rc ∈ (foldXFromEmpty R o ov (decode (schedule R o ov items) vec) items).1,
      rc.result.input = some ((schedule R o ov items)[i.1]'i.2, vec i) := by
  have hmem : (schedule R o ov items)[i.1]'i.2 ∈ ReceiptX.requests (foldXFromEmpty R o ov (decode (schedule R o ov items) vec) items).1 := by
    rw [foldX_vector_requests R o ov items vec]
    exact List.getElem_mem i.2
  obtain ⟨rc, hrc, v, hin⟩ := (mem_requests_iff _ _).mp hmem
  refine ⟨rc, hrc, ?_⟩
  have hexec := receiptX_exec R o ov _ items CurveCache.empty rc hrc
  rw [hexec] at hin
  obtain ⟨_, _, _, hv⟩ := traceCX_input_some R o ov _ rc.ctx rc.cacheBefore rc.fuel _ v hin
  rw [hexec, hin, hv, decode_getElem _ hinj vec i.1 i.2]

/-- **Order.** The request recorded by the receipt at position j is the scheduled request at position
`requestsBefore receipts j`. -/
theorem foldX_vector_order (items : List (DecisionContext × Nat)) (vec : Fin (schedule R o ov items).length → Parity)
    (j : Nat) (rc : ReceiptX) (hj : (foldXFromEmpty R o ov (decode (schedule R o ov items) vec) items).1[j]? = some rc)
    (req : ParityRequest) (v : Parity) (hin : rc.result.input = some (req, v)) :
    (schedule R o ov items)[requestsBefore (foldXFromEmpty R o ov (decode (schedule R o ov items) vec) items).1 j]? = some req := by
  have h := requests_position _ j rc hj req v hin
  rw [foldX_vector_requests R o ov items vec] at h
  exact h

end Factor

end TurmiteLean.Parity
