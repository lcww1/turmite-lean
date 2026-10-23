import TurmiteLean.Parity.AdaptedQueries

/-!
# The D-aware tracer at the new record with the re-entry adapters

`adaptedTraceD R o ov R′ ctx c fuel := traceD R′ (rotorAdapter R o R′) (visAdapter R ov R′) ctx c fuel` and
`adaptedTraceDQ` likewise for the instrumented tracer: the reviewed D-aware tracer, INSTANTIATED at the new
record with the adapters — no operational definition and no theorem statement of the tracer is changed. The
instrumented execution records LOGICAL queries relative to R′ (lawful for R′, `adaptedTraceDQ_lawful`);
the adapters answer them, asking the ORIGINAL oracles their underlying T_i questions.

* **Exact projection** (`adaptedTraceDQ_fst`, `_outcome`, `_path`, `_cache`): the instrumented adapted
  trace computes the adapted trace — outcome with its D witness, observed path and resulting cache unchanged.
* **Answer provenance** (`traceDQ_agrees_self`, a NEW generic fact about the reviewed instrumentation: every
  recorded question carries the answer of the oracle that produced it; `adaptedTraceDQ_agrees`,
  `adaptedTraceDQ_answers`): every logical query of the adapted execution records the adapter's own value.
  No recorded-answer consistency is assumed anywhere.
* **The underlying transcript** `adaptedUnderlying`: the ordered substitution of the captured logical
  transcript (`underlyingList`), which IS the finite evaluator's transcript on the requests the execution
  actually made (`adaptedUnderlying_eq_eval`, `adaptedRequests`), whose values are exactly the recorded
  logical answers (`adaptedRequests_values`) — the adapter calls of that adaptive execution, in order; no
  second trace is run. Lawful in the ORIGINAL domains (`adaptedUnderlying_lawful`), at most as long as the
  logical transcript (`adaptedUnderlying_length`), hence within the reviewed bound (`adaptedUnderlying_bound`);
  events, including repeated questions, are counted — no memoisation or savings is claimed.
* **Every branch, explicitly** (`adaptedFromDQ_*`): the normalisation before the first cache lookup
  (`adaptedTraceDQ_transcript`, `adaptedUnderlying_split`, at most one underlying question), an immediate
  hit (`adaptedTraceDQ_hit_first`, `adaptedUnderlying_hit_first`), E (`adaptedFromDQ_E`: nothing), a core
  anchor (`adaptedFromDQ_found`: the probe's questions), D by the state's own midpoint (`adaptedFromDQ_axisSelf`)
  or by the tile mate's (`adaptedFromDQ_axisMate`: the probe's questions and the shared geometry read),
  closure without an anchor (`adaptedFromDQ_succ_closed`), exhaustion at zero fuel (`adaptedFromDQ_zero_none`:
  the questions made before termination are retained) and the continuation (`adaptedFromDQ_succ_cont`). The
  shared geometry read is the reviewed one (`adapted_tile_read_*`): one logical rotor question outside the new
  material, whose underlying question is the adapter's — none at a cell of the OLD material, the actual
  question otherwise; likewise the probe (`adapted_probe_*`).
* **Underlying-footprint determinism, in order** (`adapted_agrees_of_underlying` → `adaptedTraceDQ_det` →
  `adaptedUnderlying_det` → `adaptedTraceD_det`): agreement of a second oracle pair with every underlying
  question of the first adapted execution gives equal adapter answers at the logical queries actually made,
  hence the same logical execution and logical transcript (the reviewed `traceDQ_det`), hence the same
  underlying transcript, hence the same outcome, path and cache. No equality of request lists and no
  agreement at unqueried cells is assumed.
* **Soundness at the absolute index i+2**, under the LOCAL hypotheses (realisation of the original record and
  correctness of the original oracles at i, realisation of the new record at i+2, the odd index,
  reflection invariance, a valid context at i+2 and a sound cache AT i+2): every returned raw label is
  `historyParity σ₀ hb (i + 2) ctx.start` (`adaptedTraceD_value_sound`), the decision bit is `kind.bitOf`
  of it, used exactly once (`adaptedTraceD_decision`), D's label is sound without oddness
  (`adaptedTraceD_axis_sound`), the resulting cache is sound at i+2 (`adaptedTraceD_cache_sound`), with
  empty-cache corollaries, and completeness keeps its precise fuel premise (`adaptedTraceD_complete`). Cache
  soundness at index i is never transferred to index i+2. Operational determinism is separate from all of
  this.
-/

namespace TurmiteLean.Parity
open Classical

/-! ## Answer provenance of the reviewed instrumentation -/

section SelfAgreement
variable (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor) (ov : {u : Cell // ¬ R.erase.NDom u} → Bool)

/-- The geometry read records the rotor oracle's own answer. -/
theorem lookupTileQ_agrees_self (x : Cell) : ∀ q ∈ (lookupTileQ R o x).2, q.AgreesWith R o ov := by
  by_cases h : R.Material x
  · rw [lookupTileQ_material R o x h]
    intro q hq
    cases hq
  · rw [lookupTileQ_oracle R o x h]
    intro q hq
    rw [List.mem_singleton] at hq
    subst hq
    intro _
    rfl

/-- The probe records the visitedness oracle's own answer. -/
theorem probeQ_agrees_self (w : Cell) (k : Side) : ∀ q ∈ (probeQ R ov w k).2, q.AgreesWith R o ov := by
  by_cases h : R.erase.NDom w
  · rw [probeQ_stored R ov w k h]
    intro q hq
    cases hq
  · rw [probeQ_oracle R ov w k h]
    intro q hq
    rw [List.mem_singleton] at hq
    subst hq
    intro _
    rfl

theorem normaliseQ_agrees_self (p : LatticeHalfEdge) : ∀ q ∈ (normaliseQ R o p).2, q.AgreesWith R o ov := by
  unfold normaliseQ
  by_cases h : TruchetOrientation.isEntry p = true
  · simp only [h, ↓reduceIte]
    intro q hq
    cases hq
  · simp only [h, Bool.false_eq_true, ↓reduceIte]
    exact lookupTileQ_agrees_self R o ov p.cell

variable (ctx : DecisionContext)

/-- **Every recorded question of the D-aware trace carries the producing oracles' own answer.** -/
theorem traceFromDQ_agrees_self (e₀ : LatticeHalfEdge) (c : CurveCache) :
    ∀ (fuel : Nat) (e : LatticeHalfEdge) (steps : Nat) (path : List LatticeHalfEdge),
    ∀ q ∈ (traceFromDQ R o ov ctx e₀ c fuel e steps path).2, q.AgreesWith R o ov := by
  intro fuel
  induction fuel with
  | zero =>
    intro e steps path
    rcases hl : c.lookup e with _ | v
    · by_cases hE : e.cell = ctx.cell ∧ e ≠ e₀
      · rw [traceFromDQ_E R o ov ctx e₀ c 0 e steps path hl hE]
        intro q hq
        cases hq
      · rcases hp : probeQ R ov e.cell e.side with ⟨r, qs⟩
        have hqs : ∀ q ∈ qs, q.AgreesWith R o ov := by
          have := probeQ_agrees_self R o ov e.cell e.side
          rw [hp] at this
          exact this
        have htq : ∀ q ∈ (lookupTileQ R o e.cell).2, q.AgreesWith R o ov := lookupTileQ_agrees_self R o ov e.cell
        cases r with
        | none =>
          by_cases hs : OnMirrorLine e
          · rw [traceFromDQ_axisSelf R o ov ctx e₀ c 0 e steps path qs hl hE hp hs]
            exact hqs
          · by_cases ht : OnMirrorLine ⟨e.cell, (lookupTileQ R o e.cell).1.mate e.side⟩
            · rw [traceFromDQ_axisMate R o ov ctx e₀ c 0 e steps path qs hl hE hp hs ht]
              intro q hq
              rcases List.mem_append.mp hq with h | h
              · exact hqs q h
              · exact htq q h
            · rw [traceFromDQ_zero_none R o ov ctx e₀ c e steps path qs hl hE hp hs ht]
              intro q hq
              rcases List.mem_append.mp hq with h | h
              · exact hqs q h
              · exact htq q h
        | some v' =>
          rw [traceFromDQ_found R o ov ctx e₀ c 0 e steps path v' qs hl hE hp]
          exact hqs
    · rw [traceFromDQ_hit R o ov ctx e₀ c 0 e steps path v hl]
      intro q hq
      cases hq
  | succ fuel ih =>
    intro e steps path
    rcases hl : c.lookup e with _ | v
    · by_cases hE : e.cell = ctx.cell ∧ e ≠ e₀
      · rw [traceFromDQ_E R o ov ctx e₀ c (fuel + 1) e steps path hl hE]
        intro q hq
        cases hq
      · rcases hp : probeQ R ov e.cell e.side with ⟨r, qs⟩
        have hqs : ∀ q ∈ qs, q.AgreesWith R o ov := by
          have := probeQ_agrees_self R o ov e.cell e.side
          rw [hp] at this
          exact this
        have htq : ∀ q ∈ (lookupTileQ R o e.cell).2, q.AgreesWith R o ov := lookupTileQ_agrees_self R o ov e.cell
        cases r with
        | none =>
          by_cases hs : OnMirrorLine e
          · rw [traceFromDQ_axisSelf R o ov ctx e₀ c (fuel + 1) e steps path qs hl hE hp hs]
            exact hqs
          · by_cases ht : OnMirrorLine ⟨e.cell, (lookupTileQ R o e.cell).1.mate e.side⟩
            · rw [traceFromDQ_axisMate R o ov ctx e₀ c (fuel + 1) e steps path qs hl hE hp hs ht]
              intro q hq
              rcases List.mem_append.mp hq with h | h
              · exact hqs q h
              · exact htq q h
            · by_cases hc : cross ⟨e.cell, (lookupTileQ R o e.cell).1.mate e.side⟩ = e₀
              · rw [traceFromDQ_succ_closed R o ov ctx e₀ c fuel e steps path qs hl hE hp hs ht hc]
                intro q hq
                rcases List.mem_append.mp hq with h | h
                · exact hqs q h
                · exact htq q h
              · rw [traceFromDQ_succ_cont R o ov ctx e₀ c fuel e steps path qs hl hE hp hs ht hc]
                intro q hq
                rcases List.mem_append.mp hq with h | h
                · rcases List.mem_append.mp h with h' | h'
                  · exact hqs q h'
                  · exact htq q h'
                · exact ih _ _ _ q h
        | some v' =>
          rw [traceFromDQ_found R o ov ctx e₀ c (fuel + 1) e steps path v' qs hl hE hp]
          exact hqs
    · rw [traceFromDQ_hit R o ov ctx e₀ c (fuel + 1) e steps path v hl]
      intro q hq
      cases hq

theorem traceDQ_agrees_self (c : CurveCache) (fuel : Nat) : ∀ q ∈ (traceDQ R o ov ctx c fuel).2, q.AgreesWith R o ov := by
  intro q hq
  rcases List.mem_append.mp hq with h | h
  · exact normaliseQ_agrees_self R o ov ctx.start q h
  · exact traceFromDQ_agrees_self R o ov ctx _ c fuel _ 0 [] q h

end SelfAgreement

/-! ## The adapted tracer, its logical transcript and its underlying transcript -/

section Adapted
variable (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
  (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (R' : StoredArcState) (ctx : DecisionContext) (c : CurveCache) (fuel : Nat)

/-- The D-aware trace at the new record with the adapters: the reviewed tracer, instantiated. -/
noncomputable def adaptedTraceD : TraceResultD := traceD R' (rotorAdapter R o R') (visAdapter R ov R') ctx c fuel

/-- The instrumented D-aware trace at the new record with the adapters, recording the LOGICAL queries. -/
noncomputable def adaptedTraceDQ : TraceResultD × List Query := traceDQ R' (rotorAdapter R o R') (visAdapter R ov R') ctx c fuel

theorem adaptedTraceD_def : adaptedTraceD R o ov R' ctx c fuel = traceD R' (rotorAdapter R o R') (visAdapter R ov R') ctx c fuel := rfl
theorem adaptedTraceDQ_def : adaptedTraceDQ R o ov R' ctx c fuel = traceDQ R' (rotorAdapter R o R') (visAdapter R ov R') ctx c fuel := rfl

/-- **Exact projection**: the instrumented adapted trace is the adapted trace. -/
theorem adaptedTraceDQ_fst : (adaptedTraceDQ R o ov R' ctx c fuel).1 = adaptedTraceD R o ov R' ctx c fuel :=
  traceDQ_fst R' _ _ ctx c fuel

theorem adaptedTraceDQ_outcome : (adaptedTraceDQ R o ov R' ctx c fuel).1.outcome = (adaptedTraceD R o ov R' ctx c fuel).outcome := by
  rw [adaptedTraceDQ_fst]
theorem adaptedTraceDQ_path : (adaptedTraceDQ R o ov R' ctx c fuel).1.path = (adaptedTraceD R o ov R' ctx c fuel).path := by
  rw [adaptedTraceDQ_fst]
theorem adaptedTraceDQ_cache : (adaptedTraceDQ R o ov R' ctx c fuel).1.cache = (adaptedTraceD R o ov R' ctx c fuel).cache := by
  rw [adaptedTraceDQ_fst]

/-- Every logical query is lawful for the NEW record. -/
theorem adaptedTraceDQ_lawful : ∀ q ∈ (adaptedTraceDQ R o ov R' ctx c fuel).2, q.Lawful R' :=
  traceDQ_lawful R' _ _ ctx c fuel

/-- **Answer provenance**: every logical query records the adapters' own value. -/
theorem adaptedTraceDQ_agrees : ∀ q ∈ (adaptedTraceDQ R o ov R' ctx c fuel).2, q.AgreesWith R' (rotorAdapter R o R') (visAdapter R ov R') :=
  traceDQ_agrees_self R' _ _ ctx c fuel

theorem adaptedTraceDQ_answers : AnswersAdapted R o ov R' (adaptedTraceDQ R o ov R' ctx c fuel).2 (adaptedTraceDQ_lawful R o ov R' ctx c fuel) :=
  answersAdapted_of_agrees R o ov R' _ _ (adaptedTraceDQ_agrees R o ov R' ctx c fuel)

/-- The logical requests actually made by the adapted execution, in order. -/
noncomputable def adaptedRequests : List (OracleRequest R') :=
  requestsOfQueries R' (adaptedTraceDQ R o ov R' ctx c fuel).2 (adaptedTraceDQ_lawful R o ov R' ctx c fuel)

/-- **The underlying transcript**: the ordered substitution of the logical transcript. -/
noncomputable def adaptedUnderlying : List Query :=
  underlyingList R o ov R' (adaptedTraceDQ R o ov R' ctx c fuel).2 (adaptedTraceDQ_lawful R o ov R' ctx c fuel)

/-- **Ordered substitution = execution accounting**: the underlying transcript is the finite evaluator's
transcript on the requests the execution actually made. -/
theorem adaptedUnderlying_eq_eval :
    adaptedUnderlying R o ov R' ctx c fuel = (evalRequests R o ov R' (adaptedRequests R o ov R' ctx c fuel)).2 :=
  underlyingList_eq_eval R o ov R' _ _

/-- The adapter calls' values on those requests are exactly the recorded logical answers. -/
theorem adaptedRequests_values :
    (evalRequests R o ov R' (adaptedRequests R o ov R' ctx c fuel)).1 = (adaptedTraceDQ R o ov R' ctx c fuel).2.map Query.answer :=
  evalRequests_values_of_answers R o ov R' _ _ (adaptedTraceDQ_answers R o ov R' ctx c fuel)

theorem adaptedRequests_length : (adaptedRequests R o ov R' ctx c fuel).length = (adaptedTraceDQ R o ov R' ctx c fuel).2.length :=
  requestsOfQueries_length R' _ _

/-- The explicit-failure translation succeeds on the execution's own transcript. -/
theorem adaptedUnderlying_opt :
    underlyingListOpt R o ov R' (adaptedTraceDQ R o ov R' ctx c fuel).2 = some (adaptedUnderlying R o ov R' ctx c fuel) :=
  underlyingListOpt_lawful R o ov R' _ _

/-- **Lawful access in the ORIGINAL domains**: every underlying rotor question is outside `R.Material`, every
underlying visitedness question outside `R.erase.NDom`. -/
theorem adaptedUnderlying_lawful : ∀ q ∈ adaptedUnderlying R o ov R' ctx c fuel, q.Lawful R :=
  underlyingList_lawful R o ov R' _ _

/-- The underlying count is at most the logical count (events, repeated questions included). -/
theorem adaptedUnderlying_length : (adaptedUnderlying R o ov R' ctx c fuel).length ≤ (adaptedTraceDQ R o ov R' ctx c fuel).2.length :=
  underlyingList_length R o ov R' _ _

/-- The reviewed tracer bound is inherited: at most two questions per recorded state plus one. -/
theorem adaptedUnderlying_bound : (adaptedUnderlying R o ov R' ctx c fuel).length ≤ 2 * (fuel + 1) + 1 :=
  Nat.le_trans (adaptedUnderlying_length R o ov R' ctx c fuel) (transcriptD_length_le R' _ _ ctx c fuel)

theorem adaptedTraceD_path_length : (adaptedTraceD R o ov R' ctx c fuel).path.length ≤ fuel + 1 :=
  traceD_path_length R' _ _ ctx c fuel

theorem adaptedTraceD_inserted_observed (p : LatticeHalfEdge × Parity) (hp : p ∈ (adaptedTraceD R o ov R' ctx c fuel).cache.entries) :
    p ∈ c.entries ∨ (p.1 ∈ (adaptedTraceD R o ov R' ctx c fuel).path ∧ (adaptedTraceD R o ov R' ctx c fuel).outcome.value = some p.2) :=
  traceD_inserted_observed R' _ _ ctx c fuel p hp

end Adapted

/-! ## Every branch, with its underlying questions -/

section Branches
variable (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
  (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (R' : StoredArcState) (ctx : DecisionContext)

/-- The shared geometry read at the new record: nothing inside the new material. -/
theorem adapted_tile_read_material (x : Cell) (h : R'.Material x) : (lookupTileQ R' (rotorAdapter R o R') x).2 = [] :=
  lookupTileQ_material R' _ x h

/-- Outside the new material: one logical rotor question carrying the adapter's value. -/
theorem adapted_tile_read_external (x : Cell) (h : ¬ R'.Material x) :
    (lookupTileQ R' (rotorAdapter R o R') x).2 = [.rotor x (rotorAdapter R o R' ⟨x, h⟩)] :=
  lookupTileQ_oracle R' _ x h

/-- Its underlying questions: none inside the new material; the adapter's outside it — none at a cell of the
OLD material, the actual rotor question otherwise. -/
theorem adapted_tile_read_underlying (x : Cell) (hl : ∀ q ∈ (lookupTileQ R' (rotorAdapter R o R') x).2, q.Lawful R') :
    underlyingList R o ov R' (lookupTileQ R' (rotorAdapter R o R') x).2 hl =
      if h : R'.Material x then [] else (rotorAdapterQ R o R' ⟨x, h⟩).2 := by
  by_cases h : R'.Material x
  · simp only [h, ↓reduceDIte]
    exact underlyingList_of_eq_nil R o ov R' _ (adapted_tile_read_material R o R' x h) hl
  · simp only [h, ↓reduceDIte]
    rw [underlyingList_congr R o ov R' _ [.rotor x (rotorAdapter R o R' ⟨x, h⟩)] (adapted_tile_read_external R o R' x h) hl
      (fun q hq => by rw [List.mem_singleton] at hq; subst hq; exact h), underlyingList_cons, underlyingList_nil, List.append_nil]
    rfl

theorem adapted_probe_stored (w : Cell) (k : Side) (h : R'.erase.NDom w) : (probeQ R' (visAdapter R ov R') w k).2 = [] :=
  probeQ_stored R' _ w k h

theorem adapted_probe_external (w : Cell) (k : Side) (h : ¬ R'.erase.NDom w) :
    (probeQ R' (visAdapter R ov R') w k).2 = [.vis w (visAdapter R ov R' ⟨w, h⟩)] :=
  probeQ_oracle R' _ w k h

theorem adapted_probe_underlying (w : Cell) (k : Side) (hl : ∀ q ∈ (probeQ R' (visAdapter R ov R') w k).2, q.Lawful R') :
    underlyingList R o ov R' (probeQ R' (visAdapter R ov R') w k).2 hl =
      if h : R'.erase.NDom w then [] else (visAdapterQ R ov R' ⟨w, h⟩).2 := by
  by_cases h : R'.erase.NDom w
  · simp only [h, ↓reduceDIte]
    exact underlyingList_of_eq_nil R o ov R' _ (adapted_probe_stored R ov R' w k h) hl
  · simp only [h, ↓reduceDIte]
    rw [underlyingList_congr R o ov R' _ [.vis w (visAdapter R ov R' ⟨w, h⟩)] (adapted_probe_external R ov R' w k h) hl
      (fun q hq => by rw [List.mem_singleton] at hq; subst hq; exact h), underlyingList_cons, underlyingList_nil, List.append_nil]
    rfl

/-- The adapted instrumented trace from a recorded state (the reviewed `traceFromDQ`, instantiated). -/
noncomputable def adaptedFromDQ (e₀ : LatticeHalfEdge) (c : CurveCache) (fuel : Nat) (e : LatticeHalfEdge) (steps : Nat)
    (path : List LatticeHalfEdge) : TraceResultD × List Query :=
  traceFromDQ R' (rotorAdapter R o R') (visAdapter R ov R') ctx e₀ c fuel e steps path

theorem adaptedFromDQ_lawful (e₀ : LatticeHalfEdge) (c : CurveCache) (fuel : Nat) (e : LatticeHalfEdge) (steps : Nat)
    (path : List LatticeHalfEdge) : ∀ q ∈ (adaptedFromDQ R o ov R' ctx e₀ c fuel e steps path).2, q.Lawful R' :=
  traceFromDQ_lawful R' _ _ ctx e₀ c fuel e steps path

/-- The underlying questions of the trace from a recorded state. -/
noncomputable def adaptedUnderlyingFrom (e₀ : LatticeHalfEdge) (c : CurveCache) (fuel : Nat) (e : LatticeHalfEdge) (steps : Nat)
    (path : List LatticeHalfEdge) : List Query :=
  underlyingList R o ov R' (adaptedFromDQ R o ov R' ctx e₀ c fuel e steps path).2 (adaptedFromDQ_lawful R o ov R' ctx e₀ c fuel e steps path)

/-- **Normalisation before the first cache lookup**: the logical transcript is the normalisation's questions,
then the trace from the normalised start. -/
theorem adaptedTraceDQ_transcript (c : CurveCache) (fuel : Nat) :
    (adaptedTraceDQ R o ov R' ctx c fuel).2 =
      (normaliseQ R' (rotorAdapter R o R') ctx.start).2 ++
        (adaptedFromDQ R o ov R' ctx (normaliseQ R' (rotorAdapter R o R') ctx.start).1 c fuel
          (normaliseQ R' (rotorAdapter R o R') ctx.start).1 0 []).2 := rfl

theorem adaptedUnderlying_split (c : CurveCache) (fuel : Nat) :
    adaptedUnderlying R o ov R' ctx c fuel =
      underlyingList R o ov R' (normaliseQ R' (rotorAdapter R o R') ctx.start).2 (normaliseQ_lawful R' _ ctx.start) ++
        adaptedUnderlyingFrom R o ov R' ctx (normaliseQ R' (rotorAdapter R o R') ctx.start).1 c fuel
          (normaliseQ R' (rotorAdapter R o R') ctx.start).1 0 [] :=
  underlyingList_of_eq_append R o ov R' _ _ _ (adaptedTraceDQ_transcript R o ov R' ctx c fuel) _ _ _

/-- The normalisation makes at most one underlying question. -/
theorem adapted_normalisation_length :
    (underlyingList R o ov R' (normaliseQ R' (rotorAdapter R o R') ctx.start).2 (normaliseQ_lawful R' _ ctx.start)).length ≤ 1 :=
  Nat.le_trans (underlyingList_length R o ov R' _ _) (normaliseQ_length R' _ ctx.start)

/-- **Immediate cache hit**: the raw outcome is the hit at the normalised start and the logical transcript is
the normalisation's alone (the reviewed `traceDQ_hit_first`). -/
theorem adaptedTraceDQ_hit_first (c : CurveCache) (fuel : Nat) (v : Parity)
    (hl : c.lookup (normalise R' (rotorAdapter R o R') ctx.start) = some v) :
    (adaptedTraceDQ R o ov R' ctx c fuel).1.outcome = .cacheHit (normalise R' (rotorAdapter R o R') ctx.start) v ∧
      (adaptedTraceDQ R o ov R' ctx c fuel).2 = (normaliseQ R' (rotorAdapter R o R') ctx.start).2 :=
  traceDQ_hit_first R' _ _ ctx c fuel v hl

theorem adaptedUnderlying_hit_first (c : CurveCache) (fuel : Nat) (v : Parity)
    (hl : c.lookup (normalise R' (rotorAdapter R o R') ctx.start) = some v) :
    adaptedUnderlying R o ov R' ctx c fuel =
      underlyingList R o ov R' (normaliseQ R' (rotorAdapter R o R') ctx.start).2 (normaliseQ_lawful R' _ ctx.start) :=
  underlyingList_congr R o ov R' _ _ (adaptedTraceDQ_hit_first R o ov R' ctx c fuel v hl).2 _ _

variable (e₀ : LatticeHalfEdge) (c : CurveCache) (fuel : Nat) (e : LatticeHalfEdge) (steps : Nat) (path : List LatticeHalfEdge)

/-- A cache hit at a recorded state asks nothing. -/
theorem adaptedFromDQ_hit (v : Parity) (h : c.lookup e = some v) :
    adaptedFromDQ R o ov R' ctx e₀ c fuel e steps path = (⟨.cacheHit e v, e :: path, c.insert (e :: path) v⟩, []) ∧
      adaptedUnderlyingFrom R o ov R' ctx e₀ c fuel e steps path = [] :=
  ⟨traceFromDQ_hit R' _ _ ctx e₀ c fuel e steps path v h,
    underlyingList_of_eq_nil R o ov R' _ (congrArg Prod.snd (traceFromDQ_hit R' _ _ ctx e₀ c fuel e steps path v h)) _⟩

/-- E asks nothing. -/
theorem adaptedFromDQ_E (hm : c.lookup e = none) (hE : e.cell = ctx.cell ∧ e ≠ e₀) :
    adaptedFromDQ R o ov R' ctx e₀ c fuel e steps path =
        (⟨.foundDecisionAnchor e ctx.kind.eValue, e :: path, c.insert (e :: path) ctx.kind.eValue⟩, []) ∧
      adaptedUnderlyingFrom R o ov R' ctx e₀ c fuel e steps path = [] :=
  ⟨traceFromDQ_E R' _ _ ctx e₀ c fuel e steps path hm hE,
    underlyingList_of_eq_nil R o ov R' _ (congrArg Prod.snd (traceFromDQ_E R' _ _ ctx e₀ c fuel e steps path hm hE)) _⟩

/-- A core anchor: the probe's questions, and their underlying questions. -/
theorem adaptedFromDQ_found (v : Parity) (qs : List Query) (hm : c.lookup e = none) (hE : ¬ (e.cell = ctx.cell ∧ e ≠ e₀))
    (h : probeQ R' (visAdapter R ov R') e.cell e.side = (some v, qs)) (hq : ∀ q ∈ qs, q.Lawful R') :
    adaptedFromDQ R o ov R' ctx e₀ c fuel e steps path = (⟨.foundCoreAnchor e.cell e.side v, e :: path, c.insert (e :: path) v⟩, qs) ∧
      adaptedUnderlyingFrom R o ov R' ctx e₀ c fuel e steps path = underlyingList R o ov R' qs hq :=
  ⟨traceFromDQ_found R' _ _ ctx e₀ c fuel e steps path v qs hm hE h,
    underlyingList_congr R o ov R' _ qs (congrArg Prod.snd (traceFromDQ_found R' _ _ ctx e₀ c fuel e steps path v qs hm hE h)) _ hq⟩

/-- D by the state's own midpoint: the probe's questions only (no geometry read). -/
theorem adaptedFromDQ_axisSelf (qs : List Query) (hm : c.lookup e = none) (hE : ¬ (e.cell = ctx.cell ∧ e ≠ e₀))
    (h : probeQ R' (visAdapter R ov R') e.cell e.side = (none, qs)) (hs : OnMirrorLine e) (hq : ∀ q ∈ qs, q.Lawful R') :
    adaptedFromDQ R o ov R' ctx e₀ c fuel e steps path = (⟨.foundAxis e .self, e :: path, c.insert (e :: path) 0⟩, qs) ∧
      adaptedUnderlyingFrom R o ov R' ctx e₀ c fuel e steps path = underlyingList R o ov R' qs hq :=
  ⟨traceFromDQ_axisSelf R' _ _ ctx e₀ c fuel e steps path qs hm hE h hs,
    underlyingList_congr R o ov R' _ qs (congrArg Prod.snd (traceFromDQ_axisSelf R' _ _ ctx e₀ c fuel e steps path qs hm hE h hs)) _ hq⟩

/-- D by the tile mate's midpoint: the probe's questions and the shared geometry read. -/
theorem adaptedFromDQ_axisMate (qs : List Query) (hm : c.lookup e = none) (hE : ¬ (e.cell = ctx.cell ∧ e ≠ e₀))
    (h : probeQ R' (visAdapter R ov R') e.cell e.side = (none, qs)) (hs : ¬ OnMirrorLine e)
    (ht : OnMirrorLine ⟨e.cell, (lookupTileQ R' (rotorAdapter R o R') e.cell).1.mate e.side⟩)
    (hq : ∀ q ∈ qs, q.Lawful R') (ht' : ∀ q ∈ (lookupTileQ R' (rotorAdapter R o R') e.cell).2, q.Lawful R') :
    adaptedFromDQ R o ov R' ctx e₀ c fuel e steps path =
        (⟨.foundAxis e .mate, e :: path, c.insert (e :: path) 0⟩, qs ++ (lookupTileQ R' (rotorAdapter R o R') e.cell).2) ∧
      adaptedUnderlyingFrom R o ov R' ctx e₀ c fuel e steps path =
        underlyingList R o ov R' qs hq ++ underlyingList R o ov R' (lookupTileQ R' (rotorAdapter R o R') e.cell).2 ht' :=
  ⟨traceFromDQ_axisMate R' _ _ ctx e₀ c fuel e steps path qs hm hE h hs ht,
    underlyingList_of_eq_append R o ov R' _ qs _
      (congrArg Prod.snd (traceFromDQ_axisMate R' _ _ ctx e₀ c fuel e steps path qs hm hE h hs ht)) _ hq ht'⟩

/-- **Exhaustion at zero fuel**: explicit, and the questions made before termination — the probe and the
shared geometry read — are retained. -/
theorem adaptedFromDQ_zero_none (qs : List Query) (hm : c.lookup e = none) (hE : ¬ (e.cell = ctx.cell ∧ e ≠ e₀))
    (h : probeQ R' (visAdapter R ov R') e.cell e.side = (none, qs)) (hs : ¬ OnMirrorLine e)
    (ht : ¬ OnMirrorLine ⟨e.cell, (lookupTileQ R' (rotorAdapter R o R') e.cell).1.mate e.side⟩)
    (hq : ∀ q ∈ qs, q.Lawful R') (ht' : ∀ q ∈ (lookupTileQ R' (rotorAdapter R o R') e.cell).2, q.Lawful R') :
    adaptedFromDQ R o ov R' ctx e₀ c 0 e steps path =
        (⟨.exhausted e steps, e :: path, c⟩, qs ++ (lookupTileQ R' (rotorAdapter R o R') e.cell).2) ∧
      adaptedUnderlyingFrom R o ov R' ctx e₀ c 0 e steps path =
        underlyingList R o ov R' qs hq ++ underlyingList R o ov R' (lookupTileQ R' (rotorAdapter R o R') e.cell).2 ht' :=
  ⟨traceFromDQ_zero_none R' _ _ ctx e₀ c e steps path qs hm hE h hs ht,
    underlyingList_of_eq_append R o ov R' _ qs _
      (congrArg Prod.snd (traceFromDQ_zero_none R' _ _ ctx e₀ c e steps path qs hm hE h hs ht)) _ hq ht'⟩

/-- **Closure without an anchor**: the probe's questions and the shared geometry read. -/
theorem adaptedFromDQ_succ_closed (qs : List Query) (hm : c.lookup e = none) (hE : ¬ (e.cell = ctx.cell ∧ e ≠ e₀))
    (h : probeQ R' (visAdapter R ov R') e.cell e.side = (none, qs)) (hs : ¬ OnMirrorLine e)
    (ht : ¬ OnMirrorLine ⟨e.cell, (lookupTileQ R' (rotorAdapter R o R') e.cell).1.mate e.side⟩)
    (hc : cross ⟨e.cell, (lookupTileQ R' (rotorAdapter R o R') e.cell).1.mate e.side⟩ = e₀)
    (hq : ∀ q ∈ qs, q.Lawful R') (ht' : ∀ q ∈ (lookupTileQ R' (rotorAdapter R o R') e.cell).2, q.Lawful R') :
    adaptedFromDQ R o ov R' ctx e₀ c (fuel + 1) e steps path =
        (⟨.closedWithoutAnchor, e :: path, c⟩, qs ++ (lookupTileQ R' (rotorAdapter R o R') e.cell).2) ∧
      adaptedUnderlyingFrom R o ov R' ctx e₀ c (fuel + 1) e steps path =
        underlyingList R o ov R' qs hq ++ underlyingList R o ov R' (lookupTileQ R' (rotorAdapter R o R') e.cell).2 ht' :=
  ⟨traceFromDQ_succ_closed R' _ _ ctx e₀ c fuel e steps path qs hm hE h hs ht hc,
    underlyingList_of_eq_append R o ov R' _ qs _
      (congrArg Prod.snd (traceFromDQ_succ_closed R' _ _ ctx e₀ c fuel e steps path qs hm hE h hs ht hc)) _ hq ht'⟩

/-- **The continuation**: the probe's questions, the shared geometry read (the same read supplies the advance),
then the questions of the trace from the next state. -/
theorem adaptedFromDQ_succ_cont (qs : List Query) (hm : c.lookup e = none) (hE : ¬ (e.cell = ctx.cell ∧ e ≠ e₀))
    (h : probeQ R' (visAdapter R ov R') e.cell e.side = (none, qs)) (hs : ¬ OnMirrorLine e)
    (ht : ¬ OnMirrorLine ⟨e.cell, (lookupTileQ R' (rotorAdapter R o R') e.cell).1.mate e.side⟩)
    (hc : cross ⟨e.cell, (lookupTileQ R' (rotorAdapter R o R') e.cell).1.mate e.side⟩ ≠ e₀)
    (hq : ∀ q ∈ qs, q.Lawful R') (ht' : ∀ q ∈ (lookupTileQ R' (rotorAdapter R o R') e.cell).2, q.Lawful R') :
    adaptedFromDQ R o ov R' ctx e₀ c (fuel + 1) e steps path =
        ((adaptedFromDQ R o ov R' ctx e₀ c fuel (cross ⟨e.cell, (lookupTileQ R' (rotorAdapter R o R') e.cell).1.mate e.side⟩) (steps + 1) (e :: path)).1,
          qs ++ (lookupTileQ R' (rotorAdapter R o R') e.cell).2 ++
            (adaptedFromDQ R o ov R' ctx e₀ c fuel (cross ⟨e.cell, (lookupTileQ R' (rotorAdapter R o R') e.cell).1.mate e.side⟩) (steps + 1) (e :: path)).2) ∧
      adaptedUnderlyingFrom R o ov R' ctx e₀ c (fuel + 1) e steps path =
        underlyingList R o ov R' qs hq ++ underlyingList R o ov R' (lookupTileQ R' (rotorAdapter R o R') e.cell).2 ht' ++
          adaptedUnderlyingFrom R o ov R' ctx e₀ c fuel (cross ⟨e.cell, (lookupTileQ R' (rotorAdapter R o R') e.cell).1.mate e.side⟩) (steps + 1) (e :: path) := by
  have hstep := traceFromDQ_succ_cont R' _ _ ctx e₀ c fuel e steps path qs hm hE h hs ht hc
  refine ⟨hstep, ?_⟩
  have e1 : (adaptedFromDQ R o ov R' ctx e₀ c (fuel + 1) e steps path).2 =
      (qs ++ (lookupTileQ R' (rotorAdapter R o R') e.cell).2) ++
        (adaptedFromDQ R o ov R' ctx e₀ c fuel (cross ⟨e.cell, (lookupTileQ R' (rotorAdapter R o R') e.cell).1.mate e.side⟩) (steps + 1) (e :: path)).2 :=
    congrArg Prod.snd hstep
  unfold adaptedUnderlyingFrom
  rw [underlyingList_of_eq_append R o ov R' _ _ _ e1 _ (fun q hq' => (List.mem_append.mp hq').elim (hq q) (ht' q)) (adaptedFromDQ_lawful R o ov R' ctx e₀ c fuel _ (steps + 1) (e :: path)),
    underlyingList_append]

end Branches

/-! ## Underlying-footprint determinism, in order -/

section Determinism
variable (R : StoredArcState) (o o' : {c : Cell // ¬ R.Material c} → Rotor)
  (ov ov' : {u : Cell // ¬ R.erase.NDom u} → Bool) (R' : StoredArcState) (ctx : DecisionContext) (c : CurveCache) (fuel : Nat)

/-- (a) Agreement on the first execution's UNDERLYING footprint gives equal adapter answers at the logical
queries actually made. -/
theorem adapted_agrees_of_underlying (hu : ∀ q ∈ adaptedUnderlying R o ov R' ctx c fuel, q.AgreesWith R o' ov') :
    ∀ q ∈ (adaptedTraceDQ R o ov R' ctx c fuel).2, q.AgreesWith R' (rotorAdapter R o' R') (visAdapter R ov' R') :=
  agrees_of_underlying R o ov R' o' ov' _ _ (adaptedTraceDQ_answers R o ov R' ctx c fuel) hu

/-- (b) Hence the same logical execution and logical transcript (the reviewed `traceDQ_det`). -/
theorem adaptedTraceDQ_det (hu : ∀ q ∈ adaptedUnderlying R o ov R' ctx c fuel, q.AgreesWith R o' ov') :
    adaptedTraceDQ R o' ov' R' ctx c fuel = adaptedTraceDQ R o ov R' ctx c fuel :=
  traceDQ_det R' _ _ _ _ ctx c fuel (adapted_agrees_of_underlying R o o' ov ov' R' ctx c fuel hu)

theorem adaptedRequests_det (hu : ∀ q ∈ adaptedUnderlying R o ov R' ctx c fuel, q.AgreesWith R o' ov') :
    adaptedRequests R o' ov' R' ctx c fuel = adaptedRequests R o ov R' ctx c fuel :=
  requestsOfQueries_congr R' _ _ (congrArg Prod.snd (adaptedTraceDQ_det R o o' ov ov' R' ctx c fuel hu)) _ _

/-- (c) Hence the same underlying transcript. -/
theorem adaptedUnderlying_det (hu : ∀ q ∈ adaptedUnderlying R o ov R' ctx c fuel, q.AgreesWith R o' ov') :
    adaptedUnderlying R o' ov' R' ctx c fuel = adaptedUnderlying R o ov R' ctx c fuel := by
  rw [adaptedUnderlying_eq_eval, adaptedUnderlying_eq_eval, adaptedRequests_det R o o' ov ov' R' ctx c fuel hu,
    evalRequests_det R o ov R' o' ov' (adaptedRequests R o ov R' ctx c fuel)
      (by rw [← adaptedUnderlying_eq_eval]; exact hu)]

/-- (d) Hence the same outcome (D witness included), observed path and cache. -/
theorem adaptedTraceD_det (hu : ∀ q ∈ adaptedUnderlying R o ov R' ctx c fuel, q.AgreesWith R o' ov') :
    adaptedTraceD R o' ov' R' ctx c fuel = adaptedTraceD R o ov R' ctx c fuel := by
  rw [← adaptedTraceDQ_fst, ← adaptedTraceDQ_fst, adaptedTraceDQ_det R o o' ov ov' R' ctx c fuel hu]

end Determinism

/-! ## Soundness at the absolute index i+2, under the local hypotheses -/

section Sound
variable {R : StoredArcState} {σ₀ : SymbolField} {i : Nat}

/-- Every recorded logical answer is the T_{i+2} value of its cell. -/
theorem adaptedTraceDQ_answer_timestamps (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (hov : VisOracleCorrect σ₀ hb i R.erase ov) (R' : StoredArcState)
    (ctx : DecisionContext) (c : CurveCache) (fuel : Nat) :
    ∀ q ∈ (adaptedTraceDQ R o ov R' ctx c fuel).2,
      (∃ x r, q = .rotor x r ∧ ¬ R'.Material x ∧ r = rotorOf ((W σ₀ (returnTime σ₀ hb.finiteRotorSupport (i + 2))).symbols x)) ∨
      (∃ u b, q = .vis u b ∧ ¬ R'.erase.NDom u ∧ b = (W σ₀ (returnTime σ₀ hb.finiteRotorSupport (i + 2))).visited u) :=
  logicalAnswer_timestamps hR hb o ho ov hov R' _ _ (adaptedTraceDQ_answers R o ov R' ctx c fuel)

/-- Every underlying answer is the T_i value of its cell, and the T_{i+2} value too. -/
theorem adaptedUnderlying_timestamps (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (hov : VisOracleCorrect σ₀ hb i R.erase ov) (R' : StoredArcState)
    (ctx : DecisionContext) (c : CurveCache) (fuel : Nat) :
    ∀ q ∈ adaptedUnderlying R o ov R' ctx c fuel,
      (∃ x r, q = .rotor x r ∧ ¬ R.Material x ∧ r = rotorOf (lapIter i σ₀ x) ∧ r = rotorOf (lapIter (i + 2) σ₀ x)) ∨
      (∃ u v, q = .vis u v ∧ ¬ R.erase.NDom u ∧ ¬ ForcedVisited R u ∧
        v = (W σ₀ (returnTime σ₀ hb.finiteRotorSupport i)).visited u ∧
        v = (W σ₀ (returnTime σ₀ hb.finiteRotorSupport (i + 2))).visited u) :=
  underlyingList_timestamps hR hb o ho ov hov R' _ _

/-- **Completeness** keeps its precise fuel premise: a period of the starting curve at T_{i+2}. -/
theorem adaptedTraceD_complete (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (R' : StoredArcState) (hR' : RealisesArcs R' σ₀ (i + 2))
    (ctx : DecisionContext) (c : CurveCache)
    (L : CurvePeriod (tiling (lapIter (i + 2) σ₀)) (normalise R' (rotorAdapter R o R') ctx.start)) (fuel : Nat)
    (hf : L.length ≤ fuel) :
    (∃ v, (adaptedTraceD R o ov R' ctx c fuel).outcome.value = some v) ∨
      (adaptedTraceD R o ov R' ctx c fuel).outcome = .closedWithoutAnchor :=
  traceD_complete hR' hb _ (rotorAdapter_correct hR hb o ho R') _ ctx c L fuel hf

theorem exists_sufficient_fuel_adapted (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (R' : StoredArcState) (hR' : RealisesArcs R' σ₀ (i + 2))
    (ctx : DecisionContext) (c : CurveCache) :
    ∃ fuel, (∃ v, (adaptedTraceD R o ov R' ctx c fuel).outcome.value = some v) ∨
      (adaptedTraceD R o ov R' ctx c fuel).outcome = .closedWithoutAnchor :=
  exists_sufficient_fuelD hR' hb _ (rotorAdapter_correct hR hb o ho R') _ ctx c

theorem adaptedTraceD_path_on_curve (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (R' : StoredArcState) (hR' : RealisesArcs R' σ₀ (i + 2))
    (ctx : DecisionContext) (c : CurveCache) (fuel : Nat) (k : LatticeHalfEdge)
    (hk : k ∈ (adaptedTraceD R o ov R' ctx c fuel).path) :
    (tiling (lapIter (i + 2) σ₀)).CurveConnected ctx.start k ∧ TruchetOrientation.isEntry k = true :=
  traceD_path_on_curve hR' hb _ (rotorAdapter_correct hR hb o ho R') _ ctx c fuel k hk

/-- **D is sound at i+2** (no oddness, no visitedness oracle, no cache premise). -/
theorem adaptedTraceD_axis_sound (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hρ : ReflInvariant σ₀)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (R' : StoredArcState) (hR' : RealisesArcs R' σ₀ (i + 2))
    (ctx : DecisionContext) (hv : ValidContext σ₀ (i + 2) ctx) (c : CurveCache) (fuel : Nat) (e' : LatticeHalfEdge) (w : AxisEnd)
    (h : (adaptedTraceD R o ov R' ctx c fuel).outcome = .foundAxis e' w) : historyParity σ₀ hb (i + 2) ctx.start = 0 :=
  traceD_axis_sound hR' hb hρ _ (rotorAdapter_correct hR hb o ho R') _ ctx hv c fuel e' w h

/-- **Every returned raw label is the actual crossing parity at the absolute index i+2** of the starting
other arc. The cache is sound AT i+2; nothing is transferred from index i. -/
theorem adaptedTraceD_value_sound (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hi : i % 2 = 1)
    (hρ : ReflInvariant σ₀) (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (hov : VisOracleCorrect σ₀ hb i R.erase ov)
    (R' : StoredArcState) (hR' : RealisesArcs R' σ₀ (i + 2)) (ctx : DecisionContext) (hv : ValidContext σ₀ (i + 2) ctx)
    (c : CurveCache) (hc : CurveCache.Sound σ₀ hb (i + 2) c) (fuel : Nat) (v : Parity)
    (h : (adaptedTraceD R o ov R' ctx c fuel).outcome.value = some v) : historyParity σ₀ hb (i + 2) ctx.start = v :=
  traceD_value_sound hR' hb (by omega) hρ _ (rotorAdapter_correct hR hb o ho R') _ (visAdapter_correct hR hb ov hov R')
    ctx hv c hc fuel v h

/-- **The decision bit**: `kind.bitOf` of the returned label, applied exactly once. -/
theorem adaptedTraceD_decision (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hi : i % 2 = 1)
    (hρ : ReflInvariant σ₀) (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (hov : VisOracleCorrect σ₀ hb i R.erase ov)
    (R' : StoredArcState) (hR' : RealisesArcs R' σ₀ (i + 2)) (ctx : DecisionContext) (hv : ValidContext σ₀ (i + 2) ctx)
    (c : CurveCache) (hc : CurveCache.Sound σ₀ hb (i + 2) c) (fuel : Nat) (v : Parity)
    (h : (adaptedTraceD R o ov R' ctx c fuel).outcome.value = some v) : decisionParity σ₀ (i + 2) ctx = ctx.kind.bitOf v :=
  traceD_decision hR' hb (by omega) hρ _ (rotorAdapter_correct hR hb o ho R') _ (visAdapter_correct hR hb ov hov R')
    ctx hv c hc fuel v h

theorem adaptedTraceD_axis_decision (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hi : i % 2 = 1)
    (hρ : ReflInvariant σ₀) (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (R' : StoredArcState) (hR' : RealisesArcs R' σ₀ (i + 2))
    (ctx : DecisionContext) (hv : ValidContext σ₀ (i + 2) ctx) (c : CurveCache) (fuel : Nat) (e' : LatticeHalfEdge) (w : AxisEnd)
    (h : (adaptedTraceD R o ov R' ctx c fuel).outcome = .foundAxis e' w) : decisionParity σ₀ (i + 2) ctx = ctx.kind.bitOf 0 :=
  traceD_axis_decision hR' hb (by omega) hρ _ (rotorAdapter_correct hR hb o ho R') _ ctx hv c fuel e' w h

/-- **The resulting cache is sound at i+2**, its keys entry representatives. -/
theorem adaptedTraceD_cache_sound (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hi : i % 2 = 1)
    (hρ : ReflInvariant σ₀) (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (hov : VisOracleCorrect σ₀ hb i R.erase ov)
    (R' : StoredArcState) (hR' : RealisesArcs R' σ₀ (i + 2)) (ctx : DecisionContext) (hv : ValidContext σ₀ (i + 2) ctx)
    (c : CurveCache) (hc : CurveCache.Sound σ₀ hb (i + 2) c) (hk : c.KeysEntry) (fuel : Nat) :
    CurveCache.Sound σ₀ hb (i + 2) (adaptedTraceD R o ov R' ctx c fuel).cache ∧ (adaptedTraceD R o ov R' ctx c fuel).cache.KeysEntry :=
  traceD_cache_sound hR' hb (by omega) hρ _ (rotorAdapter_correct hR hb o ho R') _ (visAdapter_correct hR hb ov hov R')
    ctx hv c hc hk fuel

/-! ### Empty-cache corollaries -/

theorem adaptedTraceD_value_sound_empty (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hi : i % 2 = 1)
    (hρ : ReflInvariant σ₀) (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (hov : VisOracleCorrect σ₀ hb i R.erase ov)
    (R' : StoredArcState) (hR' : RealisesArcs R' σ₀ (i + 2)) (ctx : DecisionContext) (hv : ValidContext σ₀ (i + 2) ctx)
    (fuel : Nat) (v : Parity) (h : (adaptedTraceD R o ov R' ctx CurveCache.empty fuel).outcome.value = some v) :
    historyParity σ₀ hb (i + 2) ctx.start = v :=
  adaptedTraceD_value_sound hR hb hi hρ o ho ov hov R' hR' ctx hv CurveCache.empty (CurveCache.empty_sound σ₀ hb (i + 2)) fuel v h

theorem adaptedTraceD_decision_empty (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hi : i % 2 = 1)
    (hρ : ReflInvariant σ₀) (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (hov : VisOracleCorrect σ₀ hb i R.erase ov)
    (R' : StoredArcState) (hR' : RealisesArcs R' σ₀ (i + 2)) (ctx : DecisionContext) (hv : ValidContext σ₀ (i + 2) ctx)
    (fuel : Nat) (v : Parity) (h : (adaptedTraceD R o ov R' ctx CurveCache.empty fuel).outcome.value = some v) :
    decisionParity σ₀ (i + 2) ctx = ctx.kind.bitOf v :=
  adaptedTraceD_decision hR hb hi hρ o ho ov hov R' hR' ctx hv CurveCache.empty (CurveCache.empty_sound σ₀ hb (i + 2)) fuel v h

theorem adaptedTraceD_cache_sound_empty (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hi : i % 2 = 1)
    (hρ : ReflInvariant σ₀) (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (hov : VisOracleCorrect σ₀ hb i R.erase ov)
    (R' : StoredArcState) (hR' : RealisesArcs R' σ₀ (i + 2)) (ctx : DecisionContext) (hv : ValidContext σ₀ (i + 2) ctx) (fuel : Nat) :
    CurveCache.Sound σ₀ hb (i + 2) (adaptedTraceD R o ov R' ctx CurveCache.empty fuel).cache ∧
      (adaptedTraceD R o ov R' ctx CurveCache.empty fuel).cache.KeysEntry :=
  adaptedTraceD_cache_sound hR hb hi hρ o ho ov hov R' hR' ctx hv CurveCache.empty (CurveCache.empty_sound σ₀ hb (i + 2))
    CurveCache.empty_keysEntry fuel

/-- A closed adapted trace certifies that the starting component does not meet the mirror line at T_{i+2};
a component meeting it receives a value under adequate fuel. -/
theorem adaptedTraceD_closed_not_meetsLine (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (R' : StoredArcState) (hR' : RealisesArcs R' σ₀ (i + 2))
    (ctx : DecisionContext) (c : CurveCache) (fuel : Nat)
    (h : (adaptedTraceD R o ov R' ctx c fuel).outcome = .closedWithoutAnchor) :
    ¬ MeetsLine (tiling (lapIter (i + 2) σ₀)) ctx.start :=
  traceD_closed_not_meetsLine hR' hb _ (rotorAdapter_correct hR hb o ho R') _ ctx c fuel h

end Sound

end TurmiteLean.Parity
