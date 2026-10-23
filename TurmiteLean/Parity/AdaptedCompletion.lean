import TurmiteLean.Parity.AdaptedTracing

/-!
# One conditional completion step at the new record with the re-entry adapters

`adaptedTraceDX R o ov R′ a ctx c fuel := traceDX R′ (rotorAdapter R o R′) (visAdapter R ov R′) a ctx c fuel`:
the reviewed completed D-aware step, instantiated. It retains the raw result (`adaptedTraceDX_raw`: the adapted
trace), the logical transcript (`adaptedTraceDX_transcript`), the recorded parity input and the augmented
cache; `adaptedUnderlyingEvents` exposes separately the underlying query events (the ordered substitution of
the logical transcript) followed by the parity-input event unchanged, in its original (last) position — it IS
the translation of the logical event list (`adaptedUnderlyingEvents_eq_translate`). Geometry/visitedness
answers (`Event.query`) stay distinct from external crossing-label inputs (`Event.input`:
`mem_adaptedUnderlyingEvents_query`, `mem_adaptedUnderlyingEvents_input`).

Proved, for arbitrary data: a residual request arises only from closure without an anchor
(`adaptedTraceDX_input_closed`, `adaptedTraceDX_input_none`, `adaptedTraceDX_request_iff`); exhaustion
emits no request, returns no value, leaves the cache unchanged and retains its questions
(`adaptedTraceDX_exhausted`, `adaptedTraceDX_exhausted_events`); D returns its established label 0 without a
request (`adaptedTraceDX_axis`); a supplied label is inserted only at the reviewed recorded keys — the keys
of the recorded closed path (`adaptedTraceDX_cache_closed`, `adaptedTraceDX_inserted`); the input retains its
value, provenance and order (`adaptedTraceDX_input_some`: the request is the normalised start with the
recorded path and the value the answer function's; `adaptedUnderlyingEvents_input_last`,
`adaptedUnderlyingEvents_input_iff`); lawful domains and bounds (`adaptedUnderlyingEvents_lawful`,
`adaptedUnderlyingEvents_length`, `adaptedUnderlyingEvents_bound`); and **completion-step determinism**
from agreement on the underlying questions and on the parity inputs actually emitted
(`adaptedTraceDX_det`, `adaptedTraceDX_det_events`).

**Soundness at the absolute index i+2** (local hypotheses; the answer function describes crossing labels at
the NEW index i+2, `AnswerCorrect σ₀ hb (i + 2)`, scoped to the requests actually emitted; the cache sound AT
i+2): `adaptedTraceDX_sound`, `adaptedTraceDX_sound_on` (`AnswersCorrectOn` on `.requests`), the empty-cache
corollary, closed-path labelling (`adaptedTraceDX_closed_labels`), D's label from the axis theorem alone
(`adaptedTraceDX_axis_history`), and the mirror-line facts. No earlier answer function or cached label is
reused without a proved relation: the index is i+2 throughout.

**Authentic hand-off corollaries**: the handed state's realisation and adapter correctness are DERIVED through
`handoff_actual` (never assumed): the adapted trace and the adapted completion step at the handed state are
sound at i+2 (`handoff_adaptedTraceD_sound`, `handoff_adaptedTraceDX_sound`). **Authentic determinism**: when
R′ is the handed state of the public composition, equality of the upstream assembly outputs is derived first
from the reviewed footprint theorem `assemble_det` — so the two hand-offs carry the SAME payload — and then
the adapted executions at the two handed states coincide under agreement on the adapted trace's underlying
footprint (`handoff_adaptedTraceDQ_det`, `handoff_adaptedTraceDX_det`); `handoff_state_ext` alone fixes
nothing about a payload generated under other upstream oracles.

The original start σ₀, the original visited history and the absolute return index i+2 are kept throughout;
nothing restarts the history. Deferred, by instruction: finite-fold integration, schedule/vector transport
through the adapters, automatic next-stage contexts, a second pipeline, iteration, joint cache/vector
integration, automatic budgets, extraction, residual elimination, Addendum 4.
-/

namespace TurmiteLean.Parity
open Classical

theorem underlyingEvents_congr (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (R' : StoredArcState) (evs evs' : List Event) (e : evs = evs')
    (h : ∀ ev ∈ evs, ev.Lawful R') (h' : ∀ ev ∈ evs', ev.Lawful R') :
    underlyingEvents R o ov R' evs h = underlyingEvents R o ov R' evs' h' := by
  subst e
  rfl

section Completed
variable (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
  (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (R' : StoredArcState) (a : ParityRequest → Parity)
  (ctx : DecisionContext) (c : CurveCache) (fuel : Nat)

/-- The completed D-aware step at the new record with the adapters: the reviewed `traceDX`, instantiated. -/
noncomputable def adaptedTraceDX : CompletedD := traceDX R' (rotorAdapter R o R') (visAdapter R ov R') a ctx c fuel

theorem adaptedTraceDX_def : adaptedTraceDX R o ov R' a ctx c fuel = traceDX R' (rotorAdapter R o R') (visAdapter R ov R') a ctx c fuel := rfl

/-- The raw result is retained: the adapted trace. -/
theorem adaptedTraceDX_raw : (adaptedTraceDX R o ov R' a ctx c fuel).raw = adaptedTraceD R o ov R' ctx c fuel :=
  traceDX_raw R' _ _ a ctx c fuel

/-- The logical transcript is retained. -/
theorem adaptedTraceDX_transcript : (adaptedTraceDX R o ov R' a ctx c fuel).transcript = (adaptedTraceDQ R o ov R' ctx c fuel).2 :=
  traceDX_transcript R' _ _ a ctx c fuel

theorem adaptedTraceDX_transcript_lawful : ∀ q ∈ (adaptedTraceDX R o ov R' a ctx c fuel).transcript, q.Lawful R' := by
  rw [adaptedTraceDX_transcript]
  exact adaptedTraceDQ_lawful R o ov R' ctx c fuel

/-- The logical events: the logical questions, then the input if any (lawful for the NEW record). -/
theorem adaptedTraceDX_events :
    (adaptedTraceDX R o ov R' a ctx c fuel).events =
      (adaptedTraceDQ R o ov R' ctx c fuel).2.map Event.query ++ inputEvents (adaptedTraceDX R o ov R' a ctx c fuel).input :=
  traceDX_events R' _ _ a ctx c fuel

theorem adaptedTraceDX_events_lawful' : ∀ ev ∈ (adaptedTraceDX R o ov R' a ctx c fuel).events, ev.Lawful R' :=
  traceDX_events_lawful R' _ _ a ctx c fuel

theorem adaptedTraceDX_events_length : (adaptedTraceDX R o ov R' a ctx c fuel).events.length ≤ 2 * (fuel + 1) + 2 :=
  traceDX_events_length R' _ _ a ctx c fuel

theorem adaptedTraceDX_requests_length : (adaptedTraceDX R o ov R' a ctx c fuel).requests.length ≤ 1 :=
  traceDX_requests_length R' _ _ a ctx c fuel

/-! ### The underlying event list -/

/-- The underlying events of the completed step: the underlying questions (as events), then the parity input
unchanged, in its original position. -/
noncomputable def adaptedUnderlyingEvents : List Event :=
  (adaptedUnderlying R o ov R' ctx c fuel).map Event.query ++ inputEvents (adaptedTraceDX R o ov R' a ctx c fuel).input

/-- **It is the translation of the logical event list**: questions substituted in order, the input kept. -/
theorem adaptedUnderlyingEvents_eq_translate :
    adaptedUnderlyingEvents R o ov R' a ctx c fuel =
      underlyingEvents R o ov R' (adaptedTraceDX R o ov R' a ctx c fuel).events (adaptedTraceDX_events_lawful' R o ov R' a ctx c fuel) := by
  have e := adaptedTraceDX_events R o ov R' a ctx c fuel
  rw [underlyingEvents_congr R o ov R' _ _ e _ (fun ev hev => adaptedTraceDX_events_lawful' R o ov R' a ctx c fuel ev (by rw [e]; exact hev)),
    underlyingEvents_queries_input R o ov R' _ _ _ (adaptedTraceDQ_lawful R o ov R' ctx c fuel)]
  rfl

/-- **Lawful access in the ORIGINAL domains**; a parity input is a separate explicit event. -/
theorem adaptedUnderlyingEvents_lawful : ∀ ev ∈ adaptedUnderlyingEvents R o ov R' a ctx c fuel, ev.Lawful R := by
  intro ev hev
  unfold adaptedUnderlyingEvents at hev
  rw [List.mem_append, List.mem_map] at hev
  rcases hev with ⟨q, hq, rfl⟩ | h
  · exact adaptedUnderlying_lawful R o ov R' ctx c fuel q hq
  · exact inputEvents_lawful R _ ev h

theorem adaptedUnderlyingEvents_length :
    (adaptedUnderlyingEvents R o ov R' a ctx c fuel).length ≤ (adaptedTraceDQ R o ov R' ctx c fuel).2.length + 1 := by
  unfold adaptedUnderlyingEvents
  rw [List.length_append, List.length_map]
  have h1 := adaptedUnderlying_length R o ov R' ctx c fuel
  have h2 := inputEvents_length (adaptedTraceDX R o ov R' a ctx c fuel).input
  omega

/-- The reviewed completion bound is inherited (events, repeated questions included). -/
theorem adaptedUnderlyingEvents_bound : (adaptedUnderlyingEvents R o ov R' a ctx c fuel).length ≤ 2 * (fuel + 1) + 2 := by
  have h1 := adaptedUnderlyingEvents_length R o ov R' a ctx c fuel
  have h2 : (adaptedTraceDQ R o ov R' ctx c fuel).2.length ≤ 2 * (fuel + 1) + 1 := transcriptD_length_le R' _ _ ctx c fuel
  omega

theorem mem_adaptedUnderlyingEvents_query (q : Query) :
    Event.query q ∈ adaptedUnderlyingEvents R o ov R' a ctx c fuel ↔ q ∈ adaptedUnderlying R o ov R' ctx c fuel := by
  unfold adaptedUnderlyingEvents
  rw [List.mem_append, List.mem_map]
  constructor
  · rintro (⟨q', hq', hqq⟩ | h)
    · cases hqq
      exact hq'
    · exact absurd h (query_not_mem_inputEvents _ q)
  · intro h
    exact Or.inl ⟨q, h, rfl⟩

/-- **The input event is the recorded input** — and nothing else enters as an input. -/
theorem mem_adaptedUnderlyingEvents_input (req : ParityRequest) (v : Parity) :
    Event.input req v ∈ adaptedUnderlyingEvents R o ov R' a ctx c fuel ↔ (adaptedTraceDX R o ov R' a ctx c fuel).input = some (req, v) := by
  unfold adaptedUnderlyingEvents
  rw [List.mem_append, List.mem_map]
  constructor
  · rintro (⟨q, _, hq⟩ | h)
    · cases hq
    · exact (mem_inputEvents_input _ req v).mp h
  · intro h
    exact Or.inr ((mem_inputEvents_input _ req v).mpr h)

/-- The same input events as the logical event list. -/
theorem adaptedUnderlyingEvents_input_iff (req : ParityRequest) (v : Parity) :
    Event.input req v ∈ adaptedUnderlyingEvents R o ov R' a ctx c fuel ↔ Event.input req v ∈ (adaptedTraceDX R o ov R' a ctx c fuel).events := by
  rw [mem_adaptedUnderlyingEvents_input, CompletedD.mem_events_input]

/-- **Order**: the input, when present, is the last event, after every underlying question. -/
theorem adaptedUnderlyingEvents_input_last (req : ParityRequest) (v : Parity)
    (h : (adaptedTraceDX R o ov R' a ctx c fuel).input = some (req, v)) :
    adaptedUnderlyingEvents R o ov R' a ctx c fuel = (adaptedUnderlying R o ov R' ctx c fuel).map Event.query ++ [.input req v] := by
  unfold adaptedUnderlyingEvents
  rw [h]
  rfl

theorem adaptedUnderlyingEvents_no_input (h : (adaptedTraceDX R o ov R' a ctx c fuel).input = none) :
    adaptedUnderlyingEvents R o ov R' a ctx c fuel = (adaptedUnderlying R o ov R' ctx c fuel).map Event.query := by
  unfold adaptedUnderlyingEvents
  rw [h]
  exact List.append_nil _

/-! ### The residual request and the cache -/

/-- **A residual request arises only from closure without an anchor**: the request of the raw result. -/
theorem adaptedTraceDX_input_closed (h : (adaptedTraceD R o ov R' ctx c fuel).outcome = .closedWithoutAnchor) :
    (adaptedTraceDX R o ov R' a ctx c fuel).input =
      some (⟨normalise R' (rotorAdapter R o R') ctx.start, (adaptedTraceD R o ov R' ctx c fuel).path⟩,
        a ⟨normalise R' (rotorAdapter R o R') ctx.start, (adaptedTraceD R o ov R' ctx c fuel).path⟩) :=
  traceDX_input_closed R' _ _ a ctx c fuel h

theorem adaptedTraceDX_input_none (h : (adaptedTraceD R o ov R' ctx c fuel).outcome ≠ .closedWithoutAnchor) :
    (adaptedTraceDX R o ov R' a ctx c fuel).input = none :=
  traceDX_input_none R' _ _ a ctx c fuel h

/-- **Provenance of the input**: a recorded input is the request of a closed raw result — the normalised start
with the recorded path — with the answer function's value. -/
theorem adaptedTraceDX_input_some (req : ParityRequest) (v : Parity)
    (hin : (adaptedTraceDX R o ov R' a ctx c fuel).input = some (req, v)) :
    (adaptedTraceD R o ov R' ctx c fuel).outcome = .closedWithoutAnchor ∧ req.entry = normalise R' (rotorAdapter R o R') ctx.start ∧
      req.path = (adaptedTraceD R o ov R' ctx c fuel).path ∧ v = a req :=
  traceDX_input_some R' _ _ a ctx c fuel req v hin

theorem adaptedTraceDX_request_iff :
    (∃ req v, (adaptedTraceDX R o ov R' a ctx c fuel).input = some (req, v)) ↔
      (adaptedTraceD R o ov R' ctx c fuel).outcome = .closedWithoutAnchor := by
  constructor
  · rintro ⟨req, v, hin⟩
    exact (adaptedTraceDX_input_some R o ov R' a ctx c fuel req v hin).1
  · intro h
    exact ⟨_, _, adaptedTraceDX_input_closed R o ov R' a ctx c fuel h⟩

/-- **Exhaustion emits no residual request**, returns no value and leaves the cache unchanged. -/
theorem adaptedTraceDX_exhausted (e : LatticeHalfEdge) (s : Nat)
    (h : (adaptedTraceD R o ov R' ctx c fuel).outcome = .exhausted e s) :
    (adaptedTraceDX R o ov R' a ctx c fuel).input = none ∧ (adaptedTraceDX R o ov R' a ctx c fuel).value = none ∧
      (adaptedTraceDX R o ov R' a ctx c fuel).cache = c :=
  traceDX_exhausted R' _ _ a ctx c fuel e s h

/-- **Exhaustion retains its questions**: the underlying events are exactly the underlying questions. -/
theorem adaptedTraceDX_exhausted_events (e : LatticeHalfEdge) (s : Nat)
    (h : (adaptedTraceD R o ov R' ctx c fuel).outcome = .exhausted e s) :
    adaptedUnderlyingEvents R o ov R' a ctx c fuel = (adaptedUnderlying R o ov R' ctx c fuel).map Event.query ∧
      (adaptedTraceDX R o ov R' a ctx c fuel).transcript = (adaptedTraceDQ R o ov R' ctx c fuel).2 :=
  ⟨adaptedUnderlyingEvents_no_input R o ov R' a ctx c fuel (adaptedTraceDX_exhausted R o ov R' a ctx c fuel e s h).1,
    adaptedTraceDX_transcript R o ov R' a ctx c fuel⟩

/-- **D returns its established label 0 without a residual request**, inserted at the recorded path. -/
theorem adaptedTraceDX_axis (e' : LatticeHalfEdge) (w : AxisEnd)
    (h : (adaptedTraceD R o ov R' ctx c fuel).outcome = .foundAxis e' w) :
    (adaptedTraceDX R o ov R' a ctx c fuel).input = none ∧ (adaptedTraceDX R o ov R' a ctx c fuel).value = some 0 ∧
      (adaptedTraceDX R o ov R' a ctx c fuel).cache = c.insert (adaptedTraceD R o ov R' ctx c fuel).path 0 :=
  traceDX_axis R' _ _ a ctx c fuel e' w h

theorem adaptedTraceDX_value_closed (h : (adaptedTraceD R o ov R' ctx c fuel).outcome = .closedWithoutAnchor) :
    (adaptedTraceDX R o ov R' a ctx c fuel).value =
      some (a ⟨normalise R' (rotorAdapter R o R') ctx.start, (adaptedTraceD R o ov R' ctx c fuel).path⟩) :=
  traceDX_value_closed R' _ _ a ctx c fuel h

theorem adaptedTraceDX_value_open (h : (adaptedTraceD R o ov R' ctx c fuel).outcome ≠ .closedWithoutAnchor) :
    (adaptedTraceDX R o ov R' a ctx c fuel).value = (adaptedTraceD R o ov R' ctx c fuel).outcome.value :=
  traceDX_value_open R' _ _ a ctx c fuel h

theorem adaptedTraceDX_value_some (v : Parity) (hv : (adaptedTraceDX R o ov R' a ctx c fuel).value = some v) :
    ((adaptedTraceDX R o ov R' a ctx c fuel).input = none ∧ (adaptedTraceD R o ov R' ctx c fuel).outcome.value = some v) ∨
      ∃ req, (adaptedTraceDX R o ov R' a ctx c fuel).input = some (req, v) :=
  traceDX_value_some R' _ _ a ctx c fuel v hv

/-- **Supplied labels are inserted only at the reviewed recorded keys**: after a closure, the initial cache
with the supplied label at the keys of the recorded closed path, and nothing else. -/
theorem adaptedTraceDX_cache_closed (h : (adaptedTraceD R o ov R' ctx c fuel).outcome = .closedWithoutAnchor) :
    (adaptedTraceDX R o ov R' a ctx c fuel).cache =
      c.insert (adaptedTraceD R o ov R' ctx c fuel).path
        (a ⟨normalise R' (rotorAdapter R o R') ctx.start, (adaptedTraceD R o ov R' ctx c fuel).path⟩) :=
  traceDX_cache_closed R' _ _ a ctx c fuel h

theorem adaptedTraceDX_cache_open (h : (adaptedTraceD R o ov R' ctx c fuel).outcome ≠ .closedWithoutAnchor) :
    (adaptedTraceDX R o ov R' a ctx c fuel).cache = (adaptedTraceD R o ov R' ctx c fuel).cache :=
  traceDX_cache_open R' _ _ a ctx c fuel h

theorem adaptedTraceDX_inserted (p : LatticeHalfEdge × Parity) (hp : p ∈ (adaptedTraceDX R o ov R' a ctx c fuel).cache.entries) :
    p ∈ c.entries ∨ (p.1 ∈ (adaptedTraceD R o ov R' ctx c fuel).path ∧ (adaptedTraceDX R o ov R' a ctx c fuel).value = some p.2) :=
  traceDX_inserted R' _ _ a ctx c fuel p hp

end Completed

/-! ## Completion-step determinism -/

section Determinism
variable (R : StoredArcState) (o o' : {c : Cell // ¬ R.Material c} → Rotor)
  (ov ov' : {u : Cell // ¬ R.erase.NDom u} → Bool) (R' : StoredArcState) (a a' : ParityRequest → Parity)
  (ctx : DecisionContext) (c : CurveCache) (fuel : Nat)

/-- **Completion-step determinism** from agreement on the first execution's underlying questions and on the
parity input actually emitted: the same raw result, logical transcript, input and augmented cache. -/
theorem adaptedTraceDX_det (hu : ∀ q ∈ adaptedUnderlying R o ov R' ctx c fuel, q.AgreesWith R o' ov')
    (ha : ∀ req v, (adaptedTraceDX R o ov R' a ctx c fuel).input = some (req, v) → a' req = v) :
    adaptedTraceDX R o' ov' R' a' ctx c fuel = adaptedTraceDX R o ov R' a ctx c fuel := by
  show traceDX R' (rotorAdapter R o' R') (visAdapter R ov' R') a' ctx c fuel = traceDX R' (rotorAdapter R o R') (visAdapter R ov R') a ctx c fuel
  apply traceDX_det
  intro ev hev
  rw [traceDX_events, List.mem_append, List.mem_map] at hev
  rcases hev with ⟨q, hq, rfl⟩ | h
  · exact adapted_agrees_of_underlying R o o' ov ov' R' ctx c fuel hu q hq
  · cases hx : (traceDX R' (rotorAdapter R o R') (visAdapter R ov R') a ctx c fuel).input with
    | none =>
      rw [hx] at h
      cases h
    | some p =>
      obtain ⟨req, v⟩ := p
      rw [hx] at h
      simp only [inputEvents, List.mem_singleton] at h
      subst h
      exact ha req v hx

/-- The same from agreement on the underlying EVENT list (questions and the input). -/
theorem adaptedTraceDX_det_events (h : ∀ ev ∈ adaptedUnderlyingEvents R o ov R' a ctx c fuel, ev.AgreesWith R o' ov' a') :
    adaptedTraceDX R o' ov' R' a' ctx c fuel = adaptedTraceDX R o ov R' a ctx c fuel :=
  adaptedTraceDX_det R o o' ov ov' R' a a' ctx c fuel
    (fun q hq => h (Event.query q) ((mem_adaptedUnderlyingEvents_query R o ov R' a ctx c fuel q).mpr hq))
    (fun req v hin => h (Event.input req v) ((mem_adaptedUnderlyingEvents_input R o ov R' a ctx c fuel req v).mpr hin))

end Determinism

/-! ## Soundness at the absolute index i+2 -/

section Sound
variable {R : StoredArcState} {σ₀ : SymbolField} {i : Nat}

/-- **The completed step is sound at i+2**: with a sound cache AT i+2, a valid context at i+2 and every
emitted input correct at i+2, the augmented cache is sound at i+2 and every returned label is the actual
crossing parity at i+2, the decision bit `kind.bitOf` of it. -/
theorem adaptedTraceDX_sound (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hi : i % 2 = 1)
    (hρ : ReflInvariant σ₀) (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (hov : VisOracleCorrect σ₀ hb i R.erase ov)
    (R' : StoredArcState) (hR' : RealisesArcs R' σ₀ (i + 2)) (a : ParityRequest → Parity) (ctx : DecisionContext)
    (hv : ValidContext σ₀ (i + 2) ctx) (c : CurveCache) (hc : CurveCache.Sound σ₀ hb (i + 2) c) (hk : c.KeysEntry) (fuel : Nat)
    (ha : ∀ req v, (adaptedTraceDX R o ov R' a ctx c fuel).input = some (req, v) → AnswerCorrect σ₀ hb (i + 2) req v) :
    CurveCache.Sound σ₀ hb (i + 2) (adaptedTraceDX R o ov R' a ctx c fuel).cache ∧
      (adaptedTraceDX R o ov R' a ctx c fuel).cache.KeysEntry ∧
      ∀ v, (adaptedTraceDX R o ov R' a ctx c fuel).value = some v →
        historyParity σ₀ hb (i + 2) ctx.start = v ∧ decisionParity σ₀ (i + 2) ctx = ctx.kind.bitOf v :=
  traceDX_sound hR' hb (by omega) hρ _ (rotorAdapter_correct hR hb o ho R') _ (visAdapter_correct hR hb ov hov R')
    a ctx hv c hc hk fuel ha

/-- **Supplied-label correctness scoped to the requests actually emitted.** -/
theorem adaptedTraceDX_sound_on (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hi : i % 2 = 1)
    (hρ : ReflInvariant σ₀) (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (hov : VisOracleCorrect σ₀ hb i R.erase ov)
    (R' : StoredArcState) (hR' : RealisesArcs R' σ₀ (i + 2)) (a : ParityRequest → Parity) (ctx : DecisionContext)
    (hv : ValidContext σ₀ (i + 2) ctx) (c : CurveCache) (hc : CurveCache.Sound σ₀ hb (i + 2) c) (hk : c.KeysEntry) (fuel : Nat)
    (ha : AnswersCorrectOn σ₀ hb (i + 2) a (adaptedTraceDX R o ov R' a ctx c fuel).requests) :
    CurveCache.Sound σ₀ hb (i + 2) (adaptedTraceDX R o ov R' a ctx c fuel).cache ∧
      (adaptedTraceDX R o ov R' a ctx c fuel).cache.KeysEntry ∧
      ∀ v, (adaptedTraceDX R o ov R' a ctx c fuel).value = some v →
        historyParity σ₀ hb (i + 2) ctx.start = v ∧ decisionParity σ₀ (i + 2) ctx = ctx.kind.bitOf v := by
  apply adaptedTraceDX_sound hR hb hi hρ o ho ov hov R' hR' a ctx hv c hc hk fuel
  intro req v hin
  have hmem : req ∈ (adaptedTraceDX R o ov R' a ctx c fuel).requests := (CompletedD.mem_requests _ req).mpr ⟨v, hin⟩
  have hcorr := ha req hmem
  obtain ⟨_, _, _, hveq⟩ := adaptedTraceDX_input_some R o ov R' a ctx c fuel req v hin
  rw [hveq]
  exact hcorr

/-- Empty-cache corollary. -/
theorem adaptedTraceDX_sound_empty (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hi : i % 2 = 1)
    (hρ : ReflInvariant σ₀) (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (hov : VisOracleCorrect σ₀ hb i R.erase ov)
    (R' : StoredArcState) (hR' : RealisesArcs R' σ₀ (i + 2)) (a : ParityRequest → Parity) (ctx : DecisionContext)
    (hv : ValidContext σ₀ (i + 2) ctx) (fuel : Nat)
    (ha : AnswersCorrectOn σ₀ hb (i + 2) a (adaptedTraceDX R o ov R' a ctx CurveCache.empty fuel).requests) :
    CurveCache.Sound σ₀ hb (i + 2) (adaptedTraceDX R o ov R' a ctx CurveCache.empty fuel).cache ∧
      (adaptedTraceDX R o ov R' a ctx CurveCache.empty fuel).cache.KeysEntry ∧
      ∀ v, (adaptedTraceDX R o ov R' a ctx CurveCache.empty fuel).value = some v →
        historyParity σ₀ hb (i + 2) ctx.start = v ∧ decisionParity σ₀ (i + 2) ctx = ctx.kind.bitOf v :=
  adaptedTraceDX_sound_on hR hb hi hρ o ho ov hov R' hR' a ctx hv CurveCache.empty (CurveCache.empty_sound σ₀ hb (i + 2))
    CurveCache.empty_keysEntry fuel ha

/-- **D's label from the axis theorem alone**, with no residual request: no answer correctness, no cache premise. -/
theorem adaptedTraceDX_axis_history (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hρ : ReflInvariant σ₀)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (R' : StoredArcState) (hR' : RealisesArcs R' σ₀ (i + 2))
    (a : ParityRequest → Parity) (ctx : DecisionContext) (hv : ValidContext σ₀ (i + 2) ctx) (c : CurveCache) (fuel : Nat)
    (e' : LatticeHalfEdge) (w : AxisEnd) (h : (adaptedTraceD R o ov R' ctx c fuel).outcome = .foundAxis e' w) :
    historyParity σ₀ hb (i + 2) ctx.start = 0 ∧ (adaptedTraceDX R o ov R' a ctx c fuel).input = none ∧
      (adaptedTraceDX R o ov R' a ctx c fuel).value = some 0 :=
  ⟨adaptedTraceD_axis_sound hR hb hρ o ho ov R' hR' ctx hv c fuel e' w h,
    (adaptedTraceDX_axis R o ov R' a ctx c fuel e' w h).1, (adaptedTraceDX_axis R o ov R' a ctx c fuel e' w h).2.1⟩

/-- Insertion after a closed adapted trace labels every entry representative of the starting component at
T_{i+2}. -/
theorem adaptedTraceDX_closed_labels (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (R' : StoredArcState) (hR' : RealisesArcs R' σ₀ (i + 2))
    (a : ParityRequest → Parity) (ctx : DecisionContext) (c : CurveCache) (fuel : Nat) (req : ParityRequest) (v : Parity)
    (hin : (adaptedTraceDX R o ov R' a ctx c fuel).input = some (req, v)) (q : LatticeHalfEdge)
    (hq : TruchetOrientation.isEntry q = true) (hconn : (tiling (lapIter (i + 2) σ₀)).CurveConnected ctx.start q) :
    (adaptedTraceDX R o ov R' a ctx c fuel).cache.lookup q = some v :=
  traceDX_closed_labels hR' hb _ (rotorAdapter_correct hR hb o ho R') _ a ctx c fuel req v hin q hq hconn

/-- Every emitted request concerns a component that does not meet the mirror line at T_{i+2}. -/
theorem adaptedTraceDX_request_not_meetsLine (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (R' : StoredArcState) (hR' : RealisesArcs R' σ₀ (i + 2))
    (a : ParityRequest → Parity) (ctx : DecisionContext) (c : CurveCache) (fuel : Nat) (req : ParityRequest) (v : Parity)
    (hin : (adaptedTraceDX R o ov R' a ctx c fuel).input = some (req, v)) :
    ¬ MeetsLine (tiling (lapIter (i + 2) σ₀)) ctx.start ∧ ¬ MeetsLine (tiling (lapIter (i + 2) σ₀)) req.entry :=
  traceDX_request_not_meetsLine hR' hb _ (rotorAdapter_correct hR hb o ho R') _ a ctx c fuel req v hin

/-- A component meeting the line resolves without a request under adequate fuel (the precise fuel premise). -/
theorem adaptedTraceDX_meetsLine_no_request (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (R' : StoredArcState) (hR' : RealisesArcs R' σ₀ (i + 2))
    (a : ParityRequest → Parity) (ctx : DecisionContext) (c : CurveCache)
    (L : CurvePeriod (tiling (lapIter (i + 2) σ₀)) (normalise R' (rotorAdapter R o R') ctx.start)) (fuel : Nat)
    (hf : L.length ≤ fuel) (hmeet : MeetsLine (tiling (lapIter (i + 2) σ₀)) ctx.start) :
    (adaptedTraceDX R o ov R' a ctx c fuel).input = none ∧ ∃ v, (adaptedTraceDX R o ov R' a ctx c fuel).value = some v :=
  traceDX_meetsLine_no_request hR' hb _ (rotorAdapter_correct hR hb o ho R') _ a ctx c L fuel hf hmeet

end Sound

/-! ## The authentic hand-off: soundness and determinism derived, not assumed -/

section Handoff
variable {R : StoredArcState} {σ₀ : SymbolField} {i : Nat}

/-- **The adapted trace at the handed state is sound at i+2**: the handed state's realisation and the adapters'
correctness are derived through `handoff_actual`. -/
theorem handoff_adaptedTraceD_sound {D : List Cell} (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hi : i % 2 = 1)
    (hρ : ReflInvariant σ₀) (hD : PresentsOld R D) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ho : RotorOracleCorrect σ₀ hb i R o) (ov : {u : Cell // ¬ R.erase.NDom u} → Bool)
    (hov : VisOracleCorrect σ₀ hb i R.erase ov) (b : Fin (siteListOf R D).length → Nat)
    (hall : AllClosed (foldSites R o (siteListOf R D) b)) (b7 : Fin (node7ContextsOf R D o b).length → Nat)
    (w : Fin (cdim (scheduleD R o ov (node7Items R D o b b7))) → Parity)
    (hw : CompCorrect σ₀ hb i (scheduleD R o ov (node7Items R D o b b7)) w)
    (hbudget : ∀ x ∈ node7Items R D o b b7, ∃ L : CurvePeriod (tiling (lapIter i σ₀)) (normalise R o x.1.start), L.length ≤ x.2)
    (b9 : Fin (node9Sites R D o b ov b7 w).length → Nat) (hall9 : AllClosed (node9Run R D o b ov b7 w b9).receipts)
    (b11 : Fin (node11ContextsOf R D (node10Run R D o b ov b7 w b9)).length → Nat)
    (w11 : Fin (cdim (scheduleD R o ov (node11Items R D (node10Run R D o b ov b7 w b9) b11))) → Parity)
    (hw11 : CompCorrect σ₀ hb i (scheduleD R o ov (node11Items R D (node10Run R D o b ov b7 w b9) b11)) w11)
    (hbudget11 : ∀ x ∈ node11Items R D (node10Run R D o b ov b7 w b9) b11,
      ∃ L : CurvePeriod (tiling (lapIter i σ₀)) (normalise R o x.1.start), L.length ≤ x.2) :
    ∃ (P : TargetPayload) (hok : targetAvailable R D P = true),
      handoffOf R D o ov (assemble R D (node11RunOf R D o b ov b7 w b9 b11 w11)) =
          .handed (.assembled (node11RunOf R D o b ov b7 w b9 b11 w11) P hok) P hok (handoff R D P hok o ov) ∧
        ∀ (ctx : DecisionContext), ValidContext σ₀ (i + 2) ctx → ∀ (c : CurveCache), CurveCache.Sound σ₀ hb (i + 2) c →
          ∀ (fuel : Nat) (v : Parity), (adaptedTraceD R o ov (handoff R D P hok o ov).state ctx c fuel).outcome.value = some v →
            historyParity σ₀ hb (i + 2) ctx.start = v ∧ decisionParity σ₀ (i + 2) ctx = ctx.kind.bitOf v := by
  obtain ⟨P, hok, hout, hreal, _, _, _, _⟩ :=
    handoff_actual hR hb hi hρ hD o ho ov hov b hall b7 w hw hbudget b9 hall9 b11 w11 hw11 hbudget11
  exact ⟨P, hok, hout, fun ctx hv c hc fuel v h =>
    ⟨adaptedTraceD_value_sound hR hb hi hρ o ho ov hov _ hreal ctx hv c hc fuel v h,
      adaptedTraceD_decision hR hb hi hρ o ho ov hov _ hreal ctx hv c hc fuel v h⟩⟩

/-- **The adapted completion step at the handed state is sound at i+2**, with supplied-label correctness scoped
to the requests it actually emits. -/
theorem handoff_adaptedTraceDX_sound {D : List Cell} (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hi : i % 2 = 1)
    (hρ : ReflInvariant σ₀) (hD : PresentsOld R D) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ho : RotorOracleCorrect σ₀ hb i R o) (ov : {u : Cell // ¬ R.erase.NDom u} → Bool)
    (hov : VisOracleCorrect σ₀ hb i R.erase ov) (b : Fin (siteListOf R D).length → Nat)
    (hall : AllClosed (foldSites R o (siteListOf R D) b)) (b7 : Fin (node7ContextsOf R D o b).length → Nat)
    (w : Fin (cdim (scheduleD R o ov (node7Items R D o b b7))) → Parity)
    (hw : CompCorrect σ₀ hb i (scheduleD R o ov (node7Items R D o b b7)) w)
    (hbudget : ∀ x ∈ node7Items R D o b b7, ∃ L : CurvePeriod (tiling (lapIter i σ₀)) (normalise R o x.1.start), L.length ≤ x.2)
    (b9 : Fin (node9Sites R D o b ov b7 w).length → Nat) (hall9 : AllClosed (node9Run R D o b ov b7 w b9).receipts)
    (b11 : Fin (node11ContextsOf R D (node10Run R D o b ov b7 w b9)).length → Nat)
    (w11 : Fin (cdim (scheduleD R o ov (node11Items R D (node10Run R D o b ov b7 w b9) b11))) → Parity)
    (hw11 : CompCorrect σ₀ hb i (scheduleD R o ov (node11Items R D (node10Run R D o b ov b7 w b9) b11)) w11)
    (hbudget11 : ∀ x ∈ node11Items R D (node10Run R D o b ov b7 w b9) b11,
      ∃ L : CurvePeriod (tiling (lapIter i σ₀)) (normalise R o x.1.start), L.length ≤ x.2) :
    ∃ (P : TargetPayload) (hok : targetAvailable R D P = true),
      handoffOf R D o ov (assemble R D (node11RunOf R D o b ov b7 w b9 b11 w11)) =
          .handed (.assembled (node11RunOf R D o b ov b7 w b9 b11 w11) P hok) P hok (handoff R D P hok o ov) ∧
        ∀ (a : ParityRequest → Parity) (ctx : DecisionContext), ValidContext σ₀ (i + 2) ctx →
          ∀ (c : CurveCache), CurveCache.Sound σ₀ hb (i + 2) c → c.KeysEntry → ∀ (fuel : Nat),
            AnswersCorrectOn σ₀ hb (i + 2) a (adaptedTraceDX R o ov (handoff R D P hok o ov).state a ctx c fuel).requests →
              CurveCache.Sound σ₀ hb (i + 2) (adaptedTraceDX R o ov (handoff R D P hok o ov).state a ctx c fuel).cache ∧
                (adaptedTraceDX R o ov (handoff R D P hok o ov).state a ctx c fuel).cache.KeysEntry ∧
                ∀ v, (adaptedTraceDX R o ov (handoff R D P hok o ov).state a ctx c fuel).value = some v →
                  historyParity σ₀ hb (i + 2) ctx.start = v ∧ decisionParity σ₀ (i + 2) ctx = ctx.kind.bitOf v := by
  obtain ⟨P, hok, hout, hreal, _, _, _, _⟩ :=
    handoff_actual hR hb hi hρ hD o ho ov hov b hall b7 w hw hbudget b9 hall9 b11 w11 hw11 hbudget11
  exact ⟨P, hok, hout, fun a ctx hv c hc hk fuel ha =>
    adaptedTraceDX_sound_on hR hb hi hρ o ho ov hov _ hreal a ctx hv c hc hk fuel ha⟩

end Handoff

/-! ## Authentic determinism: the upstream assembly outputs first -/

section HandoffDet
variable (R : StoredArcState) (D : List Cell) (o o' : {c : Cell // ¬ R.Material c} → Rotor)
  (b : Fin (siteListOf R D).length → Nat) (ov ov' : {u : Cell // ¬ R.erase.NDom u} → Bool)
  (h : ∀ q ∈ (node6Q R D o b).2, q.AgreesWith R o' ov') (b7 : Fin (node7ContextsOf R D o b).length → Nat)
  (hprep : ∀ q, Event.query q ∈ node7PrepFootprint R D o b ov b7 → q.AgreesWith R o' ov')
  (w : Fin (cdim (scheduleD R o ov (node7Items R D o b b7))) → Parity)
  (hfold : ∀ ev ∈ (compressedFold R o ov (node7Items R D o b b7) w).2.2,
    ev.AgreesWith R o' ov' (decode (scheduleD R o ov (node7Items R D o b b7)) (expand (scheduleD R o ov (node7Items R D o b b7)) w)))
  (b9 : Fin (node9Sites R D o b ov b7 w).length → Nat)
  (h9 : ∀ q ∈ (node9Run R D o b ov b7 w b9).transcript, q.AgreesRotor R o')
  (h10 : ∀ q ∈ (node10Run R D o b ov b7 w b9).transcript, q.AgreesVis R ov')
  (b11 : Fin (node11ContextsOf R D (node10Run R D o b ov b7 w b9)).length → Nat)
  (hprep11 : ∀ q, Event.query q ∈ node11PrepFootprint R D o ov (node10Run R D o b ov b7 w b9) b11 → q.AgreesWith R o' ov')
  (w11 : Fin (cdim (scheduleD R o ov (node11Items R D (node10Run R D o b ov b7 w b9) b11))) → Parity)
  (hfold11 : ∀ ev ∈ (compressedFold R o ov (node11Items R D (node10Run R D o b ov b7 w b9) b11) w11).2.2,
    ev.AgreesWith R o' ov' (decode (scheduleD R o ov (node11Items R D (node10Run R D o b ov b7 w b9) b11))
      (expand (scheduleD R o ov (node11Items R D (node10Run R D o b ov b7 w b9) b11)) w11)))
include hfold h9 h10 hfold11

/-- **Authentic determinism of the adapted trace.** With the upstream footprint agreements of the reviewed
`assemble_det`, the second oracle pair's pipeline assembles the SAME output — hence the same payload and the
same handed state; with agreement on the adapted trace's underlying footprint as well, the adapted
executions at the two handed states coincide: the logical execution and transcript, the underlying
transcript, the outcome, path and cache. -/
theorem handoff_adaptedTraceDQ_det (res : Node11Result) (P : TargetPayload) (hok : targetAvailable R D P = true)
    (hout : assemble R D (node11RunOf R D o b ov b7 w b9 b11 w11) = .assembled res P hok)
    (ctx : DecisionContext) (c : CurveCache) (fuel : Nat)
    (hu : ∀ q ∈ adaptedUnderlying R o ov (handoff R D P hok o ov).state ctx c fuel, q.AgreesWith R o' ov') :
    assemble R D (node11RunOf R D o' b ov' (transportBudgets (node7_contexts_det R D o o' b ov' h) b7)
        (transportVec (node7_schedule_det R D o o' b ov ov' h b7 hprep) w)
        (transportSites (node9_sites_det R D o o' b ov ov' h b7 hprep w hfold) b9)
        (transportBudgets (node11_contexts_det R D o o' b ov ov' h b7 hprep w hfold b9 h9 h10) b11)
        (transportVec (node11_schedule_det R D o o' b ov ov' h b7 hprep w hfold b9 h9 h10 b11 hprep11) w11)) =
        .assembled res P hok ∧
      adaptedTraceDQ R o' ov' (handoff R D P hok o' ov').state ctx c fuel = adaptedTraceDQ R o ov (handoff R D P hok o ov).state ctx c fuel ∧
      adaptedUnderlying R o' ov' (handoff R D P hok o' ov').state ctx c fuel = adaptedUnderlying R o ov (handoff R D P hok o ov).state ctx c fuel ∧
      adaptedTraceD R o' ov' (handoff R D P hok o' ov').state ctx c fuel = adaptedTraceD R o ov (handoff R D P hok o ov).state ctx c fuel := by
  have hdet := (assemble_det R D o o' b ov ov' h b7 hprep w hfold b9 h9 h10 b11 hprep11 w11 hfold11).1
  exact ⟨hdet.trans hout, adaptedTraceDQ_det R o o' ov ov' _ ctx c fuel hu, adaptedUnderlying_det R o o' ov ov' _ ctx c fuel hu,
    adaptedTraceD_det R o o' ov ov' _ ctx c fuel hu⟩

/-- The same for the completed step, with agreement on the parity input actually emitted. -/
theorem handoff_adaptedTraceDX_det (res : Node11Result) (P : TargetPayload) (hok : targetAvailable R D P = true)
    (hout : assemble R D (node11RunOf R D o b ov b7 w b9 b11 w11) = .assembled res P hok)
    (a a' : ParityRequest → Parity) (ctx : DecisionContext) (c : CurveCache) (fuel : Nat)
    (hu : ∀ q ∈ adaptedUnderlying R o ov (handoff R D P hok o ov).state ctx c fuel, q.AgreesWith R o' ov')
    (ha : ∀ req v, (adaptedTraceDX R o ov (handoff R D P hok o ov).state a ctx c fuel).input = some (req, v) → a' req = v) :
    assemble R D (node11RunOf R D o' b ov' (transportBudgets (node7_contexts_det R D o o' b ov' h) b7)
        (transportVec (node7_schedule_det R D o o' b ov ov' h b7 hprep) w)
        (transportSites (node9_sites_det R D o o' b ov ov' h b7 hprep w hfold) b9)
        (transportBudgets (node11_contexts_det R D o o' b ov ov' h b7 hprep w hfold b9 h9 h10) b11)
        (transportVec (node11_schedule_det R D o o' b ov ov' h b7 hprep w hfold b9 h9 h10 b11 hprep11) w11)) =
        .assembled res P hok ∧
      adaptedTraceDX R o' ov' (handoff R D P hok o' ov').state a' ctx c fuel = adaptedTraceDX R o ov (handoff R D P hok o ov).state a ctx c fuel := by
  have hdet := (assemble_det R D o o' b ov ov' h b7 hprep w hfold b9 h9 h10 b11 hprep11 w11 hfold11).1
  exact ⟨hdet.trans hout, adaptedTraceDX_det R o o' ov ov' _ a a' ctx c fuel hu ha⟩

end HandoffDet

end TurmiteLean.Parity
