import TurmiteLean.Parity.ParityInput

/-!
# The completed finite fold: receipts, the combined event transcript, key persistence, the request bound and
whole-fold determinism

`foldX` runs the completed step `traceCX` over the supplied (context, budget) list from an initial cache,
threading the AUGMENTED cache, and returns per-context receipts (`ReceiptX`: the context, its budget, the
cache it was traced with, and its completed result — raw outcome, raw path, raw transcript, recorded input,
augmented cache), the final cache and the ordered combined event transcript (questions and parity inputs in
their actual order). Every receipt is the execution itself (`receiptX_exec`); its raw result and transcript
are `traceCQ` at the cache actually supplied to that step (`receiptX_raw`); the receipts align with the
supplied list (`receiptsX_align`), the threading is explicit (`receiptsX_threaded`), the combined transcript is
the ordered concatenation (`transcriptX_combined`), every question keeps the oracle-domain restrictions and
every parity input is a separate explicit event (`foldX_lawful`). `foldXFromEmpty` is the empty-cache entry
point.

Reuse and the request bound: cached-key presence persists through every later step (`foldX_key_persists`,
`foldX_key_persists_after`); at one actual return two requests emitted at distinct positions refer to distinct
components (`foldX_requests_distinct` — the earlier request labelled every entry representative of its
component, the key persisted, and the later trace could not have closed on it), and the number of requests
is bounded by the number of supplied contexts (`foldX_requests_length`). Component membership appears only in
the theorem and its proof; the runtime looks up stored keys. No claim of one traversal per curve, one
question per cell, or one bit per mirror pair.

Whole-fold determinism (`foldX_det`): for arbitrary oracle AND answer functions, agreement on the recorded
events of one complete execution (questions and parity inputs) gives the same receipts (raw results, paths,
transcripts, requests, inputs, caches), the same final cache and the same combined transcript — the cache
passed to each next context is derived from the preceding completed result. Under budgets at least the
component periods (established externally), every receipt receives a value (`foldX_complete`); exhaustion
stays explicit without that premise (`foldX_exhaustion_explicit`). Bounds count events, recorded states and
list entries (duplicates allowed): `foldX_events_length`, `foldX_path_lengths`, `foldX_cache_growth`.
-/

namespace TurmiteLean.Parity
open Classical

/-- A per-context receipt of the completed fold. -/
structure ReceiptX where
  ctx : DecisionContext
  fuel : Nat
  cacheBefore : CurveCache
  result : Completed

/-- The ordered concatenation of the receipts' events. -/
def ReceiptX.combined : List ReceiptX → List Event
  | [] => []
  | rc :: rs => rc.result.events ++ ReceiptX.combined rs

/-- The requests emitted by the receipts, in order. -/
def ReceiptX.requests : List ReceiptX → List ParityRequest
  | [] => []
  | rc :: rs => rc.result.requests ++ ReceiptX.requests rs

/-- The cache threading of the completed fold. -/
def ThreadedX : CurveCache → List ReceiptX → CurveCache → Prop
  | c, [], c' => c' = c
  | c, rc :: rs, c' => rc.cacheBefore = c ∧ ThreadedX rc.result.cache rs c'

/-- **The completed fold.** -/
noncomputable def foldX (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (a : ParityRequest → Parity) :
    List (DecisionContext × Nat) → CurveCache → List ReceiptX × CurveCache × List Event
  | [], c => ([], c, [])
  | (ctx, fuel) :: rest, c =>
    let r := traceCX R o ov a ctx c fuel
    let acc := foldX R o ov a rest r.cache
    (⟨ctx, fuel, c, r⟩ :: acc.1, acc.2.1, r.events ++ acc.2.2)

/-- The empty-cache entry point. -/
noncomputable def foldXFromEmpty (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (a : ParityRequest → Parity)
    (items : List (DecisionContext × Nat)) : List ReceiptX × CurveCache × List Event :=
  foldX R o ov a items CurveCache.empty

/-- The event budget of the completed fold: the per-step bound summed. -/
def eventBudgetX : List (DecisionContext × Nat) → Nat
  | [] => 0
  | (_, f) :: rest => (2 * (f + 1) + 2) + eventBudgetX rest

theorem mem_requests_append (l₁ l₂ : List ReceiptX) :
    ReceiptX.requests (l₁ ++ l₂) = ReceiptX.requests l₁ ++ ReceiptX.requests l₂ := by
  induction l₁ with
  | nil => rfl
  | cons rc rs ih =>
    show rc.result.requests ++ ReceiptX.requests (rs ++ l₂) = rc.result.requests ++ ReceiptX.requests rs ++ _
    rw [ih, List.append_assoc]

/-- A request of a receipt list is the recorded input of one of its receipts. -/
theorem mem_requests_iff : ∀ (rs : List ReceiptX) (req : ParityRequest),
    req ∈ ReceiptX.requests rs ↔ ∃ rc ∈ rs, ∃ v, rc.result.input = some (req, v)
  | [], req => by
    constructor
    · intro h; cases h
    · rintro ⟨rc, h, _⟩; cases h
  | rc :: rs, req => by
    show req ∈ rc.result.requests ++ ReceiptX.requests rs ↔ _
    rw [List.mem_append, Completed.mem_requests, mem_requests_iff rs req]
    constructor
    · rintro (⟨v, hv⟩ | ⟨rc', hrc', v, hv⟩)
      · exact ⟨rc, List.mem_cons_self .., v, hv⟩
      · exact ⟨rc', List.mem_cons_of_mem _ hrc', v, hv⟩
    · rintro ⟨rc', hrc', v, hv⟩
      rcases List.mem_cons.mp hrc' with h | h
      · subst h
        exact Or.inl ⟨v, hv⟩
      · exact Or.inr ⟨rc', h, v, hv⟩

theorem requests_length_le : ∀ (rs : List ReceiptX), (ReceiptX.requests rs).length ≤ rs.length
  | [] => Nat.le_refl 0
  | rc :: rs => by
    show (rc.result.requests ++ ReceiptX.requests rs).length ≤ rs.length + 1
    rw [List.length_append]
    have h1 := Completed.requests_length rc.result
    have h2 := requests_length_le rs
    omega

section Fold
variable (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
  (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (a : ParityRequest → Parity)

theorem foldX_nil (c : CurveCache) : foldX R o ov a [] c = ([], c, []) := rfl

theorem foldX_cons (ctx : DecisionContext) (fuel : Nat) (rest : List (DecisionContext × Nat)) (c : CurveCache) :
    foldX R o ov a ((ctx, fuel) :: rest) c =
      (⟨ctx, fuel, c, traceCX R o ov a ctx c fuel⟩ :: (foldX R o ov a rest (traceCX R o ov a ctx c fuel).cache).1,
        (foldX R o ov a rest (traceCX R o ov a ctx c fuel).cache).2.1,
        (traceCX R o ov a ctx c fuel).events ++ (foldX R o ov a rest (traceCX R o ov a ctx c fuel).cache).2.2) :=
  rfl

/-- Receipts align with the supplied list, duplicates included. -/
theorem receiptsX_align : ∀ (items : List (DecisionContext × Nat)) (c : CurveCache),
    (foldX R o ov a items c).1.map (fun rc => (rc.ctx, rc.fuel)) = items := by
  intro items
  induction items with
  | nil => intro c; rfl
  | cons x rest ih =>
    intro c
    obtain ⟨ctx, fuel⟩ := x
    rw [foldX_cons, List.map_cons, ih]

theorem receiptsX_length (items : List (DecisionContext × Nat)) (c : CurveCache) :
    (foldX R o ov a items c).1.length = items.length := by
  have h := congrArg List.length (receiptsX_align R o ov a items c)
  rw [List.length_map] at h
  exact h

/-- Receipts are the execution itself. -/
theorem receiptX_exec : ∀ (items : List (DecisionContext × Nat)) (c : CurveCache),
    ∀ rc ∈ (foldX R o ov a items c).1, rc.result = traceCX R o ov a rc.ctx rc.cacheBefore rc.fuel := by
  intro items
  induction items with
  | nil => intro c rc h; cases h
  | cons x rest ih =>
    intro c rc h
    obtain ⟨ctx, fuel⟩ := x
    rw [foldX_cons] at h
    rcases List.mem_cons.mp h with h | h
    · subst h
      rfl
    · exact ih _ rc h

/-- **Each raw trace receipt is `traceCQ` at the cache actually supplied to that step.** -/
theorem receiptX_raw (items : List (DecisionContext × Nat)) (c : CurveCache) :
    ∀ rc ∈ (foldX R o ov a items c).1,
      rc.result.raw = (traceCQ R o ov rc.ctx rc.cacheBefore rc.fuel).1 ∧
      rc.result.transcript = (traceCQ R o ov rc.ctx rc.cacheBefore rc.fuel).2 := by
  intro rc h
  rw [receiptX_exec R o ov a items c rc h, traceCX_raw, traceCX_transcript, traceCQ_fst]
  exact ⟨rfl, rfl⟩

theorem receiptsX_threaded : ∀ (items : List (DecisionContext × Nat)) (c : CurveCache),
    ThreadedX c (foldX R o ov a items c).1 (foldX R o ov a items c).2.1 := by
  intro items
  induction items with
  | nil => intro c; exact rfl
  | cons x rest ih =>
    intro c
    obtain ⟨ctx, fuel⟩ := x
    rw [foldX_cons]
    exact ⟨rfl, ih _⟩

/-- The combined transcript is the ordered concatenation of the receipts' events. -/
theorem transcriptX_combined : ∀ (items : List (DecisionContext × Nat)) (c : CurveCache),
    (foldX R o ov a items c).2.2 = ReceiptX.combined (foldX R o ov a items c).1 := by
  intro items
  induction items with
  | nil => intro c; rfl
  | cons x rest ih =>
    intro c
    obtain ⟨ctx, fuel⟩ := x
    rw [foldX_cons]
    show _ ++ _ = _ ++ ReceiptX.combined _
    rw [ih]

/-- **Lawful access of the whole fold**: every question keeps the oracle-domain restrictions; a parity
input is a separate explicit event. -/
theorem foldX_lawful : ∀ (items : List (DecisionContext × Nat)) (c : CurveCache),
    ∀ ev ∈ (foldX R o ov a items c).2.2, ev.Lawful R := by
  intro items
  induction items with
  | nil => intro c ev h; cases h
  | cons x rest ih =>
    intro c ev h
    obtain ⟨ctx, fuel⟩ := x
    rw [foldX_cons] at h
    rcases List.mem_append.mp h with h | h
    · exact traceCX_events_lawful R o ov a ctx c fuel ev h
    · exact ih _ ev h

/-- Every question event of the fold is a lawful question. -/
theorem foldX_queries_lawful (items : List (DecisionContext × Nat)) (c : CurveCache) (q : Query)
    (h : Event.query q ∈ (foldX R o ov a items c).2.2) : q.Lawful R :=
  foldX_lawful R o ov a items c _ h

/-- **The request bound**: at most one request per supplied context. -/
theorem foldX_requests_length (items : List (DecisionContext × Nat)) (c : CurveCache) :
    (ReceiptX.requests (foldX R o ov a items c).1).length ≤ items.length := by
  rw [← receiptsX_length R o ov a items c]
  exact requests_length_le _

/-- Combined events are bounded by the summed per-step bounds (events, not distinct cells). -/
theorem foldX_events_length : ∀ (items : List (DecisionContext × Nat)) (c : CurveCache),
    (foldX R o ov a items c).2.2.length ≤ eventBudgetX items := by
  intro items
  induction items with
  | nil => intro c; exact Nat.le_refl 0
  | cons x rest ih =>
    intro c
    obtain ⟨ctx, fuel⟩ := x
    rw [foldX_cons]
    show ((traceCX R o ov a ctx c fuel).events ++ _).length ≤ (2 * (fuel + 1) + 2) + eventBudgetX rest
    rw [List.length_append]
    have h1 := traceCX_events_length R o ov a ctx c fuel
    have h2 := ih (traceCX R o ov a ctx c fuel).cache
    omega

/-- Recorded raw path lengths: one state per unit of budget plus the start. -/
theorem foldX_path_lengths (items : List (DecisionContext × Nat)) (c : CurveCache) :
    ∀ rc ∈ (foldX R o ov a items c).1, rc.result.raw.path.length ≤ rc.fuel + 1 := by
  intro rc h
  rw [receiptX_exec R o ov a items c rc h, traceCX_raw]
  exact traceC_path_length R o ov rc.ctx rc.cacheBefore rc.fuel

/-- The augmented cache grows by at most one entry per recorded state. -/
theorem traceCX_cache_length (ctx : DecisionContext) (c : CurveCache) (fuel : Nat) :
    (traceCX R o ov a ctx c fuel).cache.entries.length ≤ c.entries.length + fuel + 1 := by
  by_cases h : (traceC R o ov ctx c fuel).outcome = .closedWithoutAnchor
  · rw [traceCX_cache_closed R o ov a ctx c fuel h]
    show (List.map _ _ ++ c.entries).length ≤ _
    rw [List.length_append, List.length_map]
    have := traceC_path_length R o ov ctx c fuel
    omega
  · rw [traceCX_cache_open R o ov a ctx c fuel h]
    exact traceC_cache_length R o ov ctx c fuel

/-- Cache growth, counting list entries (duplicates allowed). -/
theorem foldX_cache_growth : ∀ (items : List (DecisionContext × Nat)) (c : CurveCache),
    (foldX R o ov a items c).2.1.entries.length ≤ c.entries.length + keyBudget items := by
  intro items
  induction items with
  | nil => intro c; show c.entries.length ≤ c.entries.length + 0; omega
  | cons x rest ih =>
    intro c
    obtain ⟨ctx, fuel⟩ := x
    rw [foldX_cons]
    show (foldX R o ov a rest (traceCX R o ov a ctx c fuel).cache).2.1.entries.length ≤
      c.entries.length + ((fuel + 1) + keyBudget rest)
    have h1 := ih (traceCX R o ov a ctx c fuel).cache
    have h2 := traceCX_cache_length R o ov a ctx c fuel
    omega

/-! ### Cached-key persistence -/

/-- A key present in the initial cache is present in the cache of every receipt and in the final cache. -/
theorem foldX_key_persists : ∀ (items : List (DecisionContext × Nat)) (c : CurveCache) (k : LatticeHalfEdge),
    (∃ v, c.lookup k = some v) →
    (∀ rc ∈ (foldX R o ov a items c).1, ∃ v, rc.cacheBefore.lookup k = some v) ∧
    ∃ v, (foldX R o ov a items c).2.1.lookup k = some v := by
  intro items
  induction items with
  | nil => intro c k hk; exact ⟨fun rc h => (by cases h), hk⟩
  | cons x rest ih =>
    intro c k hk
    obtain ⟨ctx, fuel⟩ := x
    rw [foldX_cons]
    have hk' := traceCX_preserves_key R o ov a ctx c fuel k hk
    obtain ⟨ih1, ih2⟩ := ih (traceCX R o ov a ctx c fuel).cache k hk'
    refine ⟨?_, ih2⟩
    intro rc h
    rcases List.mem_cons.mp h with h | h
    · subst h
      exact hk
    · exact ih1 rc h

/-- A key present in the cache a receipt leaves is present in the cache every later receipt receives. -/
theorem foldX_key_persists_after : ∀ (items : List (DecisionContext × Nat)) (c : CurveCache) (j j' : Nat)
    (rc rc' : ReceiptX) (k : LatticeHalfEdge), j < j' →
    (foldX R o ov a items c).1[j]? = some rc → (foldX R o ov a items c).1[j']? = some rc' →
    (∃ v, rc.result.cache.lookup k = some v) → ∃ v', rc'.cacheBefore.lookup k = some v' := by
  intro items
  induction items with
  | nil =>
    intro c j j' rc rc' k _ hj _ _
    have h' : ([] : List ReceiptX)[j]? = some rc := hj
    rw [List.getElem?_nil] at h'
    cases h'
  | cons x rest ih =>
    intro c j j' rc rc' k hjj hj hj' hk
    obtain ⟨ctx, fuel⟩ := x
    rw [foldX_cons] at hj hj'
    cases j' with
    | zero => exact absurd hjj (Nat.not_lt_zero _)
    | succ j' =>
      rw [List.getElem?_cons_succ] at hj'
      cases j with
      | zero =>
        rw [List.getElem?_cons_zero] at hj
        cases hj
        have hmem := mem_of_getElemOpt _ _ _ hj'
        exact (foldX_key_persists R o ov a rest _ k hk).1 rc' hmem
      | succ j =>
        rw [List.getElem?_cons_succ] at hj
        exact ih _ j j' rc rc' k (by omega) hj hj' hk

/-! ### Completion under adequate budgets; exhaustion stays explicit -/

/-- Exhaustion is explicit and requests nothing, without any budget premise. -/
theorem foldX_exhaustion_explicit (items : List (DecisionContext × Nat)) (c : CurveCache) :
    ∀ rc ∈ (foldX R o ov a items c).1, ∀ (e : LatticeHalfEdge) (s : Nat),
      rc.result.raw.outcome = .exhausted e s →
      rc.result.input = none ∧ rc.result.value = none ∧ rc.result.cache = rc.cacheBefore := by
  intro rc h e s hex
  rw [receiptX_exec R o ov a items c rc h] at hex ⊢
  rw [traceCX_raw] at hex
  exact traceCX_exhausted R o ov a rc.ctx rc.cacheBefore rc.fuel e s hex

end Fold

/-! ## Whole-fold determinism for arbitrary oracle and answer functions -/

section Determinism
variable (R : StoredArcState) (o o' : {c : Cell // ¬ R.Material c} → Rotor)
  (ov ov' : {u : Cell // ¬ R.erase.NDom u} → Bool) (a a' : ParityRequest → Parity)

/-- **Whole-fold determinism.** With the same record, supplied list and initial cache, oracle and answer
functions returning the recorded answers on the recorded events of one complete execution give the same
receipts, final cache and combined transcript; the cache passed to each next context is derived from the
preceding completed result. -/
theorem foldX_det : ∀ (items : List (DecisionContext × Nat)) (c : CurveCache),
    (∀ ev ∈ (foldX R o ov a items c).2.2, ev.AgreesWith R o' ov' a') →
    foldX R o' ov' a' items c = foldX R o ov a items c := by
  intro items
  induction items with
  | nil => intro c _; rfl
  | cons x rest ih =>
    intro c h
    obtain ⟨ctx, fuel⟩ := x
    rw [foldX_cons] at h
    have hhead : ∀ ev ∈ (traceCX R o ov a ctx c fuel).events, ev.AgreesWith R o' ov' a' :=
      fun ev hev => h ev (List.mem_append.mpr (Or.inl hev))
    have hrest : ∀ ev ∈ (foldX R o ov a rest (traceCX R o ov a ctx c fuel).cache).2.2,
        ev.AgreesWith R o' ov' a' :=
      fun ev hev => h ev (List.mem_append.mpr (Or.inr hev))
    have hdet := traceCX_det R o o' ov ov' a a' ctx c fuel hhead
    rw [foldX_cons, foldX_cons, hdet, ih _ hrest]

end Determinism

/-! ## At an actual return: completion and distinct components -/

section Actual
variable {R : StoredArcState} {σ₀ : SymbolField} {i : Nat}

/-- **Completion.** Under budgets at least the component periods of the normalised starts (established
externally), every supplied context receives a value: a raw value, or the supplied answer after a closure. -/
theorem foldX_complete (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (a : ParityRequest → Parity)
    (items : List (DecisionContext × Nat)) (c : CurveCache)
    (hbudget : ∀ x ∈ items, ∃ L : CurvePeriod (tiling (lapIter i σ₀)) (normalise R o x.1.start), L.length ≤ x.2) :
    ∀ rc ∈ (foldX R o ov a items c).1, ∃ v, rc.result.value = some v := by
  intro rc h
  have hitem : (rc.ctx, rc.fuel) ∈ items := by
    rw [← receiptsX_align R o ov a items c]
    exact List.mem_map.mpr ⟨rc, h, rfl⟩
  obtain ⟨L, hL⟩ := hbudget (rc.ctx, rc.fuel) hitem
  rw [receiptX_exec R o ov a items c rc h]
  rcases traceC_complete hR hb o ho ov rc.ctx rc.cacheBefore L rc.fuel hL with ⟨v, hv⟩ | hcl
  · have hne : (traceC R o ov rc.ctx rc.cacheBefore rc.fuel).outcome ≠ .closedWithoutAnchor := by
      intro h'
      rw [h'] at hv
      cases hv
    rw [traceCX_value_open R o ov a rc.ctx rc.cacheBefore rc.fuel hne]
    exact ⟨v, hv⟩
  · rw [traceCX_value_closed R o ov a rc.ctx rc.cacheBefore rc.fuel hcl]
    exact ⟨_, rfl⟩

/-- **Distinct request positions refer to distinct components.** At one actual return with a correct rotor
oracle, two requests emitted by receipts at positions j < j' have entries on different T_i components: the
earlier request's answer labelled every entry representative of its component, the label persisted to the
later step's cache, and a trace that closes misses the cache at its own start. -/
theorem foldX_requests_distinct (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (a : ParityRequest → Parity)
    (items : List (DecisionContext × Nat)) (c : CurveCache) (j j' : Nat) (hjj : j < j') (rc rc' : ReceiptX)
    (hj : (foldX R o ov a items c).1[j]? = some rc) (hj' : (foldX R o ov a items c).1[j']? = some rc')
    (req req' : ParityRequest) (v v' : Parity) (hin : rc.result.input = some (req, v))
    (hin' : rc'.result.input = some (req', v')) :
    ¬ (tiling (lapIter i σ₀)).CurveConnected req.entry req'.entry := by
  intro hconn
  have hexec := receiptX_exec R o ov a items c rc (mem_of_getElemOpt _ _ _ hj)
  have hexec' := receiptX_exec R o ov a items c rc' (mem_of_getElemOpt _ _ _ hj')
  rw [hexec] at hin
  rw [hexec'] at hin'
  obtain ⟨hc', he', _, _⟩ := traceCX_input_some R o ov a rc'.ctx rc'.cacheBefore rc'.fuel req' v' hin'
  obtain ⟨_, he, _, _⟩ := traceCX_input_some R o ov a rc.ctx rc.cacheBefore rc.fuel req v hin
  have h1 : (tiling (lapIter i σ₀)).CurveConnected rc.ctx.start req.entry := by
    rw [he]
    exact normalise_connected_actual hR hb o ho rc.ctx.start
  have h2 : (tiling (lapIter i σ₀)).CurveConnected rc.ctx.start req'.entry :=
    (tiling (lapIter i σ₀)).curveGraph.connected_trans h1 hconn
  have hq : TruchetOrientation.isEntry req'.entry = true := by
    rw [he']
    exact normalise_entry R o rc'.ctx.start
  have hlab : (traceCX R o ov a rc.ctx rc.cacheBefore rc.fuel).cache.lookup req'.entry = some v :=
    traceCX_closed_labels hR hb o ho ov a rc.ctx rc.cacheBefore rc.fuel req v hin req'.entry hq h2
  have hpres : ∃ w, rc'.cacheBefore.lookup req'.entry = some w :=
    foldX_key_persists_after R o ov a items c j j' rc rc' req'.entry hjj hj hj' ⟨v, by rw [hexec]; exact hlab⟩
  obtain ⟨m, hm0, _, _, hinv⟩ := closed_periodC R o ov rc'.ctx (normalise R o rc'.ctx.start) rc'.cacheBefore
    rc'.fuel (normalise R o rc'.ctx.start) 0 [] hc'
  have hmiss : rc'.cacheBefore.lookup req'.entry = none := by
    rw [he']
    exact (hinv 0 hm0).1
  obtain ⟨w, hw⟩ := hpres
  rw [hw] at hmiss
  cases hmiss

/-- Consequently two requests at distinct positions have distinct entries. -/
theorem foldX_requests_distinct_entries (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (a : ParityRequest → Parity)
    (items : List (DecisionContext × Nat)) (c : CurveCache) (j j' : Nat) (hjj : j < j') (rc rc' : ReceiptX)
    (hj : (foldX R o ov a items c).1[j]? = some rc) (hj' : (foldX R o ov a items c).1[j']? = some rc')
    (req req' : ParityRequest) (v v' : Parity) (hin : rc.result.input = some (req, v))
    (hin' : rc'.result.input = some (req', v')) : req.entry ≠ req'.entry := by
  intro heq
  apply foldX_requests_distinct hR hb o ho ov a items c j j' hjj rc rc' hj hj' req req' v v' hin hin'
  rw [heq]
  exact (tiling (lapIter i σ₀)).curveGraph.connected_power _ 0

end Actual

end TurmiteLean.Parity
