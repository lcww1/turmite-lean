import TurmiteLean.Parity.CompletionD
import TurmiteLean.Parity.CompletionFold

/-!
# The completed D-aware finite fold: receipts, the combined event transcript, key persistence, the request
population and whole-fold determinism

`foldDX` runs the completed D-aware step `traceDX` over the supplied (context, budget) list from an initial
cache, threading the AUGMENTED cache, and returns per-context receipts (`ReceiptDX`: the context, its budget,
the cache it was traced with, and its completed result — raw outcome with its D witness, raw path, raw
transcript, recorded input, augmented cache), the final cache and the ordered combined event transcript
(questions and parity inputs in their actual order). Every receipt is the execution itself
(`receiptDX_exec`); its raw result and transcript are `traceDQ` at the cache actually supplied to that step
(`receiptDX_raw`); the receipts align with the supplied list, duplicates included (`receiptsDX_align`); the
threading is explicit (`receiptsDX_threaded`); the combined transcript is the ordered concatenation
(`transcriptDX_combined`); every question keeps the oracle-domain restrictions and every parity input is a
separate explicit event (`foldDX_lawful`). `foldDXFromEmpty` is the empty-cache entry point. Bounds count
events (the normalisation question and the tile read at zero fuel included — events, not distinct cells),
recorded states and list entries: `foldDX_events_length`, `foldDX_path_lengths`, `foldDX_cache_growth`.

Reuse and the request population: cached-key presence persists through every later step
(`foldDX_key_persists`, `foldDX_key_persists_after`); at one actual return two requests emitted at distinct
positions refer to distinct components (`foldDX_requests_distinct` — the earlier request labelled every entry
representative of its component, the key persisted, and the later trace could not have closed on it — no
answer correctness enters), the number of requests is bounded by the number of supplied contexts
(`foldDX_requests_length`); **every emitted request concerns a component that does not meet the mirror line**
(`foldDX_requests_not_meetsLine`, actual geometry only), and under adequate fuel a context whose component
meets the line resolves without a request (`foldDX_meetsLine_no_request`). Nothing here projects to the
completed fold `foldX` of the C tracer: D changes values, cache contents and later requests.

Whole-fold determinism (`foldDX_det`): for arbitrary oracle AND answer functions, agreement on the recorded
events of one complete execution gives the same receipts (raw results with their D witnesses, paths,
transcripts, requests, inputs, caches), the same final cache and the same combined transcript — the cache
passed to each next context is derived from the preceding completed result. Under budgets at least the
component periods, every receipt receives a value (`foldDX_complete`); exhaustion stays explicit without that
premise (`foldDX_exhaustion_explicit`).
-/

namespace TurmiteLean.Parity
open Classical

/-- A per-context receipt of the completed D-aware fold. -/
structure ReceiptDX where
  ctx : DecisionContext
  fuel : Nat
  cacheBefore : CurveCache
  result : CompletedD

/-- The ordered concatenation of the receipts' events. -/
def ReceiptDX.combined : List ReceiptDX → List Event
  | [] => []
  | rc :: rs => rc.result.events ++ ReceiptDX.combined rs

/-- The requests emitted by the receipts, in order. -/
def ReceiptDX.requests : List ReceiptDX → List ParityRequest
  | [] => []
  | rc :: rs => rc.result.requests ++ ReceiptDX.requests rs

/-- The cache threading of the completed D-aware fold. -/
def ThreadedDX : CurveCache → List ReceiptDX → CurveCache → Prop
  | c, [], c' => c' = c
  | c, rc :: rs, c' => rc.cacheBefore = c ∧ ThreadedDX rc.result.cache rs c'

/-- **The completed D-aware fold.** -/
noncomputable def foldDX (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (a : ParityRequest → Parity) :
    List (DecisionContext × Nat) → CurveCache → List ReceiptDX × CurveCache × List Event
  | [], c => ([], c, [])
  | (ctx, fuel) :: rest, c =>
    let r := traceDX R o ov a ctx c fuel
    let acc := foldDX R o ov a rest r.cache
    (⟨ctx, fuel, c, r⟩ :: acc.1, acc.2.1, r.events ++ acc.2.2)

/-- The empty-cache entry point. -/
noncomputable def foldDXFromEmpty (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (a : ParityRequest → Parity)
    (items : List (DecisionContext × Nat)) : List ReceiptDX × CurveCache × List Event :=
  foldDX R o ov a items CurveCache.empty

theorem mem_requestsD_append (l₁ l₂ : List ReceiptDX) :
    ReceiptDX.requests (l₁ ++ l₂) = ReceiptDX.requests l₁ ++ ReceiptDX.requests l₂ := by
  induction l₁ with
  | nil => rfl
  | cons rc rs ih =>
    show rc.result.requests ++ ReceiptDX.requests (rs ++ l₂) = rc.result.requests ++ ReceiptDX.requests rs ++ _
    rw [ih, List.append_assoc]

/-- A request of a receipt list is the recorded input of one of its receipts. -/
theorem mem_requestsD_iff : ∀ (rs : List ReceiptDX) (req : ParityRequest),
    req ∈ ReceiptDX.requests rs ↔ ∃ rc ∈ rs, ∃ v, rc.result.input = some (req, v)
  | [], req => by
    constructor
    · intro h; cases h
    · rintro ⟨rc, h, _⟩; cases h
  | rc :: rs, req => by
    show req ∈ rc.result.requests ++ ReceiptDX.requests rs ↔ _
    rw [List.mem_append, CompletedD.mem_requests, mem_requestsD_iff rs req]
    constructor
    · rintro (⟨v, hv⟩ | ⟨rc', hrc', v, hv⟩)
      · exact ⟨rc, List.mem_cons_self .., v, hv⟩
      · exact ⟨rc', List.mem_cons_of_mem _ hrc', v, hv⟩
    · rintro ⟨rc', hrc', v, hv⟩
      rcases List.mem_cons.mp hrc' with h | h
      · subst h
        exact Or.inl ⟨v, hv⟩
      · exact Or.inr ⟨rc', h, v, hv⟩

theorem requestsD_length_le : ∀ (rs : List ReceiptDX), (ReceiptDX.requests rs).length ≤ rs.length
  | [] => Nat.le_refl 0
  | rc :: rs => by
    show (rc.result.requests ++ ReceiptDX.requests rs).length ≤ rs.length + 1
    rw [List.length_append]
    have h1 := CompletedD.requests_length rc.result
    have h2 := requestsD_length_le rs
    omega

section Fold
variable (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
  (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (a : ParityRequest → Parity)

theorem foldDX_nil (c : CurveCache) : foldDX R o ov a [] c = ([], c, []) := rfl

theorem foldDX_cons (ctx : DecisionContext) (fuel : Nat) (rest : List (DecisionContext × Nat)) (c : CurveCache) :
    foldDX R o ov a ((ctx, fuel) :: rest) c =
      (⟨ctx, fuel, c, traceDX R o ov a ctx c fuel⟩ :: (foldDX R o ov a rest (traceDX R o ov a ctx c fuel).cache).1,
        (foldDX R o ov a rest (traceDX R o ov a ctx c fuel).cache).2.1,
        (traceDX R o ov a ctx c fuel).events ++ (foldDX R o ov a rest (traceDX R o ov a ctx c fuel).cache).2.2) :=
  rfl

/-- Receipts align with the supplied list, duplicates included. -/
theorem receiptsDX_align : ∀ (items : List (DecisionContext × Nat)) (c : CurveCache),
    (foldDX R o ov a items c).1.map (fun rc => (rc.ctx, rc.fuel)) = items := by
  intro items
  induction items with
  | nil => intro c; rfl
  | cons x rest ih =>
    intro c
    obtain ⟨ctx, fuel⟩ := x
    rw [foldDX_cons, List.map_cons, ih]

theorem receiptsDX_length (items : List (DecisionContext × Nat)) (c : CurveCache) :
    (foldDX R o ov a items c).1.length = items.length := by
  have h := congrArg List.length (receiptsDX_align R o ov a items c)
  rw [List.length_map] at h
  exact h

/-- Receipts are the execution itself. -/
theorem receiptDX_exec : ∀ (items : List (DecisionContext × Nat)) (c : CurveCache),
    ∀ rc ∈ (foldDX R o ov a items c).1, rc.result = traceDX R o ov a rc.ctx rc.cacheBefore rc.fuel := by
  intro items
  induction items with
  | nil => intro c rc h; cases h
  | cons x rest ih =>
    intro c rc h
    obtain ⟨ctx, fuel⟩ := x
    rw [foldDX_cons] at h
    rcases List.mem_cons.mp h with h | h
    · subst h
      rfl
    · exact ih _ rc h

/-- **Each raw receipt is `traceDQ` at the cache actually supplied to that step.** -/
theorem receiptDX_raw (items : List (DecisionContext × Nat)) (c : CurveCache) :
    ∀ rc ∈ (foldDX R o ov a items c).1,
      rc.result.raw = (traceDQ R o ov rc.ctx rc.cacheBefore rc.fuel).1 ∧
      rc.result.transcript = (traceDQ R o ov rc.ctx rc.cacheBefore rc.fuel).2 := by
  intro rc h
  rw [receiptDX_exec R o ov a items c rc h, traceDX_raw, traceDX_transcript, traceDQ_fst]
  exact ⟨rfl, rfl⟩

theorem receiptsDX_threaded : ∀ (items : List (DecisionContext × Nat)) (c : CurveCache),
    ThreadedDX c (foldDX R o ov a items c).1 (foldDX R o ov a items c).2.1 := by
  intro items
  induction items with
  | nil => intro c; exact rfl
  | cons x rest ih =>
    intro c
    obtain ⟨ctx, fuel⟩ := x
    rw [foldDX_cons]
    exact ⟨rfl, ih _⟩

/-- The combined transcript is the ordered concatenation of the receipts' events. -/
theorem transcriptDX_combined : ∀ (items : List (DecisionContext × Nat)) (c : CurveCache),
    (foldDX R o ov a items c).2.2 = ReceiptDX.combined (foldDX R o ov a items c).1 := by
  intro items
  induction items with
  | nil => intro c; rfl
  | cons x rest ih =>
    intro c
    obtain ⟨ctx, fuel⟩ := x
    rw [foldDX_cons]
    show _ ++ _ = _ ++ ReceiptDX.combined _
    rw [ih]

/-- **Lawful access of the whole fold**: every question keeps the oracle-domain restrictions; a parity
input is a separate explicit event. -/
theorem foldDX_lawful : ∀ (items : List (DecisionContext × Nat)) (c : CurveCache),
    ∀ ev ∈ (foldDX R o ov a items c).2.2, ev.Lawful R := by
  intro items
  induction items with
  | nil => intro c ev h; cases h
  | cons x rest ih =>
    intro c ev h
    obtain ⟨ctx, fuel⟩ := x
    rw [foldDX_cons] at h
    rcases List.mem_append.mp h with h | h
    · exact traceDX_events_lawful R o ov a ctx c fuel ev h
    · exact ih _ ev h

/-- Every question event of the fold is a lawful question. -/
theorem foldDX_queries_lawful (items : List (DecisionContext × Nat)) (c : CurveCache) (q : Query)
    (h : Event.query q ∈ (foldDX R o ov a items c).2.2) : q.Lawful R :=
  foldDX_lawful R o ov a items c _ h

/-- **The request bound**: at most one request per supplied context. -/
theorem foldDX_requests_length (items : List (DecisionContext × Nat)) (c : CurveCache) :
    (ReceiptDX.requests (foldDX R o ov a items c).1).length ≤ items.length := by
  rw [← receiptsDX_length R o ov a items c]
  exact requestsD_length_le _

/-- Combined events are bounded by the summed per-step bounds (`eventBudgetX`: two query events per directed
state, one for the normalisation, one parity input — events, not distinct cells). -/
theorem foldDX_events_length : ∀ (items : List (DecisionContext × Nat)) (c : CurveCache),
    (foldDX R o ov a items c).2.2.length ≤ eventBudgetX items := by
  intro items
  induction items with
  | nil => intro c; exact Nat.le_refl 0
  | cons x rest ih =>
    intro c
    obtain ⟨ctx, fuel⟩ := x
    rw [foldDX_cons]
    show ((traceDX R o ov a ctx c fuel).events ++ _).length ≤ (2 * (fuel + 1) + 2) + eventBudgetX rest
    rw [List.length_append]
    have h1 := traceDX_events_length R o ov a ctx c fuel
    have h2 := ih (traceDX R o ov a ctx c fuel).cache
    omega

/-- Recorded raw path lengths: one state per unit of budget plus the start. -/
theorem foldDX_path_lengths (items : List (DecisionContext × Nat)) (c : CurveCache) :
    ∀ rc ∈ (foldDX R o ov a items c).1, rc.result.raw.path.length ≤ rc.fuel + 1 := by
  intro rc h
  rw [receiptDX_exec R o ov a items c rc h, traceDX_raw]
  exact traceD_path_length R o ov rc.ctx rc.cacheBefore rc.fuel

/-- The cache of a D-aware trace is bounded by its predecessor plus one entry per recorded state. -/
theorem traceD_cache_length (ctx : DecisionContext) (c : CurveCache) (fuel : Nat) :
    (traceD R o ov ctx c fuel).cache.entries.length ≤ c.entries.length + fuel + 1 := by
  cases hval : (traceD R o ov ctx c fuel).outcome.value with
  | none =>
    have := cache_of_noneD R o ov ctx (normalise R o ctx.start) c fuel (normalise R o ctx.start) 0 [] hval
    unfold traceD at this ⊢
    rw [this]
    omega
  | some v =>
    have hcache := cache_of_valueD R o ov ctx (normalise R o ctx.start) c fuel (normalise R o ctx.start) 0 [] v hval
    have hlen := traceD_path_length R o ov ctx c fuel
    unfold traceD at hcache hlen ⊢
    rw [hcache]
    show (List.map _ _ ++ c.entries).length ≤ _
    rw [List.length_append, List.length_map]
    omega

/-- The augmented cache grows by at most one entry per recorded state. -/
theorem traceDX_cache_length (ctx : DecisionContext) (c : CurveCache) (fuel : Nat) :
    (traceDX R o ov a ctx c fuel).cache.entries.length ≤ c.entries.length + fuel + 1 := by
  by_cases h : (traceD R o ov ctx c fuel).outcome = .closedWithoutAnchor
  · rw [traceDX_cache_closed R o ov a ctx c fuel h]
    show (List.map _ _ ++ c.entries).length ≤ _
    rw [List.length_append, List.length_map]
    have := traceD_path_length R o ov ctx c fuel
    omega
  · rw [traceDX_cache_open R o ov a ctx c fuel h]
    exact traceD_cache_length R o ov ctx c fuel

/-- Cache growth, counting list entries (duplicates allowed). -/
theorem foldDX_cache_growth : ∀ (items : List (DecisionContext × Nat)) (c : CurveCache),
    (foldDX R o ov a items c).2.1.entries.length ≤ c.entries.length + keyBudget items := by
  intro items
  induction items with
  | nil => intro c; show c.entries.length ≤ c.entries.length + 0; omega
  | cons x rest ih =>
    intro c
    obtain ⟨ctx, fuel⟩ := x
    rw [foldDX_cons]
    show (foldDX R o ov a rest (traceDX R o ov a ctx c fuel).cache).2.1.entries.length ≤
      c.entries.length + ((fuel + 1) + keyBudget rest)
    have h1 := ih (traceDX R o ov a ctx c fuel).cache
    have h2 := traceDX_cache_length R o ov a ctx c fuel
    omega

/-! ### Cached-key persistence -/

/-- A key present in the initial cache is present in the cache of every receipt and in the final cache. -/
theorem foldDX_key_persists : ∀ (items : List (DecisionContext × Nat)) (c : CurveCache) (k : LatticeHalfEdge),
    (∃ v, c.lookup k = some v) →
    (∀ rc ∈ (foldDX R o ov a items c).1, ∃ v, rc.cacheBefore.lookup k = some v) ∧
    ∃ v, (foldDX R o ov a items c).2.1.lookup k = some v := by
  intro items
  induction items with
  | nil => intro c k hk; exact ⟨fun rc h => (by cases h), hk⟩
  | cons x rest ih =>
    intro c k hk
    obtain ⟨ctx, fuel⟩ := x
    rw [foldDX_cons]
    have hk' := traceDX_preserves_key R o ov a ctx c fuel k hk
    obtain ⟨ih1, ih2⟩ := ih (traceDX R o ov a ctx c fuel).cache k hk'
    refine ⟨?_, ih2⟩
    intro rc h
    rcases List.mem_cons.mp h with h | h
    · subst h
      exact hk
    · exact ih1 rc h

/-- A key present in the cache a receipt leaves is present in the cache every later receipt receives. -/
theorem foldDX_key_persists_after : ∀ (items : List (DecisionContext × Nat)) (c : CurveCache) (j j' : Nat)
    (rc rc' : ReceiptDX) (k : LatticeHalfEdge), j < j' →
    (foldDX R o ov a items c).1[j]? = some rc → (foldDX R o ov a items c).1[j']? = some rc' →
    (∃ v, rc.result.cache.lookup k = some v) → ∃ v', rc'.cacheBefore.lookup k = some v' := by
  intro items
  induction items with
  | nil =>
    intro c j j' rc rc' k _ hj _ _
    have h' : ([] : List ReceiptDX)[j]? = some rc := hj
    rw [List.getElem?_nil] at h'
    cases h'
  | cons x rest ih =>
    intro c j j' rc rc' k hjj hj hj' hk
    obtain ⟨ctx, fuel⟩ := x
    rw [foldDX_cons] at hj hj'
    cases j' with
    | zero => exact absurd hjj (Nat.not_lt_zero _)
    | succ j' =>
      rw [List.getElem?_cons_succ] at hj'
      cases j with
      | zero =>
        rw [List.getElem?_cons_zero] at hj
        cases hj
        have hmem := mem_of_getElemOpt _ _ _ hj'
        exact (foldDX_key_persists R o ov a rest _ k hk).1 rc' hmem
      | succ j =>
        rw [List.getElem?_cons_succ] at hj
        exact ih _ j j' rc rc' k (by omega) hj hj' hk

/-! ### Exhaustion stays explicit; D requests nothing -/

/-- Exhaustion is explicit and requests nothing, without any budget premise. -/
theorem foldDX_exhaustion_explicit (items : List (DecisionContext × Nat)) (c : CurveCache) :
    ∀ rc ∈ (foldDX R o ov a items c).1, ∀ (e : LatticeHalfEdge) (s : Nat),
      rc.result.raw.outcome = .exhausted e s →
      rc.result.input = none ∧ rc.result.value = none ∧ rc.result.cache = rc.cacheBefore := by
  intro rc h e s hex
  rw [receiptDX_exec R o ov a items c rc h] at hex ⊢
  rw [traceDX_raw] at hex
  exact traceDX_exhausted R o ov a rc.ctx rc.cacheBefore rc.fuel e s hex

/-- A D outcome requests nothing and returns the label 0, inserted at its recorded path; the D state is a
directed state within the budget carrying its local endpoint witness. -/
theorem foldDX_axis_explicit (items : List (DecisionContext × Nat)) (c : CurveCache) :
    ∀ rc ∈ (foldDX R o ov a items c).1, ∀ (e' : LatticeHalfEdge) (w : AxisEnd),
      rc.result.raw.outcome = .foundAxis e' w →
      rc.result.input = none ∧ rc.result.value = some 0 ∧
      rc.result.cache = rc.cacheBefore.insert rc.result.raw.path 0 ∧
      ∃ n, n ≤ rc.fuel ∧ (lookupTiling R o).curveGraph.power n (normalise R o rc.ctx.start) = e' ∧
        rc.cacheBefore.lookup e' = none ∧ AxisWitness R o e' w := by
  intro rc h e' w hax
  rw [receiptDX_exec R o ov a items c rc h] at hax ⊢
  rw [traceDX_raw] at hax ⊢
  obtain ⟨h1, h2, h3⟩ := traceDX_axis R o ov a rc.ctx rc.cacheBefore rc.fuel e' w hax
  exact ⟨h1, h2, h3, foundAxis_stateD R o ov rc.ctx (normalise R o rc.ctx.start) rc.cacheBefore rc.fuel
    (normalise R o rc.ctx.start) 0 [] e' w hax⟩

end Fold

/-! ## Whole-fold determinism for arbitrary oracle and answer functions -/

section Determinism
variable (R : StoredArcState) (o o' : {c : Cell // ¬ R.Material c} → Rotor)
  (ov ov' : {u : Cell // ¬ R.erase.NDom u} → Bool) (a a' : ParityRequest → Parity)

/-- **Whole-fold determinism.** With the same record, supplied list and initial cache, oracle and answer
functions returning the recorded answers on the recorded events of one complete execution give the same
receipts (D witnesses included), final cache and combined transcript; the cache passed to each next context
is derived from the preceding completed result. -/
theorem foldDX_det : ∀ (items : List (DecisionContext × Nat)) (c : CurveCache),
    (∀ ev ∈ (foldDX R o ov a items c).2.2, ev.AgreesWith R o' ov' a') →
    foldDX R o' ov' a' items c = foldDX R o ov a items c := by
  intro items
  induction items with
  | nil => intro c _; rfl
  | cons x rest ih =>
    intro c h
    obtain ⟨ctx, fuel⟩ := x
    rw [foldDX_cons] at h
    have hhead : ∀ ev ∈ (traceDX R o ov a ctx c fuel).events, ev.AgreesWith R o' ov' a' :=
      fun ev hev => h ev (List.mem_append.mpr (Or.inl hev))
    have hrest : ∀ ev ∈ (foldDX R o ov a rest (traceDX R o ov a ctx c fuel).cache).2.2,
        ev.AgreesWith R o' ov' a' :=
      fun ev hev => h ev (List.mem_append.mpr (Or.inr hev))
    have hdet := traceDX_det R o o' ov ov' a a' ctx c fuel hhead
    rw [foldDX_cons, foldDX_cons, hdet, ih _ hrest]

end Determinism

/-! ## At an actual return: completion, distinct components, the request population and the line -/

section Actual
variable {R : StoredArcState} {σ₀ : SymbolField} {i : Nat}

/-- **Completion.** Under budgets at least the component periods of the normalised starts (established
externally), every supplied context receives a value: a raw value (D's 0 included), or the supplied answer
after a closure. -/
theorem foldDX_complete (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (a : ParityRequest → Parity)
    (items : List (DecisionContext × Nat)) (c : CurveCache)
    (hbudget : ∀ x ∈ items, ∃ L : CurvePeriod (tiling (lapIter i σ₀)) (normalise R o x.1.start), L.length ≤ x.2) :
    ∀ rc ∈ (foldDX R o ov a items c).1, ∃ v, rc.result.value = some v := by
  intro rc h
  have hitem : (rc.ctx, rc.fuel) ∈ items := by
    rw [← receiptsDX_align R o ov a items c]
    exact List.mem_map.mpr ⟨rc, h, rfl⟩
  obtain ⟨L, hL⟩ := hbudget (rc.ctx, rc.fuel) hitem
  rw [receiptDX_exec R o ov a items c rc h]
  rcases traceD_complete hR hb o ho ov rc.ctx rc.cacheBefore L rc.fuel hL with ⟨v, hv⟩ | hcl
  · have hne : (traceD R o ov rc.ctx rc.cacheBefore rc.fuel).outcome ≠ .closedWithoutAnchor := by
      intro h'
      rw [h'] at hv
      cases hv
    rw [traceDX_value_open R o ov a rc.ctx rc.cacheBefore rc.fuel hne]
    exact ⟨v, hv⟩
  · rw [traceDX_value_closed R o ov a rc.ctx rc.cacheBefore rc.fuel hcl]
    exact ⟨_, rfl⟩

/-- **Distinct request positions refer to distinct components.** At one actual return with a correct rotor
oracle, two requests emitted by receipts at positions j < j' have entries on different T_i components: the
earlier request's answer labelled every entry representative of its component, the label persisted to the
later step's cache, and a trace that closes misses the cache at its own start. No answer correctness enters. -/
theorem foldDX_requests_distinct (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (a : ParityRequest → Parity)
    (items : List (DecisionContext × Nat)) (c : CurveCache) (j j' : Nat) (hjj : j < j') (rc rc' : ReceiptDX)
    (hj : (foldDX R o ov a items c).1[j]? = some rc) (hj' : (foldDX R o ov a items c).1[j']? = some rc')
    (req req' : ParityRequest) (v v' : Parity) (hin : rc.result.input = some (req, v))
    (hin' : rc'.result.input = some (req', v')) :
    ¬ (tiling (lapIter i σ₀)).CurveConnected req.entry req'.entry := by
  intro hconn
  have hexec := receiptDX_exec R o ov a items c rc (mem_of_getElemOpt _ _ _ hj)
  have hexec' := receiptDX_exec R o ov a items c rc' (mem_of_getElemOpt _ _ _ hj')
  rw [hexec] at hin
  rw [hexec'] at hin'
  obtain ⟨hc', he', _, _⟩ := traceDX_input_some R o ov a rc'.ctx rc'.cacheBefore rc'.fuel req' v' hin'
  obtain ⟨_, he, _, _⟩ := traceDX_input_some R o ov a rc.ctx rc.cacheBefore rc.fuel req v hin
  have h1 : (tiling (lapIter i σ₀)).CurveConnected rc.ctx.start req.entry := by
    rw [he]
    exact normalise_connected_actual hR hb o ho rc.ctx.start
  have h2 : (tiling (lapIter i σ₀)).CurveConnected rc.ctx.start req'.entry :=
    (tiling (lapIter i σ₀)).curveGraph.connected_trans h1 hconn
  have hq : TruchetOrientation.isEntry req'.entry = true := by
    rw [he']
    exact normalise_entry R o rc'.ctx.start
  have hlab : (traceDX R o ov a rc.ctx rc.cacheBefore rc.fuel).cache.lookup req'.entry = some v :=
    traceDX_closed_labels hR hb o ho ov a rc.ctx rc.cacheBefore rc.fuel req v hin req'.entry hq h2
  have hpres : ∃ w, rc'.cacheBefore.lookup req'.entry = some w :=
    foldDX_key_persists_after R o ov a items c j j' rc rc' req'.entry hjj hj hj' ⟨v, by rw [hexec]; exact hlab⟩
  obtain ⟨m, hm0, _, _, hinv⟩ := closed_periodD R o ov rc'.ctx (normalise R o rc'.ctx.start) rc'.cacheBefore
    rc'.fuel (normalise R o rc'.ctx.start) 0 [] hc'
  have hmiss : rc'.cacheBefore.lookup req'.entry = none := by
    rw [he']
    exact (hinv 0 hm0).1
  obtain ⟨w, hw⟩ := hpres
  rw [hw] at hmiss
  cases hmiss

/-- Consequently two requests at distinct positions have distinct entries. -/
theorem foldDX_requests_distinct_entries (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (a : ParityRequest → Parity)
    (items : List (DecisionContext × Nat)) (c : CurveCache) (j j' : Nat) (hjj : j < j') (rc rc' : ReceiptDX)
    (hj : (foldDX R o ov a items c).1[j]? = some rc) (hj' : (foldDX R o ov a items c).1[j']? = some rc')
    (req req' : ParityRequest) (v v' : Parity) (hin : rc.result.input = some (req, v))
    (hin' : rc'.result.input = some (req', v')) : req.entry ≠ req'.entry := by
  intro heq
  apply foldDX_requests_distinct hR hb o ho ov a items c j j' hjj rc rc' hj hj' req req' v v' hin hin'
  rw [heq]
  exact (tiling (lapIter i σ₀)).curveGraph.connected_power _ 0

/-- **Every emitted request concerns a component that does not meet the mirror line** (actual geometry only:
a realising record, block alignment and a correct rotor oracle — no reflection invariance, no answer
correctness, no budget premise). -/
theorem foldDX_requests_not_meetsLine (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (a : ParityRequest → Parity)
    (items : List (DecisionContext × Nat)) (c : CurveCache) :
    ∀ rc ∈ (foldDX R o ov a items c).1, ∀ (req : ParityRequest) (v : Parity), rc.result.input = some (req, v) →
      ¬ MeetsLine (tiling (lapIter i σ₀)) rc.ctx.start ∧ ¬ MeetsLine (tiling (lapIter i σ₀)) req.entry := by
  intro rc h req v hin
  rw [receiptDX_exec R o ov a items c rc h] at hin
  exact traceDX_request_not_meetsLine hR hb o ho ov a rc.ctx rc.cacheBefore rc.fuel req v hin

/-- The same for every scheduled request: its entry's component does not meet the line. -/
theorem foldDX_scheduled_not_meetsLine (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (a : ParityRequest → Parity)
    (items : List (DecisionContext × Nat)) (c : CurveCache) :
    ∀ req ∈ ReceiptDX.requests (foldDX R o ov a items c).1, ¬ MeetsLine (tiling (lapIter i σ₀)) req.entry := by
  intro req hreq
  obtain ⟨rc, hrc, v, hin⟩ := (mem_requestsD_iff _ req).mp hreq
  exact (foldDX_requests_not_meetsLine hR hb o ho ov a items c rc hrc req v hin).2

/-- **A component meeting the line resolves without an external request under adequate fuel** (per receipt). -/
theorem foldDX_meetsLine_no_request (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (a : ParityRequest → Parity)
    (items : List (DecisionContext × Nat)) (c : CurveCache) :
    ∀ rc ∈ (foldDX R o ov a items c).1,
      (∃ L : CurvePeriod (tiling (lapIter i σ₀)) (normalise R o rc.ctx.start), L.length ≤ rc.fuel) →
      MeetsLine (tiling (lapIter i σ₀)) rc.ctx.start →
      rc.result.input = none ∧ ∃ v, rc.result.value = some v := by
  intro rc h hL hmeet
  obtain ⟨L, hL⟩ := hL
  rw [receiptDX_exec R o ov a items c rc h]
  exact traceDX_meetsLine_no_request hR hb o ho ov a rc.ctx rc.cacheBefore L rc.fuel hL hmeet

/-- Under adequate budgets for every supplied context, no context whose component meets the line emits a
request. -/
theorem foldDX_meetsLine_no_request_of_budget (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (a : ParityRequest → Parity)
    (items : List (DecisionContext × Nat)) (c : CurveCache)
    (hbudget : ∀ x ∈ items, ∃ L : CurvePeriod (tiling (lapIter i σ₀)) (normalise R o x.1.start), L.length ≤ x.2) :
    ∀ rc ∈ (foldDX R o ov a items c).1, MeetsLine (tiling (lapIter i σ₀)) rc.ctx.start →
      rc.result.input = none ∧ ∃ v, rc.result.value = some v := by
  intro rc h hmeet
  have hitem : (rc.ctx, rc.fuel) ∈ items := by
    rw [← receiptsDX_align R o ov a items c]
    exact List.mem_map.mpr ⟨rc, h, rfl⟩
  exact foldDX_meetsLine_no_request hR hb o ho ov a items c rc h (hbudget (rc.ctx, rc.fuel) hitem) hmeet

end Actual

end TurmiteLean.Parity
