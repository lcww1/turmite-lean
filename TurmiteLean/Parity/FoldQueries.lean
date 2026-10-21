import TurmiteLean.Parity.TracingCQueries
import TurmiteLean.Parity.ContextFold
import TurmiteLean.Parity.PathPrefix

/-!
# The instrumented finite fold: receipts, the combined transcript, whole-fold determinism and bounds

`processContextsQ` is `processContexts` built from the instrumented tracer `traceCQ`: it runs the supplied
(context, budget) list from an initial cache, threading the cache, and returns the finite per-context
RECEIPTS (`Receipt`: the context, its public budget, the cache it was traced with, its trace result — outcome,
observed path, resulting cache — and its local transcript), the final cache and the ordered combined
transcript. The receipts are constructed from the execution itself (`receipt_exec`): nothing in a receipt
is assumed. `processContexts` is unchanged and recovered exactly (`receipts_project`: the outcomes in order
and the final cache); the receipts align with the supplied list (`receipts_align`, duplicates included);
the cache threading is explicit (`receipts_threaded`); the combined transcript is the ordered
concatenation of the receipts' transcripts (`transcript_combined`); every rotor question is outside the
material and every visitedness question outside dom(N), cache operations asking nothing (`fold_lawful`);
and **whole-fold finite-footprint determinism** (`processContextsQ_det`): with the same record, list and
initial cache, agreement on the questions one execution asked gives the same receipts (outcomes, paths,
caches, local transcripts), the same final cache and the same combined transcript — the induction derives the
equality of the cache passed to the next context from the preceding trace result. Bounds
(`fold_transcript_length`, `fold_path_lengths`, `fold_cache_growth`) count query events, recorded states and
list entries (duplicates allowed); `fold_no_exhaustion`: under budgets at least the component periods
(established externally), every receipt reports a value or a closure. The runtime inputs are the record, the
restricted oracles, the supplied list and the initial cache; no σ₀, history, period or external parity
value enters. `foldFromEmpty` is the empty-cache entry point.
-/

namespace TurmiteLean.Parity
open Classical

/-- A per-context receipt: the context, its public budget, the cache it was traced with, its trace result
(outcome, observed path, resulting cache) and its local transcript. -/
structure Receipt where
  ctx : DecisionContext
  fuel : Nat
  cacheBefore : CurveCache
  result : TraceResult
  transcript : List Query

/-- The ordered concatenation of the receipts' transcripts. -/
def Receipt.combined : List Receipt → List Query
  | [] => []
  | rc :: rs => rc.transcript ++ Receipt.combined rs

/-- The cache threading: each receipt was traced with the cache left by the previous one, the last leaves the
final cache. -/
def Threaded : CurveCache → List Receipt → CurveCache → Prop
  | c, [], c' => c' = c
  | c, rc :: rs, c' => rc.cacheBefore = c ∧ Threaded rc.result.cache rs c'

/-- The instrumented fold. -/
noncomputable def processContextsQ (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) :
    List (DecisionContext × Nat) → CurveCache → List Receipt × CurveCache × List Query
  | [], c => ([], c, [])
  | (ctx, fuel) :: rest, c =>
    let r := traceCQ R o ov ctx c fuel
    let acc := processContextsQ R o ov rest r.1.cache
    (⟨ctx, fuel, c, r.1, r.2⟩ :: acc.1, acc.2.1, r.2 ++ acc.2.2)

/-- The empty-cache entry point. -/
noncomputable def foldFromEmpty (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (items : List (DecisionContext × Nat)) :
    List Receipt × CurveCache × List Query :=
  processContextsQ R o ov items CurveCache.empty

section Fold
variable (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
  (ov : {u : Cell // ¬ R.erase.NDom u} → Bool)

theorem processContextsQ_nil (c : CurveCache) : processContextsQ R o ov [] c = ([], c, []) := rfl

theorem processContextsQ_cons (ctx : DecisionContext) (fuel : Nat) (rest : List (DecisionContext × Nat))
    (c : CurveCache) :
    processContextsQ R o ov ((ctx, fuel) :: rest) c =
      (⟨ctx, fuel, c, (traceCQ R o ov ctx c fuel).1, (traceCQ R o ov ctx c fuel).2⟩ ::
          (processContextsQ R o ov rest (traceCQ R o ov ctx c fuel).1.cache).1,
        (processContextsQ R o ov rest (traceCQ R o ov ctx c fuel).1.cache).2.1,
        (traceCQ R o ov ctx c fuel).2 ++ (processContextsQ R o ov rest (traceCQ R o ov ctx c fuel).1.cache).2.2) :=
  rfl

/-- Receipts align with the supplied list, duplicates included. -/
theorem receipts_align : ∀ (items : List (DecisionContext × Nat)) (c : CurveCache),
    (processContextsQ R o ov items c).1.map (fun rc => (rc.ctx, rc.fuel)) = items := by
  intro items
  induction items with
  | nil => intro c; rfl
  | cons x rest ih =>
    intro c
    obtain ⟨ctx, fuel⟩ := x
    rw [processContextsQ_cons, List.map_cons, ih]

/-- **Projection to the uninstrumented fold**: the outcomes in order and the final cache. -/
theorem receipts_project : ∀ (items : List (DecisionContext × Nat)) (c : CurveCache),
    (processContextsQ R o ov items c).1.map (fun rc => (rc.ctx, rc.result.outcome)) =
      (processContexts R o ov items c).1 ∧
    (processContextsQ R o ov items c).2.1 = (processContexts R o ov items c).2 := by
  intro items
  induction items with
  | nil => intro c; exact ⟨rfl, rfl⟩
  | cons x rest ih =>
    intro c
    obtain ⟨ctx, fuel⟩ := x
    rw [processContextsQ_cons, processContexts_cons, List.map_cons]
    have hf := traceCQ_fst R o ov ctx c fuel
    obtain ⟨ih1, ih2⟩ := ih (traceCQ R o ov ctx c fuel).1.cache
    rw [hf] at ih1 ih2 ⊢
    exact ⟨by rw [ih1], ih2⟩

/-- Receipts are the execution itself. -/
theorem receipt_exec : ∀ (items : List (DecisionContext × Nat)) (c : CurveCache),
    ∀ rc ∈ (processContextsQ R o ov items c).1,
      rc.result = traceC R o ov rc.ctx rc.cacheBefore rc.fuel ∧
      rc.transcript = (traceCQ R o ov rc.ctx rc.cacheBefore rc.fuel).2 := by
  intro items
  induction items with
  | nil => intro c rc h; cases h
  | cons x rest ih =>
    intro c rc h
    obtain ⟨ctx, fuel⟩ := x
    rw [processContextsQ_cons] at h
    rcases List.mem_cons.mp h with h | h
    · subst h
      exact ⟨(traceCQ_fst R o ov ctx c fuel), rfl⟩
    · exact ih _ rc h

theorem receipts_threaded : ∀ (items : List (DecisionContext × Nat)) (c : CurveCache),
    Threaded c (processContextsQ R o ov items c).1 (processContextsQ R o ov items c).2.1 := by
  intro items
  induction items with
  | nil => intro c; exact rfl
  | cons x rest ih =>
    intro c
    obtain ⟨ctx, fuel⟩ := x
    rw [processContextsQ_cons]
    exact ⟨rfl, ih _⟩

/-- The combined transcript is the ordered concatenation of the receipts' transcripts. -/
theorem transcript_combined : ∀ (items : List (DecisionContext × Nat)) (c : CurveCache),
    (processContextsQ R o ov items c).2.2 = Receipt.combined (processContextsQ R o ov items c).1 := by
  intro items
  induction items with
  | nil => intro c; rfl
  | cons x rest ih =>
    intro c
    obtain ⟨ctx, fuel⟩ := x
    rw [processContextsQ_cons]
    show _ ++ _ = _ ++ Receipt.combined _
    rw [ih]

/-- **Lawful access of the whole fold.** -/
theorem fold_lawful : ∀ (items : List (DecisionContext × Nat)) (c : CurveCache),
    ∀ q ∈ (processContextsQ R o ov items c).2.2, q.Lawful R := by
  intro items
  induction items with
  | nil => intro c q h; cases h
  | cons x rest ih =>
    intro c q h
    obtain ⟨ctx, fuel⟩ := x
    rw [processContextsQ_cons] at h
    rcases List.mem_append.mp h with h | h
    · exact traceCQ_lawful R o ov ctx c fuel q h
    · exact ih _ q h

/-- The cache of a receipt is bounded by its predecessor plus one entry per recorded state. -/
theorem traceC_cache_length (ctx : DecisionContext) (c : CurveCache) (fuel : Nat) :
    (traceC R o ov ctx c fuel).cache.entries.length ≤ c.entries.length + fuel + 1 := by
  cases hval : (traceC R o ov ctx c fuel).outcome.value with
  | none =>
    have := cache_of_none R o ov ctx (normalise R o ctx.start) c fuel (normalise R o ctx.start) 0 [] hval
    unfold traceC at this ⊢
    rw [this]
    omega
  | some v =>
    have hcache := cache_of_value R o ov ctx (normalise R o ctx.start) c fuel (normalise R o ctx.start) 0 [] v hval
    have hlen := traceC_path_length R o ov ctx c fuel
    unfold traceC at hcache hlen ⊢
    rw [hcache]
    show (List.map _ _ ++ c.entries).length ≤ _
    rw [List.length_append, List.length_map]
    omega

/-- The event budget: the sum of the per-trace event bounds. -/
def eventBudget : List (DecisionContext × Nat) → Nat
  | [] => 0
  | (_, f) :: rest => (2 * (f + 1) + 1) + eventBudget rest

/-- The key budget: the sum of the per-trace recorded-state bounds. -/
def keyBudget : List (DecisionContext × Nat) → Nat
  | [] => 0
  | (_, f) :: rest => (f + 1) + keyBudget rest

/-- **Combined query events** are bounded by the sum of the per-trace bounds (events, not distinct cells). -/
theorem fold_transcript_length : ∀ (items : List (DecisionContext × Nat)) (c : CurveCache),
    (processContextsQ R o ov items c).2.2.length ≤ eventBudget items := by
  intro items
  induction items with
  | nil => intro c; exact Nat.le_refl 0
  | cons x rest ih =>
    intro c
    obtain ⟨ctx, fuel⟩ := x
    rw [processContextsQ_cons]
    show ((traceCQ R o ov ctx c fuel).2 ++ _).length ≤ (2 * (fuel + 1) + 1) + eventBudget rest
    rw [List.length_append]
    have h1 := transcriptC_length_le R o ov ctx c fuel
    have h2 := ih (traceCQ R o ov ctx c fuel).1.cache
    omega

/-- Recorded path lengths: one state per unit of budget plus the start. -/
theorem fold_path_lengths (items : List (DecisionContext × Nat)) (c : CurveCache) :
    ∀ rc ∈ (processContextsQ R o ov items c).1, rc.result.path.length ≤ rc.fuel + 1 := by
  intro rc h
  rw [(receipt_exec R o ov items c rc h).1]
  exact traceC_path_length R o ov rc.ctx rc.cacheBefore rc.fuel

/-- Cache growth, counting list entries (duplicates allowed). -/
theorem fold_cache_growth : ∀ (items : List (DecisionContext × Nat)) (c : CurveCache),
    (processContextsQ R o ov items c).2.1.entries.length ≤ c.entries.length + keyBudget items := by
  intro items
  induction items with
  | nil => intro c; show c.entries.length ≤ c.entries.length + 0; omega
  | cons x rest ih =>
    intro c
    obtain ⟨ctx, fuel⟩ := x
    rw [processContextsQ_cons]
    show (processContextsQ R o ov rest (traceCQ R o ov ctx c fuel).1.cache).2.1.entries.length ≤
      c.entries.length + ((fuel + 1) + keyBudget rest)
    have h1 := ih (traceCQ R o ov ctx c fuel).1.cache
    have h2 := traceC_cache_length R o ov ctx c fuel
    rw [traceCQ_fst] at h1 ⊢
    omega

end Fold

/-! ## Whole-fold finite-footprint determinism -/

section Determinism
variable (R : StoredArcState) (o o' : {c : Cell // ¬ R.Material c} → Rotor)
  (ov ov' : {u : Cell // ¬ R.erase.NDom u} → Bool)

/-- **Whole-fold determinism.** With the same record, supplied list and initial cache, oracles returning the
recorded answers on the questions one complete execution asked give the same receipts, final cache and
combined transcript; the cache passed to each next context is derived from the preceding equal trace
result. Stated for arbitrary oracle functions. -/
theorem processContextsQ_det : ∀ (items : List (DecisionContext × Nat)) (c : CurveCache),
    (∀ q ∈ (processContextsQ R o ov items c).2.2, q.AgreesWith R o' ov') →
    processContextsQ R o' ov' items c = processContextsQ R o ov items c := by
  intro items
  induction items with
  | nil => intro c _; rfl
  | cons x rest ih =>
    intro c h
    obtain ⟨ctx, fuel⟩ := x
    rw [processContextsQ_cons] at h
    have hhead : ∀ q ∈ (traceCQ R o ov ctx c fuel).2, q.AgreesWith R o' ov' :=
      fun q hq => h q (List.mem_append.mpr (Or.inl hq))
    have hrest : ∀ q ∈ (processContextsQ R o ov rest (traceCQ R o ov ctx c fuel).1.cache).2.2,
        q.AgreesWith R o' ov' :=
      fun q hq => h q (List.mem_append.mpr (Or.inr hq))
    have hdet := traceCQ_det R o o' ov ov' ctx c fuel hhead
    rw [processContextsQ_cons, processContextsQ_cons, hdet, ih _ hrest]

end Determinism

/-! ## Adequate budgets: no exhaustion -/

/-- Under budgets at least the component periods of the normalised starts (established externally from the
actual return, never by the runtime), every receipt reports a value or a closure. -/
theorem fold_no_exhaustion {R : StoredArcState} {σ₀ : SymbolField} {i : Nat} (hR : RealisesArcs R σ₀ i)
    (hb : BlockAligned σ₀) (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (items : List (DecisionContext × Nat)) (c : CurveCache)
    (hbudget : ∀ x ∈ items, ∃ L : CurvePeriod (tiling (lapIter i σ₀)) (normalise R o x.1.start), L.length ≤ x.2) :
    ∀ rc ∈ (processContextsQ R o ov items c).1,
      (∃ v, rc.result.outcome.value = some v) ∨ rc.result.outcome = .closedWithoutAnchor := by
  intro rc h
  have hitem : (rc.ctx, rc.fuel) ∈ items := by
    rw [← receipts_align R o ov items c]
    exact List.mem_map.mpr ⟨rc, h, rfl⟩
  obtain ⟨L, hL⟩ := hbudget (rc.ctx, rc.fuel) hitem
  rw [(receipt_exec R o ov items c rc h).1]
  exact traceC_complete hR hb o ho ov rc.ctx rc.cacheBefore L rc.fuel hL

end TurmiteLean.Parity
