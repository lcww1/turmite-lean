import TurmiteLean.Parity.TracingC

/-!
# A finite fold over supplied decision contexts

`processContexts` runs the cache-aware tracer over a supplied finite list of (decision context, fuel budget)
pairs, threading the cache: each context is traced with the cache left by the previous one, and the outcome
of every context is returned explicitly — a value (cache hit, core anchor or E), a closure (unresolved with
respect to the axis anchor D and any later residual analysis) or an exhaustion (a budget outcome).
`processContexts_sound`: at an odd block-aligned return, with a realising record, correct oracles, a sound
initial cache with entry keys and valid contexts, the final cache is sound with entry keys and every returned
value gives the correct decision bit, `NodeKind.bitOf` of the value. This is the processing of SUPPLIED
contexts and budgets: nothing here computes the contexts, their validity premises or the M6 schedule, and
no external parity bit enters.
-/

namespace TurmiteLean.Parity
open Classical

/-- The fold: trace each supplied context with the current cache, thread the resulting cache, report every
outcome. -/
noncomputable def processContexts (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) :
    List (DecisionContext × Nat) → CurveCache → List (DecisionContext × TraceOutcomeC) × CurveCache
  | [], c => ([], c)
  | (ctx, fuel) :: rest, c =>
    ((ctx, (traceC R o ov ctx c fuel).outcome) ::
        (processContexts R o ov rest (traceC R o ov ctx c fuel).cache).1,
      (processContexts R o ov rest (traceC R o ov ctx c fuel).cache).2)

theorem processContexts_nil (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (c : CurveCache) : processContexts R o ov [] c = ([], c) := rfl

theorem processContexts_cons (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (ctx : DecisionContext) (fuel : Nat)
    (rest : List (DecisionContext × Nat)) (c : CurveCache) :
    processContexts R o ov ((ctx, fuel) :: rest) c =
      ((ctx, (traceC R o ov ctx c fuel).outcome) ::
          (processContexts R o ov rest (traceC R o ov ctx c fuel).cache).1,
        (processContexts R o ov rest (traceC R o ov ctx c fuel).cache).2) := rfl

/-- One reported outcome per supplied context, in order. -/
theorem processContexts_length (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) :
    ∀ (items : List (DecisionContext × Nat)) (c : CurveCache),
    (processContexts R o ov items c).1.length = items.length := by
  intro items
  induction items with
  | nil => intro c; rfl
  | cons x rest ih =>
    intro c
    obtain ⟨ctx, fuel⟩ := x
    rw [processContexts_cons]
    show ((processContexts R o ov rest _).1).length + 1 = rest.length + 1
    rw [ih]

/-- **Soundness of the fold.** The final cache is sound with entry keys, and every returned value gives the
correct decision bit of its context. -/
theorem processContexts_sound {R : StoredArcState} {σ₀ : SymbolField} {i : Nat} (hR : RealisesArcs R σ₀ i)
    (hb : BlockAligned σ₀) (hi : i % 2 = 1) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ho : RotorOracleCorrect σ₀ hb i R o) (ov : {u : Cell // ¬ R.erase.NDom u} → Bool)
    (hov : VisOracleCorrect σ₀ hb i R.erase ov) :
    ∀ (items : List (DecisionContext × Nat)) (c : CurveCache),
    (∀ x ∈ items, ValidContext σ₀ i x.1) → CurveCache.Sound σ₀ hb i c → c.KeysEntry →
    CurveCache.Sound σ₀ hb i (processContexts R o ov items c).2 ∧
    (processContexts R o ov items c).2.KeysEntry ∧
    ∀ x ∈ (processContexts R o ov items c).1, ∀ v, x.2.value = some v →
      decisionParity σ₀ i x.1 = x.1.kind.bitOf v := by
  intro items
  induction items with
  | nil =>
    intro c _ hc hk
    exact ⟨hc, hk, fun x hx => by cases hx⟩
  | cons x rest ih =>
    intro c hvalid hc hk
    obtain ⟨ctx, fuel⟩ := x
    have hv : ValidContext σ₀ i ctx := hvalid (ctx, fuel) (List.mem_cons_self ..)
    have hrest : ∀ y ∈ rest, ValidContext σ₀ i y.1 := fun y hy => hvalid y (List.mem_cons_of_mem _ hy)
    obtain ⟨hc', hk'⟩ := traceC_cache_sound hR hb hi o ho ov hov ctx hv c hc hk fuel
    obtain ⟨hs, hke, hout⟩ := ih (traceC R o ov ctx c fuel).cache hrest hc' hk'
    rw [processContexts_cons]
    refine ⟨hs, hke, ?_⟩
    intro y hy v hyv
    rcases List.mem_cons.mp hy with h | h
    · subst h
      exact traceC_decision hR hb hi o ho ov hov ctx hv c hc fuel v hyv
    · exact hout y h v hyv

end TurmiteLean.Parity
