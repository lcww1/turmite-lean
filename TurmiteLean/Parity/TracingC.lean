import TurmiteLean.Parity.CurveCache
import TurmiteLean.Parity.TracingE

/-!
# Cache-aware contextual tracing with an observed-path record

M7_PARITY_REDUCTION.md v4 §4: "at each cell w entered test, in this order: the arc entered is already in the
curve cache → return its stored value (so no arc is traversed by two traces: a later trace stops at the first
cached arc it enters); (E) …; (B1)–(B3) …; (C) …; otherwise continue. … Every traced curve is stored in the
curve cache with its τ_i." The manuscript's cache stores a traced curve "as (its arc set, its τ_i)", keyed by
each of its arcs; this implementation stores the label only for the directed states ACTUALLY OBSERVED by the
trace (the recorded path, including the terminal state), never for the untraced remainder of the curve —
the qualification recorded in the report. The cache-free `TraceOutcomeE`, `traceE`, `traceEQ` are untouched.

`traceC` receives the refined record, the two restricted oracles, the public decision context, an initial
`CurveCache` and a fuel budget, and returns a `TraceResult`: the outcome (`TraceOutcomeC`, with the distinct
provenances `cacheHit`, `foundCoreAnchor`, `foundDecisionAnchor`, and `closedWithoutAnchor`, `exhausted`
without a value), the observed path (the directed states visited, most recent first, the terminal state at
its head) and the resulting cache. **Order**: normalisation of the start (possibly one rotor question at the
starting cell, before any lookup); then at each directed state e, after recording e: (1) the cache lookup —
an ordinary search on the stored keys, no geometry or component test — a hit returns the cached label;
(2) the E test; (3) the core probe; (4) no fuel → `exhausted`; (5) advance; the advanced state equal to the
initial state → `closedWithoutAnchor`, else continue. On any value (hit, core anchor, E) the label is
inserted for every recorded state of this trace; closure and exhaustion insert nothing and return the
initial cache with the unlabelled path.

Proved: the cache-free correspondence on the empty initial cache (`traceFromC_empty`, `traceC_empty`: the
outcome is the lifted `traceE` outcome); the structure of each outcome (`hit_state`, `foundE_stateC`,
`foundCore_stateC`, `closed_periodC` — a closed trace saw a cache miss, no E and a negative probe at every
state of a period); the path is the set of directed states reached (`path_mem`); the cache after a value is
the insertion over the observed path and otherwise the initial cache (`cache_of_value`, `cache_of_none`);
stability (`traceFromC_stable`); completeness with the component period as budget (`traceC_complete`,
`exists_sufficient_fuelC`); and, at an odd block-aligned return with a realising record, correct oracles, a
sound initial cache and a valid context: every recorded key is on the starting curve
(`traceC_path_on_curve`), every returned value is the actual crossing parity of the starting other arc
(`traceC_value_sound`), the resulting cache is sound (`traceC_cache_sound`) and adds only observed keys with
the returned value (`traceC_inserted_observed`), the decision bit is `bitOf` the value (`traceC_decision`),
labels reused across node kinds carry the complement (`cross_kind_reuse`, `bitOf_complement`), and a sound
entry on the starting curve forces a value under the period budget — the trace cannot close
(`traceC_reuse`, through coverage; the runtime tests no component equality).
-/

namespace TurmiteLean.Parity
open Classical

/-- The outcomes of the cache-aware tracer, with distinct provenances. -/
inductive TraceOutcomeC where
  | cacheHit (e : LatticeHalfEdge) (v : Parity)
  | foundCoreAnchor (w : Cell) (k : Side) (v : Parity)
  | foundDecisionAnchor (e : LatticeHalfEdge) (v : Parity)
  | closedWithoutAnchor
  | exhausted (e : LatticeHalfEdge) (steps : Nat)

/-- The returned curve value, if any. -/
def TraceOutcomeC.value : TraceOutcomeC → Option Parity
  | .cacheHit _ v => some v
  | .foundCoreAnchor _ _ v => some v
  | .foundDecisionAnchor _ v => some v
  | .closedWithoutAnchor => none
  | .exhausted _ _ => none

/-- The lift of a cache-free outcome. -/
def TraceOutcomeE.toC : TraceOutcomeE → TraceOutcomeC
  | .foundCoreAnchor w k v => .foundCoreAnchor w k v
  | .foundDecisionAnchor e v => .foundDecisionAnchor e v
  | .closedWithoutAnchor => .closedWithoutAnchor
  | .exhausted e s => .exhausted e s

/-- The result of a cache-aware trace: the outcome, the observed path (most recent state first) and the
resulting cache. -/
structure TraceResult where
  outcome : TraceOutcomeC
  path : List LatticeHalfEdge
  cache : CurveCache

/-- The cache-aware contextual trace from the directed state `e`. -/
noncomputable def traceFromC (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (ctx : DecisionContext) (e₀ : LatticeHalfEdge)
    (c : CurveCache) : Nat → LatticeHalfEdge → Nat → List LatticeHalfEdge → TraceResult
  | 0, e, steps, path =>
    match c.lookup e with
    | some v => ⟨.cacheHit e v, e :: path, c.insert (e :: path) v⟩
    | none =>
      if e.cell = ctx.cell ∧ e ≠ e₀ then
        ⟨.foundDecisionAnchor e ctx.kind.eValue, e :: path, c.insert (e :: path) ctx.kind.eValue⟩
      else
        match probe R ov e.cell e.side with
        | some v => ⟨.foundCoreAnchor e.cell e.side v, e :: path, c.insert (e :: path) v⟩
        | none => ⟨.exhausted e steps, e :: path, c⟩
  | fuel + 1, e, steps, path =>
    match c.lookup e with
    | some v => ⟨.cacheHit e v, e :: path, c.insert (e :: path) v⟩
    | none =>
      if e.cell = ctx.cell ∧ e ≠ e₀ then
        ⟨.foundDecisionAnchor e ctx.kind.eValue, e :: path, c.insert (e :: path) ctx.kind.eValue⟩
      else
        match probe R ov e.cell e.side with
        | some v => ⟨.foundCoreAnchor e.cell e.side v, e :: path, c.insert (e :: path) v⟩
        | none =>
          if traceStep R o e = e₀ then ⟨.closedWithoutAnchor, e :: path, c⟩
          else traceFromC R o ov ctx e₀ c fuel (traceStep R o e) (steps + 1) (e :: path)

/-- The public cache-aware contextual tracer. -/
noncomputable def traceC (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (ctx : DecisionContext) (c : CurveCache) (fuel : Nat) :
    TraceResult :=
  traceFromC R o ov ctx (normalise R o ctx.start) c fuel (normalise R o ctx.start) 0 []

section Operational
variable (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
  (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (ctx : DecisionContext) (e₀ : LatticeHalfEdge) (c : CurveCache)

theorem traceFromC_hit (fuel : Nat) (e : LatticeHalfEdge) (steps : Nat) (path : List LatticeHalfEdge)
    (v : Parity) (h : c.lookup e = some v) :
    traceFromC R o ov ctx e₀ c fuel e steps path = ⟨.cacheHit e v, e :: path, c.insert (e :: path) v⟩ := by
  cases fuel <;> simp only [traceFromC, h]

theorem traceFromC_E (fuel : Nat) (e : LatticeHalfEdge) (steps : Nat) (path : List LatticeHalfEdge)
    (hm : c.lookup e = none) (hE : e.cell = ctx.cell ∧ e ≠ e₀) :
    traceFromC R o ov ctx e₀ c fuel e steps path =
      ⟨.foundDecisionAnchor e ctx.kind.eValue, e :: path, c.insert (e :: path) ctx.kind.eValue⟩ := by
  have hc : (e.cell = ctx.cell ∧ e ≠ e₀) = True := eq_true hE
  cases fuel <;> simp only [traceFromC, hm, hc, ↓reduceIte]

theorem traceFromC_found (fuel : Nat) (e : LatticeHalfEdge) (steps : Nat) (path : List LatticeHalfEdge)
    (v : Parity) (hm : c.lookup e = none) (hE : ¬ (e.cell = ctx.cell ∧ e ≠ e₀))
    (h : probe R ov e.cell e.side = some v) :
    traceFromC R o ov ctx e₀ c fuel e steps path =
      ⟨.foundCoreAnchor e.cell e.side v, e :: path, c.insert (e :: path) v⟩ := by
  cases fuel <;> simp only [traceFromC, hm, hE, ↓reduceIte, h]

theorem traceFromC_zero_none (e : LatticeHalfEdge) (steps : Nat) (path : List LatticeHalfEdge)
    (hm : c.lookup e = none) (hE : ¬ (e.cell = ctx.cell ∧ e ≠ e₀)) (h : probe R ov e.cell e.side = none) :
    traceFromC R o ov ctx e₀ c 0 e steps path = ⟨.exhausted e steps, e :: path, c⟩ := by
  simp only [traceFromC, hm, hE, ↓reduceIte, h]

theorem traceFromC_succ_closed (fuel : Nat) (e : LatticeHalfEdge) (steps : Nat) (path : List LatticeHalfEdge)
    (hm : c.lookup e = none) (hE : ¬ (e.cell = ctx.cell ∧ e ≠ e₀)) (h : probe R ov e.cell e.side = none)
    (hc : traceStep R o e = e₀) :
    traceFromC R o ov ctx e₀ c (fuel + 1) e steps path = ⟨.closedWithoutAnchor, e :: path, c⟩ := by
  simp only [traceFromC, hm, hE, ↓reduceIte, h, hc]

theorem traceFromC_succ_cont (fuel : Nat) (e : LatticeHalfEdge) (steps : Nat) (path : List LatticeHalfEdge)
    (hm : c.lookup e = none) (hE : ¬ (e.cell = ctx.cell ∧ e ≠ e₀)) (h : probe R ov e.cell e.side = none)
    (hc : traceStep R o e ≠ e₀) :
    traceFromC R o ov ctx e₀ c (fuel + 1) e steps path =
      traceFromC R o ov ctx e₀ c fuel (traceStep R o e) (steps + 1) (e :: path) := by
  simp only [traceFromC, hm, hE, ↓reduceIte, h, hc]

/-- Every recorded key is an incoming key or a directed state of the trace within the fuel. -/
theorem path_mem : ∀ (fuel : Nat) (e : LatticeHalfEdge) (steps : Nat) (path : List LatticeHalfEdge)
    (k : LatticeHalfEdge), k ∈ (traceFromC R o ov ctx e₀ c fuel e steps path).path →
    k ∈ path ∨ ∃ n, n ≤ fuel ∧ (lookupTiling R o).curveGraph.power n e = k := by
  intro fuel
  induction fuel with
  | zero =>
    intro e steps path k hk
    have hcons : k ∈ e :: path → k ∈ path ∨ ∃ n, n ≤ 0 ∧ (lookupTiling R o).curveGraph.power n e = k := by
      intro h
      rcases List.mem_cons.mp h with h | h
      · exact Or.inr ⟨0, Nat.le_refl 0, h.symm⟩
      · exact Or.inl h
    rcases hl : c.lookup e with _ | v
    · by_cases hE : e.cell = ctx.cell ∧ e ≠ e₀
      · rw [traceFromC_E R o ov ctx e₀ c 0 e steps path hl hE] at hk
        exact hcons hk
      · rcases hp : probe R ov e.cell e.side with _ | v'
        · rw [traceFromC_zero_none R o ov ctx e₀ c e steps path hl hE hp] at hk
          exact hcons hk
        · rw [traceFromC_found R o ov ctx e₀ c 0 e steps path v' hl hE hp] at hk
          exact hcons hk
    · rw [traceFromC_hit R o ov ctx e₀ c 0 e steps path v hl] at hk
      exact hcons hk
  | succ fuel ih =>
    intro e steps path k hk
    have hcons : k ∈ e :: path → k ∈ path ∨ ∃ n, n ≤ fuel + 1 ∧ (lookupTiling R o).curveGraph.power n e = k := by
      intro h
      rcases List.mem_cons.mp h with h | h
      · exact Or.inr ⟨0, by omega, h.symm⟩
      · exact Or.inl h
    rcases hl : c.lookup e with _ | v
    · by_cases hE : e.cell = ctx.cell ∧ e ≠ e₀
      · rw [traceFromC_E R o ov ctx e₀ c (fuel + 1) e steps path hl hE] at hk
        exact hcons hk
      · rcases hp : probe R ov e.cell e.side with _ | v'
        · by_cases hc : traceStep R o e = e₀
          · rw [traceFromC_succ_closed R o ov ctx e₀ c fuel e steps path hl hE hp hc] at hk
            exact hcons hk
          · rw [traceFromC_succ_cont R o ov ctx e₀ c fuel e steps path hl hE hp hc] at hk
            rcases ih (traceStep R o e) (steps + 1) (e :: path) k hk with h | ⟨n, hn, hpow⟩
            · exact hcons h
            · refine Or.inr ⟨n + 1, by omega, ?_⟩
              rw [(lookupTiling R o).curveGraph.power_succ_right]
              exact hpow
        · rw [traceFromC_found R o ov ctx e₀ c (fuel + 1) e steps path v' hl hE hp] at hk
          exact hcons hk
    · rw [traceFromC_hit R o ov ctx e₀ c (fuel + 1) e steps path v hl] at hk
      exact hcons hk

/-- The resulting cache after a value is the insertion of that value over the observed path. -/
theorem cache_of_value : ∀ (fuel : Nat) (e : LatticeHalfEdge) (steps : Nat) (path : List LatticeHalfEdge)
    (v : Parity), (traceFromC R o ov ctx e₀ c fuel e steps path).outcome.value = some v →
    (traceFromC R o ov ctx e₀ c fuel e steps path).cache =
      c.insert (traceFromC R o ov ctx e₀ c fuel e steps path).path v := by
  intro fuel
  induction fuel with
  | zero =>
    intro e steps path v hv
    rcases hl : c.lookup e with _ | v'
    · by_cases hE : e.cell = ctx.cell ∧ e ≠ e₀
      · rw [traceFromC_E R o ov ctx e₀ c 0 e steps path hl hE] at hv ⊢
        cases hv
        rfl
      · rcases hp : probe R ov e.cell e.side with _ | v''
        · rw [traceFromC_zero_none R o ov ctx e₀ c e steps path hl hE hp] at hv
          cases hv
        · rw [traceFromC_found R o ov ctx e₀ c 0 e steps path v'' hl hE hp] at hv ⊢
          cases hv
          rfl
    · rw [traceFromC_hit R o ov ctx e₀ c 0 e steps path v' hl] at hv ⊢
      cases hv
      rfl
  | succ fuel ih =>
    intro e steps path v hv
    rcases hl : c.lookup e with _ | v'
    · by_cases hE : e.cell = ctx.cell ∧ e ≠ e₀
      · rw [traceFromC_E R o ov ctx e₀ c (fuel + 1) e steps path hl hE] at hv ⊢
        cases hv
        rfl
      · rcases hp : probe R ov e.cell e.side with _ | v''
        · by_cases hc : traceStep R o e = e₀
          · rw [traceFromC_succ_closed R o ov ctx e₀ c fuel e steps path hl hE hp hc] at hv
            cases hv
          · rw [traceFromC_succ_cont R o ov ctx e₀ c fuel e steps path hl hE hp hc] at hv ⊢
            exact ih (traceStep R o e) (steps + 1) (e :: path) v hv
        · rw [traceFromC_found R o ov ctx e₀ c (fuel + 1) e steps path v'' hl hE hp] at hv ⊢
          cases hv
          rfl
    · rw [traceFromC_hit R o ov ctx e₀ c (fuel + 1) e steps path v' hl] at hv ⊢
      cases hv
      rfl

/-- Without a value the cache is unchanged. -/
theorem cache_of_none : ∀ (fuel : Nat) (e : LatticeHalfEdge) (steps : Nat) (path : List LatticeHalfEdge),
    (traceFromC R o ov ctx e₀ c fuel e steps path).outcome.value = none →
    (traceFromC R o ov ctx e₀ c fuel e steps path).cache = c := by
  intro fuel
  induction fuel with
  | zero =>
    intro e steps path hv
    rcases hl : c.lookup e with _ | v'
    · by_cases hE : e.cell = ctx.cell ∧ e ≠ e₀
      · rw [traceFromC_E R o ov ctx e₀ c 0 e steps path hl hE] at hv
        cases hv
      · rcases hp : probe R ov e.cell e.side with _ | v''
        · rw [traceFromC_zero_none R o ov ctx e₀ c e steps path hl hE hp]
        · rw [traceFromC_found R o ov ctx e₀ c 0 e steps path v'' hl hE hp] at hv
          cases hv
    · rw [traceFromC_hit R o ov ctx e₀ c 0 e steps path v' hl] at hv
      cases hv
  | succ fuel ih =>
    intro e steps path hv
    rcases hl : c.lookup e with _ | v'
    · by_cases hE : e.cell = ctx.cell ∧ e ≠ e₀
      · rw [traceFromC_E R o ov ctx e₀ c (fuel + 1) e steps path hl hE] at hv
        cases hv
      · rcases hp : probe R ov e.cell e.side with _ | v''
        · by_cases hc : traceStep R o e = e₀
          · rw [traceFromC_succ_closed R o ov ctx e₀ c fuel e steps path hl hE hp hc]
          · rw [traceFromC_succ_cont R o ov ctx e₀ c fuel e steps path hl hE hp hc] at hv ⊢
            exact ih (traceStep R o e) (steps + 1) (e :: path) hv
        · rw [traceFromC_found R o ov ctx e₀ c (fuel + 1) e steps path v'' hl hE hp] at hv
          cases hv
    · rw [traceFromC_hit R o ov ctx e₀ c (fuel + 1) e steps path v' hl] at hv
      cases hv

/-- A cache hit is a directed state of the trace whose lookup returned the value. -/
theorem hit_state : ∀ (fuel : Nat) (e : LatticeHalfEdge) (steps : Nat) (path : List LatticeHalfEdge)
    (e' : LatticeHalfEdge) (v : Parity),
    (traceFromC R o ov ctx e₀ c fuel e steps path).outcome = .cacheHit e' v →
    ∃ n, n ≤ fuel ∧ (lookupTiling R o).curveGraph.power n e = e' ∧ c.lookup e' = some v := by
  intro fuel
  induction fuel with
  | zero =>
    intro e steps path e' v h
    rcases hl : c.lookup e with _ | v'
    · by_cases hE : e.cell = ctx.cell ∧ e ≠ e₀
      · rw [traceFromC_E R o ov ctx e₀ c 0 e steps path hl hE] at h
        cases h
      · rcases hp : probe R ov e.cell e.side with _ | v''
        · rw [traceFromC_zero_none R o ov ctx e₀ c e steps path hl hE hp] at h
          cases h
        · rw [traceFromC_found R o ov ctx e₀ c 0 e steps path v'' hl hE hp] at h
          cases h
    · rw [traceFromC_hit R o ov ctx e₀ c 0 e steps path v' hl] at h
      cases h
      exact ⟨0, Nat.le_refl 0, rfl, hl⟩
  | succ fuel ih =>
    intro e steps path e' v h
    rcases hl : c.lookup e with _ | v'
    · by_cases hE : e.cell = ctx.cell ∧ e ≠ e₀
      · rw [traceFromC_E R o ov ctx e₀ c (fuel + 1) e steps path hl hE] at h
        cases h
      · rcases hp : probe R ov e.cell e.side with _ | v''
        · by_cases hc : traceStep R o e = e₀
          · rw [traceFromC_succ_closed R o ov ctx e₀ c fuel e steps path hl hE hp hc] at h
            cases h
          · rw [traceFromC_succ_cont R o ov ctx e₀ c fuel e steps path hl hE hp hc] at h
            obtain ⟨n, hn, hpow, hl'⟩ := ih (traceStep R o e) (steps + 1) (e :: path) e' v h
            refine ⟨n + 1, by omega, ?_, hl'⟩
            rw [(lookupTiling R o).curveGraph.power_succ_right]
            exact hpow
        · rw [traceFromC_found R o ov ctx e₀ c (fuel + 1) e steps path v'' hl hE hp] at h
          cases h
    · rw [traceFromC_hit R o ov ctx e₀ c (fuel + 1) e steps path v' hl] at h
      cases h
      exact ⟨0, by omega, rfl, hl⟩

/-- An E outcome is a directed state at the decision cell, distinct from the initial state. -/
theorem foundE_stateC : ∀ (fuel : Nat) (e : LatticeHalfEdge) (steps : Nat) (path : List LatticeHalfEdge)
    (e' : LatticeHalfEdge) (v : Parity),
    (traceFromC R o ov ctx e₀ c fuel e steps path).outcome = .foundDecisionAnchor e' v →
    ∃ n, n ≤ fuel ∧ (lookupTiling R o).curveGraph.power n e = e' ∧ e'.cell = ctx.cell ∧ e' ≠ e₀ ∧
      v = ctx.kind.eValue := by
  intro fuel
  induction fuel with
  | zero =>
    intro e steps path e' v h
    rcases hl : c.lookup e with _ | v'
    · by_cases hE : e.cell = ctx.cell ∧ e ≠ e₀
      · rw [traceFromC_E R o ov ctx e₀ c 0 e steps path hl hE] at h
        cases h
        exact ⟨0, Nat.le_refl 0, rfl, hE.1, hE.2, rfl⟩
      · rcases hp : probe R ov e.cell e.side with _ | v''
        · rw [traceFromC_zero_none R o ov ctx e₀ c e steps path hl hE hp] at h
          cases h
        · rw [traceFromC_found R o ov ctx e₀ c 0 e steps path v'' hl hE hp] at h
          cases h
    · rw [traceFromC_hit R o ov ctx e₀ c 0 e steps path v' hl] at h
      cases h
  | succ fuel ih =>
    intro e steps path e' v h
    rcases hl : c.lookup e with _ | v'
    · by_cases hE : e.cell = ctx.cell ∧ e ≠ e₀
      · rw [traceFromC_E R o ov ctx e₀ c (fuel + 1) e steps path hl hE] at h
        cases h
        exact ⟨0, by omega, rfl, hE.1, hE.2, rfl⟩
      · rcases hp : probe R ov e.cell e.side with _ | v''
        · by_cases hc : traceStep R o e = e₀
          · rw [traceFromC_succ_closed R o ov ctx e₀ c fuel e steps path hl hE hp hc] at h
            cases h
          · rw [traceFromC_succ_cont R o ov ctx e₀ c fuel e steps path hl hE hp hc] at h
            obtain ⟨n, hn, hpow, hcell, hne, hv⟩ := ih (traceStep R o e) (steps + 1) (e :: path) e' v h
            refine ⟨n + 1, by omega, ?_, hcell, hne, hv⟩
            rw [(lookupTiling R o).curveGraph.power_succ_right]
            exact hpow
        · rw [traceFromC_found R o ov ctx e₀ c (fuel + 1) e steps path v'' hl hE hp] at h
          cases h
    · rw [traceFromC_hit R o ov ctx e₀ c (fuel + 1) e steps path v' hl] at h
      cases h

/-- A core-anchor outcome is a directed state whose probe returned the value. -/
theorem foundCore_stateC : ∀ (fuel : Nat) (e : LatticeHalfEdge) (steps : Nat) (path : List LatticeHalfEdge)
    (w : Cell) (k : Side) (v : Parity),
    (traceFromC R o ov ctx e₀ c fuel e steps path).outcome = .foundCoreAnchor w k v →
    ∃ n, n ≤ fuel ∧ (lookupTiling R o).curveGraph.power n e = ⟨w, k⟩ ∧ probe R ov w k = some v := by
  intro fuel
  induction fuel with
  | zero =>
    intro e steps path w k v h
    rcases hl : c.lookup e with _ | v'
    · by_cases hE : e.cell = ctx.cell ∧ e ≠ e₀
      · rw [traceFromC_E R o ov ctx e₀ c 0 e steps path hl hE] at h
        cases h
      · rcases hp : probe R ov e.cell e.side with _ | v''
        · rw [traceFromC_zero_none R o ov ctx e₀ c e steps path hl hE hp] at h
          cases h
        · rw [traceFromC_found R o ov ctx e₀ c 0 e steps path v'' hl hE hp] at h
          cases h
          exact ⟨0, Nat.le_refl 0, rfl, hp⟩
    · rw [traceFromC_hit R o ov ctx e₀ c 0 e steps path v' hl] at h
      cases h
  | succ fuel ih =>
    intro e steps path w k v h
    rcases hl : c.lookup e with _ | v'
    · by_cases hE : e.cell = ctx.cell ∧ e ≠ e₀
      · rw [traceFromC_E R o ov ctx e₀ c (fuel + 1) e steps path hl hE] at h
        cases h
      · rcases hp : probe R ov e.cell e.side with _ | v''
        · by_cases hc : traceStep R o e = e₀
          · rw [traceFromC_succ_closed R o ov ctx e₀ c fuel e steps path hl hE hp hc] at h
            cases h
          · rw [traceFromC_succ_cont R o ov ctx e₀ c fuel e steps path hl hE hp hc] at h
            obtain ⟨n, hn, hpow, hpr⟩ := ih (traceStep R o e) (steps + 1) (e :: path) w k v h
            refine ⟨n + 1, by omega, ?_, hpr⟩
            rw [(lookupTiling R o).curveGraph.power_succ_right]
            exact hpow
        · rw [traceFromC_found R o ov ctx e₀ c (fuel + 1) e steps path v'' hl hE hp] at h
          cases h
          exact ⟨0, by omega, rfl, hp⟩
    · rw [traceFromC_hit R o ov ctx e₀ c (fuel + 1) e steps path v' hl] at h
      cases h

/-- A closed trace saw a cache miss, no E state and a negative probe at every directed state before the
return to the initial state. -/
theorem closed_periodC : ∀ (fuel : Nat) (e : LatticeHalfEdge) (steps : Nat) (path : List LatticeHalfEdge),
    (traceFromC R o ov ctx e₀ c fuel e steps path).outcome = .closedWithoutAnchor →
    ∃ m, 0 < m ∧ m ≤ fuel ∧ (lookupTiling R o).curveGraph.power m e = e₀ ∧
      ∀ j, j < m →
        c.lookup ((lookupTiling R o).curveGraph.power j e) = none ∧
        ¬ (((lookupTiling R o).curveGraph.power j e).cell = ctx.cell ∧
            (lookupTiling R o).curveGraph.power j e ≠ e₀) ∧
        probe R ov ((lookupTiling R o).curveGraph.power j e).cell
          ((lookupTiling R o).curveGraph.power j e).side = none := by
  intro fuel
  induction fuel with
  | zero =>
    intro e steps path h
    rcases hl : c.lookup e with _ | v'
    · by_cases hE : e.cell = ctx.cell ∧ e ≠ e₀
      · rw [traceFromC_E R o ov ctx e₀ c 0 e steps path hl hE] at h
        cases h
      · rcases hp : probe R ov e.cell e.side with _ | v''
        · rw [traceFromC_zero_none R o ov ctx e₀ c e steps path hl hE hp] at h
          cases h
        · rw [traceFromC_found R o ov ctx e₀ c 0 e steps path v'' hl hE hp] at h
          cases h
    · rw [traceFromC_hit R o ov ctx e₀ c 0 e steps path v' hl] at h
      cases h
  | succ fuel ih =>
    intro e steps path h
    rcases hl : c.lookup e with _ | v'
    · by_cases hE : e.cell = ctx.cell ∧ e ≠ e₀
      · rw [traceFromC_E R o ov ctx e₀ c (fuel + 1) e steps path hl hE] at h
        cases h
      · rcases hp : probe R ov e.cell e.side with _ | v''
        · by_cases hc : traceStep R o e = e₀
          · refine ⟨1, by omega, by omega, hc, ?_⟩
            intro j hj
            have hj0 : j = 0 := by omega
            subst hj0
            exact ⟨hl, hE, hp⟩
          · rw [traceFromC_succ_cont R o ov ctx e₀ c fuel e steps path hl hE hp hc] at h
            obtain ⟨m, hm0, hmf, hpow, hinv⟩ := ih (traceStep R o e) (steps + 1) (e :: path) h
            refine ⟨m + 1, by omega, by omega, ?_, ?_⟩
            · rw [(lookupTiling R o).curveGraph.power_succ_right]
              exact hpow
            · intro j hj
              cases j with
              | zero => exact ⟨hl, hE, hp⟩
              | succ j =>
                rw [(lookupTiling R o).curveGraph.power_succ_right]
                exact hinv j (by omega)
        · rw [traceFromC_found R o ov ctx e₀ c (fuel + 1) e steps path v'' hl hE hp] at h
          cases h
    · rw [traceFromC_hit R o ov ctx e₀ c (fuel + 1) e steps path v' hl] at h
      cases h

/-- **Stability.** A completed result (a value or a closure) is unchanged — outcome, path and cache — by
additional fuel and by the step counter. -/
theorem traceFromC_stable : ∀ (fuel : Nat) (e : LatticeHalfEdge) (steps : Nat) (path : List LatticeHalfEdge)
    (fuel' steps' : Nat), fuel ≤ fuel' →
    ((∃ v, (traceFromC R o ov ctx e₀ c fuel e steps path).outcome.value = some v) ∨
      (traceFromC R o ov ctx e₀ c fuel e steps path).outcome = .closedWithoutAnchor) →
    traceFromC R o ov ctx e₀ c fuel' e steps' path = traceFromC R o ov ctx e₀ c fuel e steps path := by
  intro fuel
  induction fuel with
  | zero =>
    intro e steps path fuel' steps' _ hdone
    rcases hl : c.lookup e with _ | v'
    · by_cases hE : e.cell = ctx.cell ∧ e ≠ e₀
      · rw [traceFromC_E R o ov ctx e₀ c 0 e steps path hl hE, traceFromC_E R o ov ctx e₀ c fuel' e steps' path hl hE]
      · rcases hp : probe R ov e.cell e.side with _ | v''
        · rw [traceFromC_zero_none R o ov ctx e₀ c e steps path hl hE hp] at hdone
          rcases hdone with ⟨v, hv⟩ | hcl
          · cases hv
          · cases hcl
        · rw [traceFromC_found R o ov ctx e₀ c 0 e steps path v'' hl hE hp,
            traceFromC_found R o ov ctx e₀ c fuel' e steps' path v'' hl hE hp]
    · rw [traceFromC_hit R o ov ctx e₀ c 0 e steps path v' hl, traceFromC_hit R o ov ctx e₀ c fuel' e steps' path v' hl]
  | succ fuel ih =>
    intro e steps path fuel' steps' hle hdone
    cases fuel' with
    | zero => exact absurd hle (by omega)
    | succ f'' =>
    rcases hl : c.lookup e with _ | v'
    · by_cases hE : e.cell = ctx.cell ∧ e ≠ e₀
      · rw [traceFromC_E R o ov ctx e₀ c (fuel + 1) e steps path hl hE,
          traceFromC_E R o ov ctx e₀ c (f'' + 1) e steps' path hl hE]
      · rcases hp : probe R ov e.cell e.side with _ | v''
        · by_cases hc : traceStep R o e = e₀
          · rw [traceFromC_succ_closed R o ov ctx e₀ c fuel e steps path hl hE hp hc,
              traceFromC_succ_closed R o ov ctx e₀ c f'' e steps' path hl hE hp hc]
          · rw [traceFromC_succ_cont R o ov ctx e₀ c fuel e steps path hl hE hp hc] at hdone ⊢
            rw [traceFromC_succ_cont R o ov ctx e₀ c f'' e steps' path hl hE hp hc]
            exact ih (traceStep R o e) (steps + 1) (e :: path) f'' (steps' + 1) (by omega) hdone
        · rw [traceFromC_found R o ov ctx e₀ c (fuel + 1) e steps path v'' hl hE hp,
            traceFromC_found R o ov ctx e₀ c (f'' + 1) e steps' path v'' hl hE hp]
    · rw [traceFromC_hit R o ov ctx e₀ c (fuel + 1) e steps path v' hl,
        traceFromC_hit R o ov ctx e₀ c (f'' + 1) e steps' path v' hl]

theorem traceC_stable (fuel fuel' : Nat) (hle : fuel ≤ fuel')
    (hdone : (∃ v, (traceC R o ov ctx c fuel).outcome.value = some v) ∨
      (traceC R o ov ctx c fuel).outcome = .closedWithoutAnchor) :
    traceC R o ov ctx c fuel' = traceC R o ov ctx c fuel :=
  traceFromC_stable R o ov ctx (normalise R o ctx.start) c fuel (normalise R o ctx.start) 0 [] fuel' 0 hle hdone

/-- **Correspondence with the cache-free tracer on the empty cache**: the outcome is the lifted `traceE`
outcome. -/
theorem traceFromC_empty : ∀ (fuel : Nat) (e : LatticeHalfEdge) (steps : Nat) (path : List LatticeHalfEdge),
    (traceFromC R o ov ctx e₀ CurveCache.empty fuel e steps path).outcome =
      (traceFromE R o ov ctx e₀ fuel e steps).toC := by
  intro fuel
  induction fuel with
  | zero =>
    intro e steps path
    have hl := CurveCache.lookup_empty e
    by_cases hE : e.cell = ctx.cell ∧ e ≠ e₀
    · rw [traceFromC_E R o ov ctx e₀ CurveCache.empty 0 e steps path hl hE, traceFromE_E R o ov ctx e₀ 0 e steps hE]
      rfl
    · rcases hp : probe R ov e.cell e.side with _ | v''
      · rw [traceFromC_zero_none R o ov ctx e₀ CurveCache.empty e steps path hl hE hp,
          traceFromE_zero_none R o ov ctx e₀ e steps hE hp]
        rfl
      · rw [traceFromC_found R o ov ctx e₀ CurveCache.empty 0 e steps path v'' hl hE hp,
          traceFromE_found R o ov ctx e₀ 0 e steps v'' hE hp]
        rfl
  | succ fuel ih =>
    intro e steps path
    have hl := CurveCache.lookup_empty e
    by_cases hE : e.cell = ctx.cell ∧ e ≠ e₀
    · rw [traceFromC_E R o ov ctx e₀ CurveCache.empty (fuel + 1) e steps path hl hE,
        traceFromE_E R o ov ctx e₀ (fuel + 1) e steps hE]
      rfl
    · rcases hp : probe R ov e.cell e.side with _ | v''
      · by_cases hc : traceStep R o e = e₀
        · rw [traceFromC_succ_closed R o ov ctx e₀ CurveCache.empty fuel e steps path hl hE hp hc,
            traceFromE_succ_closed R o ov ctx e₀ fuel e steps hE hp hc]
          rfl
        · rw [traceFromC_succ_cont R o ov ctx e₀ CurveCache.empty fuel e steps path hl hE hp hc,
            traceFromE_succ_cont R o ov ctx e₀ fuel e steps hE hp hc]
          exact ih (traceStep R o e) (steps + 1) (e :: path)
      · rw [traceFromC_found R o ov ctx e₀ CurveCache.empty (fuel + 1) e steps path v'' hl hE hp,
          traceFromE_found R o ov ctx e₀ (fuel + 1) e steps v'' hE hp]
        rfl

theorem traceC_empty (fuel : Nat) :
    (traceC R o ov ctx CurveCache.empty fuel).outcome = (traceE R o ov ctx fuel).toC :=
  traceFromC_empty R o ov ctx (normalise R o ctx.start) fuel (normalise R o ctx.start) 0 []

end Operational

/-! ## Correspondence with the actual curve at a return -/

section Actual
variable {R : StoredArcState} {σ₀ : SymbolField} {i : Nat}

/-- **Completeness.** With fuel at least the period, the trace from `power n e₀` ends with a value or a
closure. -/
theorem traceFromC_complete (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (ctx : DecisionContext) (e₀ : LatticeHalfEdge)
    (c : CurveCache) (L : CurvePeriod (tiling (lapIter i σ₀)) e₀) :
    ∀ (fuel n steps : Nat) (path : List LatticeHalfEdge), n < L.length → L.length - n ≤ fuel →
      (∃ v, (traceFromC R o ov ctx e₀ c fuel ((tiling (lapIter i σ₀)).curveGraph.power n e₀) steps path).outcome.value =
        some v) ∨
      (traceFromC R o ov ctx e₀ c fuel ((tiling (lapIter i σ₀)).curveGraph.power n e₀) steps path).outcome =
        .closedWithoutAnchor := by
  intro fuel
  induction fuel with
  | zero =>
    intro n steps path hn hf
    omega
  | succ fuel ih =>
    intro n steps path hn hf
    rcases hl : c.lookup ((tiling (lapIter i σ₀)).curveGraph.power n e₀) with _ | v
    · by_cases hE : ((tiling (lapIter i σ₀)).curveGraph.power n e₀).cell = ctx.cell ∧
          (tiling (lapIter i σ₀)).curveGraph.power n e₀ ≠ e₀
      · rw [traceFromC_E R o ov ctx e₀ c (fuel + 1) _ steps path hl hE]
        exact Or.inl ⟨_, rfl⟩
      · rcases hp : probe R ov ((tiling (lapIter i σ₀)).curveGraph.power n e₀).cell
          ((tiling (lapIter i σ₀)).curveGraph.power n e₀).side with _ | v'
        · have hstep := traceStep_power hR hb o ho e₀ n
          by_cases hc : traceStep R o ((tiling (lapIter i σ₀)).curveGraph.power n e₀) = e₀
          · rw [traceFromC_succ_closed R o ov ctx e₀ c fuel _ steps path hl hE hp hc]
            exact Or.inr rfl
          · rw [traceFromC_succ_cont R o ov ctx e₀ c fuel _ steps path hl hE hp hc, hstep]
            have hn1 : n + 1 < L.length := by
              rcases Nat.lt_or_ge (n + 1) L.length with h | h
              · exact h
              · exfalso
                apply hc
                rw [hstep, show n + 1 = L.length by omega]
                exact L.period
            exact ih (n + 1) (steps + 1) _ hn1 (by omega)
        · rw [traceFromC_found R o ov ctx e₀ c (fuel + 1) _ steps path v' hl hE hp]
          exact Or.inl ⟨_, rfl⟩
    · rw [traceFromC_hit R o ov ctx e₀ c (fuel + 1) _ steps path v hl]
      exact Or.inl ⟨_, rfl⟩

theorem traceC_complete (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (ctx : DecisionContext) (c : CurveCache)
    (L : CurvePeriod (tiling (lapIter i σ₀)) (normalise R o ctx.start)) (fuel : Nat)
    (hf : L.length ≤ fuel) :
    (∃ v, (traceC R o ov ctx c fuel).outcome.value = some v) ∨
      (traceC R o ov ctx c fuel).outcome = .closedWithoutAnchor :=
  traceFromC_complete hR hb o ho ov ctx (normalise R o ctx.start) c L fuel 0 0 [] L.positive (by omega)

theorem exists_sufficient_fuelC (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (ctx : DecisionContext) (c : CurveCache) :
    ∃ fuel, (∃ v, (traceC R o ov ctx c fuel).outcome.value = some v) ∨
      (traceC R o ov ctx c fuel).outcome = .closedWithoutAnchor := by
  obtain ⟨L⟩ := exists_curvePeriod_at_return σ₀ hb i (normalise R o ctx.start)
  exact ⟨L.length, traceC_complete hR hb o ho ov ctx c L L.length (Nat.le_refl _)⟩

/-- Every recorded key lies on the starting curve and is an entry half-edge. -/
theorem traceC_path_on_curve (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (ctx : DecisionContext) (c : CurveCache) (fuel : Nat)
    (k : LatticeHalfEdge) (hk : k ∈ (traceC R o ov ctx c fuel).path) :
    (tiling (lapIter i σ₀)).CurveConnected ctx.start k ∧ TruchetOrientation.isEntry k = true := by
  rcases path_mem R o ov ctx (normalise R o ctx.start) c fuel (normalise R o ctx.start) 0 [] k hk with h | ⟨n, _, hn⟩
  · cases h
  · rw [lookupTiling_eq hR hb o ho] at hn
    constructor
    · rw [← hn]
      exact (tiling (lapIter i σ₀)).curveGraph.connected_trans (normalise_connected_actual hR hb o ho ctx.start)
        ((tiling (lapIter i σ₀)).curveGraph.connected_power _ n)
    · rw [← hn, TruchetOrientation.power_entry]
      exact normalise_entry R o ctx.start

/-- **Every returned value is the actual crossing parity of the starting other arc**: a cache hit by the
soundness of the initial cache, a core anchor by `anchorValue_sound`, E by `E_recognised`. -/
theorem traceC_value_sound (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hi : i % 2 = 1)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (hov : VisOracleCorrect σ₀ hb i R.erase ov)
    (ctx : DecisionContext) (hv : ValidContext σ₀ i ctx) (c : CurveCache) (hc : CurveCache.Sound σ₀ hb i c)
    (fuel : Nat) (v : Parity) (h : (traceC R o ov ctx c fuel).outcome.value = some v) :
    historyParity σ₀ hb i ctx.start = v := by
  have hcon : ∀ n, (tiling (lapIter i σ₀)).CurveConnected ctx.start
      ((tiling (lapIter i σ₀)).curveGraph.power n (normalise R o ctx.start)) := fun n =>
    (tiling (lapIter i σ₀)).curveGraph.connected_trans (normalise_connected_actual hR hb o ho ctx.start)
      ((tiling (lapIter i σ₀)).curveGraph.connected_power _ n)
  cases hout : (traceC R o ov ctx c fuel).outcome with
  | cacheHit e' v' =>
    rw [hout] at h
    cases h
    obtain ⟨n, _, hn, hl⟩ := hit_state R o ov ctx (normalise R o ctx.start) c fuel (normalise R o ctx.start) 0 [] e' v hout
    rw [lookupTiling_eq hR hb o ho] at hn
    rw [← CurveCache.lookup_sound hc e' v hl, ← hn]
    exact historyParity_connected σ₀ hb i hi (hcon n)
  | foundCoreAnchor w k v' =>
    rw [hout] at h
    cases h
    obtain ⟨n, _, hn, hpr⟩ := foundCore_stateC R o ov ctx (normalise R o ctx.start) c fuel (normalise R o ctx.start) 0 [] w k v hout
    rw [lookupTiling_eq hR hb o ho] at hn
    have hconn : (tiling (lapIter i σ₀)).CurveConnected ctx.start ⟨w, k⟩ := by
      rw [← hn]
      exact hcon n
    exact anchorValue_sound σ₀ hb i hi R.erase hR.erase_realises ctx.start hv.start_off_gamma w k hconn
      (obsOf R ov w) (obsOf_correct hb ov hov w) v hpr
  | foundDecisionAnchor e' v' =>
    rw [hout] at h
    cases h
    obtain ⟨n, _, hn, hcell, hne, hv'⟩ := foundE_stateC R o ov ctx (normalise R o ctx.start) c fuel (normalise R o ctx.start) 0 [] e' v hout
    rw [lookupTiling_eq hR hb o ho] at hn
    subst hv'
    have he : TruchetOrientation.isEntry e' = true := by
      rw [← hn, TruchetOrientation.power_entry]
      exact normalise_entry R o ctx.start
    have hconn : (tiling (lapIter i σ₀)).CurveConnected ctx.start e' := by
      rw [← hn]
      exact hcon n
    obtain ⟨r, hr, _, hab⟩ := E_recognised hR hb o ho ctx hv e' he hcell hne hconn
    exact hv.E_history hb hi r hr hab
  | closedWithoutAnchor =>
    rw [hout] at h
    cases h
  | exhausted e s =>
    rw [hout] at h
    cases h

/-- **The resulting cache is sound**, and its keys are entry representatives. -/
theorem traceC_cache_sound (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hi : i % 2 = 1)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (hov : VisOracleCorrect σ₀ hb i R.erase ov)
    (ctx : DecisionContext) (hv : ValidContext σ₀ i ctx) (c : CurveCache) (hc : CurveCache.Sound σ₀ hb i c)
    (hk : c.KeysEntry) (fuel : Nat) :
    CurveCache.Sound σ₀ hb i (traceC R o ov ctx c fuel).cache ∧ (traceC R o ov ctx c fuel).cache.KeysEntry := by
  cases hval : (traceC R o ov ctx c fuel).outcome.value with
  | none =>
    have := cache_of_none R o ov ctx (normalise R o ctx.start) c fuel (normalise R o ctx.start) 0 [] hval
    unfold traceC
    rw [this]
    exact ⟨hc, hk⟩
  | some v =>
    have hvs := traceC_value_sound hR hb hi o ho ov hov ctx hv c hc fuel v hval
    have hcache := cache_of_value R o ov ctx (normalise R o ctx.start) c fuel (normalise R o ctx.start) 0 [] v hval
    unfold traceC
    rw [hcache]
    constructor
    · apply CurveCache.insert_sound hc
      intro k hk'
      have hk'' := traceC_path_on_curve hR hb o ho ov ctx c fuel k hk'
      rw [← hvs]
      exact (historyParity_connected σ₀ hb i hi hk''.1).symm
    · apply CurveCache.insert_keysEntry hk
      intro k hk'
      exact (traceC_path_on_curve hR hb o ho ov ctx c fuel k hk').2

/-- Every added entry is an observed key carrying the returned value; the initial entries are kept. -/
theorem traceC_inserted_observed (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (ctx : DecisionContext) (c : CurveCache) (fuel : Nat)
    (p : LatticeHalfEdge × Parity) (hp : p ∈ (traceC R o ov ctx c fuel).cache.entries) :
    p ∈ c.entries ∨
      (p.1 ∈ (traceC R o ov ctx c fuel).path ∧ (traceC R o ov ctx c fuel).outcome.value = some p.2) := by
  cases hval : (traceC R o ov ctx c fuel).outcome.value with
  | none =>
    have := cache_of_none R o ov ctx (normalise R o ctx.start) c fuel (normalise R o ctx.start) 0 [] hval
    unfold traceC at this hp
    rw [this] at hp
    exact Or.inl hp
  | some v =>
    have hcache := cache_of_value R o ov ctx (normalise R o ctx.start) c fuel (normalise R o ctx.start) 0 [] v hval
    unfold traceC at hcache hp
    rw [hcache] at hp
    rcases (CurveCache.mem_insert_iff _ _ _ p).mp hp with ⟨hk, hv⟩ | h
    · right
      refine ⟨hk, ?_⟩
      rw [hv]
    · exact Or.inl h

/-- **The decision bit by the cache-aware trace**: p′ = v, π′ = 1 + v for the returned value. -/
theorem traceC_decision (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hi : i % 2 = 1)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (hov : VisOracleCorrect σ₀ hb i R.erase ov)
    (ctx : DecisionContext) (hv : ValidContext σ₀ i ctx) (c : CurveCache) (hc : CurveCache.Sound σ₀ hb i c)
    (fuel : Nat) (v : Parity) (h : (traceC R o ov ctx c fuel).outcome.value = some v) :
    decisionParity σ₀ i ctx = ctx.kind.bitOf v := by
  rw [hv.decisionParity_eq hb hi, traceC_value_sound hR hb hi o ho ov hov ctx hv c hc fuel v h]

/-- **Reuse across node kinds.** A value returned for one context decides every valid context whose start
lies on the same T_i curve, through its own kind's bit: the two kinds carry complementary bits. -/
theorem cross_kind_reuse (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hi : i % 2 = 1)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (hov : VisOracleCorrect σ₀ hb i R.erase ov)
    (ctx : DecisionContext) (hv : ValidContext σ₀ i ctx) (c : CurveCache) (hc : CurveCache.Sound σ₀ hb i c)
    (fuel : Nat) (v : Parity) (h : (traceC R o ov ctx c fuel).outcome.value = some v)
    (ctx' : DecisionContext) (hv' : ValidContext σ₀ i ctx')
    (hsame : (tiling (lapIter i σ₀)).CurveConnected ctx.start ctx'.start) :
    decisionParity σ₀ i ctx' = ctx'.kind.bitOf v := by
  rw [hv'.decisionParity_eq hb hi, ← historyParity_connected σ₀ hb i hi hsame,
    traceC_value_sound hR hb hi o ho ov hov ctx hv c hc fuel v h]

/-- **Same-component reuse.** A sound entry of the initial cache whose key lies on the starting curve forces
a value under the period budget: the trace cannot close (coverage reaches the cached key within one period;
the runtime only looks the key up). -/
theorem traceC_reuse (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (ctx : DecisionContext) (c : CurveCache)
    (k : LatticeHalfEdge) (v : Parity) (hk : (k, v) ∈ c.entries) (hke : TruchetOrientation.isEntry k = true)
    (hkc : (tiling (lapIter i σ₀)).CurveConnected ctx.start k)
    (L : CurvePeriod (tiling (lapIter i σ₀)) (normalise R o ctx.start)) (fuel : Nat)
    (hf : L.length ≤ fuel) : ∃ v', (traceC R o ov ctx c fuel).outcome.value = some v' := by
  rcases traceC_complete hR hb o ho ov ctx c L fuel hf with h | h
  · exact h
  · exfalso
    obtain ⟨m, hm0, _, hpow, hinv⟩ := closed_periodC R o ov ctx (normalise R o ctx.start) c fuel
      (normalise R o ctx.start) 0 [] h
    rw [lookupTiling_eq hR hb o ho] at hpow hinv
    have hLm : L.length ≤ m := L.length_le m hm0 hpow
    have hkc' : (tiling (lapIter i σ₀)).CurveConnected (normalise R o ctx.start) k :=
      (tiling (lapIter i σ₀)).curveGraph.connected_trans
        ((tiling (lapIter i σ₀)).curveGraph.connected_symm (normalise_connected_actual hR hb o ho ctx.start)) hkc
    obtain ⟨n, hn, hnk⟩ := (L.entry_iff (normalise_entry R o ctx.start) k hke).mp hkc'
    have hmiss := (hinv n (by omega)).1
    rw [hnk] at hmiss
    obtain ⟨v', hv'⟩ := CurveCache.lookup_isSome_of_mem c k v hk
    rw [hv'] at hmiss
    cases hmiss

end Actual

end TurmiteLean.Parity
