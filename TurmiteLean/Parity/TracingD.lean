import TurmiteLean.Parity.PathPrefix
import TurmiteLean.Parity.AxisZero

/-!
# Cache-aware contextual tracing with anchor D

A NEW tracer `traceD` (the existing `traceC`, `traceCQ`, folds and interfaces are untouched) with the same
permitted operational inputs — the refined record, the restricted rotor and visitedness oracles, the public
decision context, an initial finite cache and a public fuel budget — and M7 v4 §4's anchor-search order
extended by D. **Priority at each recorded directed state e** (after the normalisation of the start):
(1) the cache lookup — a hit returns the cached label; (2) the E test; (3) the core probe (B1–B3, C);
(4) **the local D detector**: the midpoint of e itself is on the mirror line (`AxisEnd.self`), or the midpoint
of e's tile mate — the other endpoint of the local arc entered at e, read through the restricted geometry
lookup `lookupTiling` — is on the line (`AxisEnd.mate`); (5) with no fuel left, exhaustion; with fuel, the
advance through the tile mate and the closure test. D is tested BEFORE exhaustion, at zero remaining fuel
included, and the advance happens only with positive fuel. The detector uses the record, the permitted
geometry answer at the current cell and the local traversal data only: `MeetsLine`, actual history,
component membership, future states and symmetry witnesses do not enter; D is never recognised from the
cell's row alone (`OnMirrorLine` is the doubled-coordinate midpoint test). Reflection invariance of the
initial field is a semantic premise of §5, not a runtime input.

D has its own outcome `foundAxis e which` with the recorded state and the endpoint that justified it, and
returns the curve label τ = 0 (`TraceOutcomeD.value`) — never a core anchor and never an external answer.
Only directed states actually reached are recorded: inspecting the tile mate does not enter the neighbouring
state (the recorded path's terminal state is e, `TerminalAtD`). A value inserts the label for the recorded
prefix only (`cache_of_valueD`); closure and exhaustion leave the cache unchanged (`cache_of_noneD`).

Proved: the case lemmas; `path_memD`; the state lemmas incl. `foundAxis_stateD` (the D state is a directed
state within the fuel, carrying the local endpoint witness `AxisWitness`); `closed_periodD` (a closed trace
saw a miss, no E, a negative probe and NO D at every state of a period — the negative tests the closure
meaning rests on); the exact path (`traceFromD_path_exact`, `traceD_path_exact`); completeness with the
component period as budget (`traceD_complete`); and, at an odd block-aligned return with a realising
record, correct oracles, a sound initial cache and a valid context: every recorded key lies on the starting
curve (`traceD_path_on_curve`), **a D outcome gives the actual crossing parity 0 of the starting other arc**
(`traceD_axis_sound`: the recorded D state is on the start's curve, so the start's component meets the
line; the start is off the origin component by validity; the completed axis-zero theorem applies — nothing
assumes every axis-crossing component has label zero), every returned value is the actual parity
(`traceD_value_sound`), the cache stays sound (`traceD_cache_sound`), every added entry is observed
(`traceD_inserted_observed`), the decision bit is `bitOf` the value (`traceD_decision`: D's τ = 0 gives 0 at
node 7 and 1 at node 11), with empty-cache corollaries. **Closure and the line**: a closed trace certifies
that the starting component does NOT meet the mirror line (`traceD_closed_not_meetsLine`, from the negative
D tests of `closed_periodD` and the coverage of a period), so a component meeting the line receives a value
under adequate fuel (`traceD_meetsLine_value`) — possibly through the cache, E or a core anchor before D.
Exhaustion stays explicit and nothing is concluded from an exhausted prefix.
-/

namespace TurmiteLean.Parity
open Classical

/-- Which endpoint of the local arc entered at the recorded state justified D. -/
inductive AxisEnd where
  | self
  | mate

/-- The outcomes of the D-aware tracer. -/
inductive TraceOutcomeD where
  | cacheHit (e : LatticeHalfEdge) (v : Parity)
  | foundCoreAnchor (w : Cell) (k : Side) (v : Parity)
  | foundDecisionAnchor (e : LatticeHalfEdge) (v : Parity)
  | foundAxis (e : LatticeHalfEdge) (which : AxisEnd)
  | closedWithoutAnchor
  | exhausted (e : LatticeHalfEdge) (steps : Nat)

/-- The returned curve label: D returns the proved constant 0. -/
def TraceOutcomeD.value : TraceOutcomeD → Option Parity
  | .cacheHit _ v => some v
  | .foundCoreAnchor _ _ v => some v
  | .foundDecisionAnchor _ v => some v
  | .foundAxis _ _ => some 0
  | .closedWithoutAnchor => none
  | .exhausted _ _ => none

/-- The result of a D-aware trace. -/
structure TraceResultD where
  outcome : TraceOutcomeD
  path : List LatticeHalfEdge
  cache : CurveCache

/-- The local D witness at a recorded state: its own midpoint, or its tile mate's midpoint (through the
restricted geometry lookup), lies on the mirror line. -/
def AxisWitness (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor) (e : LatticeHalfEdge) :
    AxisEnd → Prop
  | .self => OnMirrorLine e
  | .mate => OnMirrorLine ((lookupTiling R o).internal e)

theorem AxisWitness.endpoint {R : StoredArcState} {o : {c : Cell // ¬ R.Material c} → Rotor} {e : LatticeHalfEdge}
    {w : AxisEnd} (h : AxisWitness R o e w) : OnMirrorLine e ∨ OnMirrorLine ((lookupTiling R o).internal e) := by
  cases w with
  | self => exact Or.inl h
  | mate => exact Or.inr h

/-- The D-aware cache-aware contextual trace from the directed state `e`. -/
noncomputable def traceFromD (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (ctx : DecisionContext) (e₀ : LatticeHalfEdge)
    (c : CurveCache) : Nat → LatticeHalfEdge → Nat → List LatticeHalfEdge → TraceResultD
  | 0, e, steps, path =>
    match c.lookup e with
    | some v => ⟨.cacheHit e v, e :: path, c.insert (e :: path) v⟩
    | none =>
      if e.cell = ctx.cell ∧ e ≠ e₀ then
        ⟨.foundDecisionAnchor e ctx.kind.eValue, e :: path, c.insert (e :: path) ctx.kind.eValue⟩
      else
        match probe R ov e.cell e.side with
        | some v => ⟨.foundCoreAnchor e.cell e.side v, e :: path, c.insert (e :: path) v⟩
        | none =>
          if OnMirrorLine e then ⟨.foundAxis e .self, e :: path, c.insert (e :: path) 0⟩
          else if OnMirrorLine ((lookupTiling R o).internal e) then
            ⟨.foundAxis e .mate, e :: path, c.insert (e :: path) 0⟩
          else ⟨.exhausted e steps, e :: path, c⟩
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
          if OnMirrorLine e then ⟨.foundAxis e .self, e :: path, c.insert (e :: path) 0⟩
          else if OnMirrorLine ((lookupTiling R o).internal e) then
            ⟨.foundAxis e .mate, e :: path, c.insert (e :: path) 0⟩
          else if traceStep R o e = e₀ then ⟨.closedWithoutAnchor, e :: path, c⟩
          else traceFromD R o ov ctx e₀ c fuel (traceStep R o e) (steps + 1) (e :: path)

/-- The public D-aware tracer. -/
noncomputable def traceD (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (ctx : DecisionContext) (c : CurveCache) (fuel : Nat) :
    TraceResultD :=
  traceFromD R o ov ctx (normalise R o ctx.start) c fuel (normalise R o ctx.start) 0 []

section Operational
variable (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
  (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (ctx : DecisionContext) (e₀ : LatticeHalfEdge) (c : CurveCache)

/-! ### Unfolding by cases -/

theorem traceFromD_hit (fuel : Nat) (e : LatticeHalfEdge) (steps : Nat) (path : List LatticeHalfEdge)
    (v : Parity) (h : c.lookup e = some v) :
    traceFromD R o ov ctx e₀ c fuel e steps path = ⟨.cacheHit e v, e :: path, c.insert (e :: path) v⟩ := by
  cases fuel <;> simp only [traceFromD, h]

theorem traceFromD_E (fuel : Nat) (e : LatticeHalfEdge) (steps : Nat) (path : List LatticeHalfEdge)
    (hm : c.lookup e = none) (hE : e.cell = ctx.cell ∧ e ≠ e₀) :
    traceFromD R o ov ctx e₀ c fuel e steps path =
      ⟨.foundDecisionAnchor e ctx.kind.eValue, e :: path, c.insert (e :: path) ctx.kind.eValue⟩ := by
  have hc : (e.cell = ctx.cell ∧ e ≠ e₀) = True := eq_true hE
  cases fuel <;> simp only [traceFromD, hm, hc, ↓reduceIte]

theorem traceFromD_found (fuel : Nat) (e : LatticeHalfEdge) (steps : Nat) (path : List LatticeHalfEdge)
    (v : Parity) (hm : c.lookup e = none) (hE : ¬ (e.cell = ctx.cell ∧ e ≠ e₀))
    (h : probe R ov e.cell e.side = some v) :
    traceFromD R o ov ctx e₀ c fuel e steps path =
      ⟨.foundCoreAnchor e.cell e.side v, e :: path, c.insert (e :: path) v⟩ := by
  cases fuel <;> simp only [traceFromD, hm, hE, ↓reduceIte, h]

theorem traceFromD_axisSelf (fuel : Nat) (e : LatticeHalfEdge) (steps : Nat) (path : List LatticeHalfEdge)
    (hm : c.lookup e = none) (hE : ¬ (e.cell = ctx.cell ∧ e ≠ e₀)) (h : probe R ov e.cell e.side = none)
    (hs : OnMirrorLine e) :
    traceFromD R o ov ctx e₀ c fuel e steps path = ⟨.foundAxis e .self, e :: path, c.insert (e :: path) 0⟩ := by
  have hs' : OnMirrorLine e = True := eq_true hs
  cases fuel <;> simp only [traceFromD, hm, hE, ↓reduceIte, h, hs']

theorem traceFromD_axisMate (fuel : Nat) (e : LatticeHalfEdge) (steps : Nat) (path : List LatticeHalfEdge)
    (hm : c.lookup e = none) (hE : ¬ (e.cell = ctx.cell ∧ e ≠ e₀)) (h : probe R ov e.cell e.side = none)
    (hs : ¬ OnMirrorLine e) (ht : OnMirrorLine ((lookupTiling R o).internal e)) :
    traceFromD R o ov ctx e₀ c fuel e steps path = ⟨.foundAxis e .mate, e :: path, c.insert (e :: path) 0⟩ := by
  have hs' : OnMirrorLine e = False := eq_false hs
  have ht' : OnMirrorLine ((lookupTiling R o).internal e) = True := eq_true ht
  cases fuel <;> simp only [traceFromD, hm, hE, ↓reduceIte, h, hs', ht']

theorem traceFromD_zero_none (e : LatticeHalfEdge) (steps : Nat) (path : List LatticeHalfEdge)
    (hm : c.lookup e = none) (hE : ¬ (e.cell = ctx.cell ∧ e ≠ e₀)) (h : probe R ov e.cell e.side = none)
    (hs : ¬ OnMirrorLine e) (ht : ¬ OnMirrorLine ((lookupTiling R o).internal e)) :
    traceFromD R o ov ctx e₀ c 0 e steps path = ⟨.exhausted e steps, e :: path, c⟩ := by
  have hs' : OnMirrorLine e = False := eq_false hs
  have ht' : OnMirrorLine ((lookupTiling R o).internal e) = False := eq_false ht
  simp only [traceFromD, hm, hE, ↓reduceIte, h, hs', ht']

theorem traceFromD_succ_closed (fuel : Nat) (e : LatticeHalfEdge) (steps : Nat) (path : List LatticeHalfEdge)
    (hm : c.lookup e = none) (hE : ¬ (e.cell = ctx.cell ∧ e ≠ e₀)) (h : probe R ov e.cell e.side = none)
    (hs : ¬ OnMirrorLine e) (ht : ¬ OnMirrorLine ((lookupTiling R o).internal e))
    (hc : traceStep R o e = e₀) :
    traceFromD R o ov ctx e₀ c (fuel + 1) e steps path = ⟨.closedWithoutAnchor, e :: path, c⟩ := by
  have hs' : OnMirrorLine e = False := eq_false hs
  have ht' : OnMirrorLine ((lookupTiling R o).internal e) = False := eq_false ht
  simp only [traceFromD, hm, hE, ↓reduceIte, h, hs', ht', hc]

theorem traceFromD_succ_cont (fuel : Nat) (e : LatticeHalfEdge) (steps : Nat) (path : List LatticeHalfEdge)
    (hm : c.lookup e = none) (hE : ¬ (e.cell = ctx.cell ∧ e ≠ e₀)) (h : probe R ov e.cell e.side = none)
    (hs : ¬ OnMirrorLine e) (ht : ¬ OnMirrorLine ((lookupTiling R o).internal e))
    (hc : traceStep R o e ≠ e₀) :
    traceFromD R o ov ctx e₀ c (fuel + 1) e steps path =
      traceFromD R o ov ctx e₀ c fuel (traceStep R o e) (steps + 1) (e :: path) := by
  have hs' : OnMirrorLine e = False := eq_false hs
  have ht' : OnMirrorLine ((lookupTiling R o).internal e) = False := eq_false ht
  simp only [traceFromD, hm, hE, ↓reduceIte, h, hs', ht', hc]

/-! ### The recorded path, the cache, the outcome states -/

/-- Every recorded key is an incoming key or a directed state of the trace within the fuel. -/
theorem path_memD : ∀ (fuel : Nat) (e : LatticeHalfEdge) (steps : Nat) (path : List LatticeHalfEdge)
    (k : LatticeHalfEdge), k ∈ (traceFromD R o ov ctx e₀ c fuel e steps path).path →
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
      · rw [traceFromD_E R o ov ctx e₀ c 0 e steps path hl hE] at hk
        exact hcons hk
      · rcases hp : probe R ov e.cell e.side with _ | v'
        · by_cases hs : OnMirrorLine e
          · rw [traceFromD_axisSelf R o ov ctx e₀ c 0 e steps path hl hE hp hs] at hk
            exact hcons hk
          · by_cases ht : OnMirrorLine ((lookupTiling R o).internal e)
            · rw [traceFromD_axisMate R o ov ctx e₀ c 0 e steps path hl hE hp hs ht] at hk
              exact hcons hk
            · rw [traceFromD_zero_none R o ov ctx e₀ c e steps path hl hE hp hs ht] at hk
              exact hcons hk
        · rw [traceFromD_found R o ov ctx e₀ c 0 e steps path v' hl hE hp] at hk
          exact hcons hk
    · rw [traceFromD_hit R o ov ctx e₀ c 0 e steps path v hl] at hk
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
      · rw [traceFromD_E R o ov ctx e₀ c (fuel + 1) e steps path hl hE] at hk
        exact hcons hk
      · rcases hp : probe R ov e.cell e.side with _ | v'
        · by_cases hs : OnMirrorLine e
          · rw [traceFromD_axisSelf R o ov ctx e₀ c (fuel + 1) e steps path hl hE hp hs] at hk
            exact hcons hk
          · by_cases ht : OnMirrorLine ((lookupTiling R o).internal e)
            · rw [traceFromD_axisMate R o ov ctx e₀ c (fuel + 1) e steps path hl hE hp hs ht] at hk
              exact hcons hk
            · by_cases hc : traceStep R o e = e₀
              · rw [traceFromD_succ_closed R o ov ctx e₀ c fuel e steps path hl hE hp hs ht hc] at hk
                exact hcons hk
              · rw [traceFromD_succ_cont R o ov ctx e₀ c fuel e steps path hl hE hp hs ht hc] at hk
                rcases ih (traceStep R o e) (steps + 1) (e :: path) k hk with h | ⟨n, hn, hpow⟩
                · exact hcons h
                · refine Or.inr ⟨n + 1, by omega, ?_⟩
                  rw [(lookupTiling R o).curveGraph.power_succ_right]
                  exact hpow
        · rw [traceFromD_found R o ov ctx e₀ c (fuel + 1) e steps path v' hl hE hp] at hk
          exact hcons hk
    · rw [traceFromD_hit R o ov ctx e₀ c (fuel + 1) e steps path v hl] at hk
      exact hcons hk

/-- After a value the cache is the insertion of that value over the observed path. -/
theorem cache_of_valueD : ∀ (fuel : Nat) (e : LatticeHalfEdge) (steps : Nat) (path : List LatticeHalfEdge)
    (v : Parity), (traceFromD R o ov ctx e₀ c fuel e steps path).outcome.value = some v →
    (traceFromD R o ov ctx e₀ c fuel e steps path).cache =
      c.insert (traceFromD R o ov ctx e₀ c fuel e steps path).path v := by
  intro fuel
  induction fuel with
  | zero =>
    intro e steps path v hv
    rcases hl : c.lookup e with _ | v'
    · by_cases hE : e.cell = ctx.cell ∧ e ≠ e₀
      · rw [traceFromD_E R o ov ctx e₀ c 0 e steps path hl hE] at hv ⊢
        cases hv
        rfl
      · rcases hp : probe R ov e.cell e.side with _ | v''
        · by_cases hs : OnMirrorLine e
          · rw [traceFromD_axisSelf R o ov ctx e₀ c 0 e steps path hl hE hp hs] at hv ⊢
            cases hv
            rfl
          · by_cases ht : OnMirrorLine ((lookupTiling R o).internal e)
            · rw [traceFromD_axisMate R o ov ctx e₀ c 0 e steps path hl hE hp hs ht] at hv ⊢
              cases hv
              rfl
            · rw [traceFromD_zero_none R o ov ctx e₀ c e steps path hl hE hp hs ht] at hv
              cases hv
        · rw [traceFromD_found R o ov ctx e₀ c 0 e steps path v'' hl hE hp] at hv ⊢
          cases hv
          rfl
    · rw [traceFromD_hit R o ov ctx e₀ c 0 e steps path v' hl] at hv ⊢
      cases hv
      rfl
  | succ fuel ih =>
    intro e steps path v hv
    rcases hl : c.lookup e with _ | v'
    · by_cases hE : e.cell = ctx.cell ∧ e ≠ e₀
      · rw [traceFromD_E R o ov ctx e₀ c (fuel + 1) e steps path hl hE] at hv ⊢
        cases hv
        rfl
      · rcases hp : probe R ov e.cell e.side with _ | v''
        · by_cases hs : OnMirrorLine e
          · rw [traceFromD_axisSelf R o ov ctx e₀ c (fuel + 1) e steps path hl hE hp hs] at hv ⊢
            cases hv
            rfl
          · by_cases ht : OnMirrorLine ((lookupTiling R o).internal e)
            · rw [traceFromD_axisMate R o ov ctx e₀ c (fuel + 1) e steps path hl hE hp hs ht] at hv ⊢
              cases hv
              rfl
            · by_cases hc : traceStep R o e = e₀
              · rw [traceFromD_succ_closed R o ov ctx e₀ c fuel e steps path hl hE hp hs ht hc] at hv
                cases hv
              · rw [traceFromD_succ_cont R o ov ctx e₀ c fuel e steps path hl hE hp hs ht hc] at hv ⊢
                exact ih (traceStep R o e) (steps + 1) (e :: path) v hv
        · rw [traceFromD_found R o ov ctx e₀ c (fuel + 1) e steps path v'' hl hE hp] at hv ⊢
          cases hv
          rfl
    · rw [traceFromD_hit R o ov ctx e₀ c (fuel + 1) e steps path v' hl] at hv ⊢
      cases hv
      rfl

/-- Without a value the cache is unchanged. -/
theorem cache_of_noneD : ∀ (fuel : Nat) (e : LatticeHalfEdge) (steps : Nat) (path : List LatticeHalfEdge),
    (traceFromD R o ov ctx e₀ c fuel e steps path).outcome.value = none →
    (traceFromD R o ov ctx e₀ c fuel e steps path).cache = c := by
  intro fuel
  induction fuel with
  | zero =>
    intro e steps path hv
    rcases hl : c.lookup e with _ | v'
    · by_cases hE : e.cell = ctx.cell ∧ e ≠ e₀
      · rw [traceFromD_E R o ov ctx e₀ c 0 e steps path hl hE] at hv
        cases hv
      · rcases hp : probe R ov e.cell e.side with _ | v''
        · by_cases hs : OnMirrorLine e
          · rw [traceFromD_axisSelf R o ov ctx e₀ c 0 e steps path hl hE hp hs] at hv
            cases hv
          · by_cases ht : OnMirrorLine ((lookupTiling R o).internal e)
            · rw [traceFromD_axisMate R o ov ctx e₀ c 0 e steps path hl hE hp hs ht] at hv
              cases hv
            · rw [traceFromD_zero_none R o ov ctx e₀ c e steps path hl hE hp hs ht]
        · rw [traceFromD_found R o ov ctx e₀ c 0 e steps path v'' hl hE hp] at hv
          cases hv
    · rw [traceFromD_hit R o ov ctx e₀ c 0 e steps path v' hl] at hv
      cases hv
  | succ fuel ih =>
    intro e steps path hv
    rcases hl : c.lookup e with _ | v'
    · by_cases hE : e.cell = ctx.cell ∧ e ≠ e₀
      · rw [traceFromD_E R o ov ctx e₀ c (fuel + 1) e steps path hl hE] at hv
        cases hv
      · rcases hp : probe R ov e.cell e.side with _ | v''
        · by_cases hs : OnMirrorLine e
          · rw [traceFromD_axisSelf R o ov ctx e₀ c (fuel + 1) e steps path hl hE hp hs] at hv
            cases hv
          · by_cases ht : OnMirrorLine ((lookupTiling R o).internal e)
            · rw [traceFromD_axisMate R o ov ctx e₀ c (fuel + 1) e steps path hl hE hp hs ht] at hv
              cases hv
            · by_cases hc : traceStep R o e = e₀
              · rw [traceFromD_succ_closed R o ov ctx e₀ c fuel e steps path hl hE hp hs ht hc]
              · rw [traceFromD_succ_cont R o ov ctx e₀ c fuel e steps path hl hE hp hs ht hc] at hv ⊢
                exact ih (traceStep R o e) (steps + 1) (e :: path) hv
        · rw [traceFromD_found R o ov ctx e₀ c (fuel + 1) e steps path v'' hl hE hp] at hv
          cases hv
    · rw [traceFromD_hit R o ov ctx e₀ c (fuel + 1) e steps path v' hl] at hv
      cases hv

/-- A cache hit is a directed state whose lookup returned the value. -/
theorem hit_stateD : ∀ (fuel : Nat) (e : LatticeHalfEdge) (steps : Nat) (path : List LatticeHalfEdge)
    (e' : LatticeHalfEdge) (v : Parity),
    (traceFromD R o ov ctx e₀ c fuel e steps path).outcome = .cacheHit e' v →
    ∃ n, n ≤ fuel ∧ (lookupTiling R o).curveGraph.power n e = e' ∧ c.lookup e' = some v := by
  intro fuel
  induction fuel with
  | zero =>
    intro e steps path e' v h
    rcases hl : c.lookup e with _ | v'
    · by_cases hE : e.cell = ctx.cell ∧ e ≠ e₀
      · rw [traceFromD_E R o ov ctx e₀ c 0 e steps path hl hE] at h
        cases h
      · rcases hp : probe R ov e.cell e.side with _ | v''
        · by_cases hs : OnMirrorLine e
          · rw [traceFromD_axisSelf R o ov ctx e₀ c 0 e steps path hl hE hp hs] at h
            cases h
          · by_cases ht : OnMirrorLine ((lookupTiling R o).internal e)
            · rw [traceFromD_axisMate R o ov ctx e₀ c 0 e steps path hl hE hp hs ht] at h
              cases h
            · rw [traceFromD_zero_none R o ov ctx e₀ c e steps path hl hE hp hs ht] at h
              cases h
        · rw [traceFromD_found R o ov ctx e₀ c 0 e steps path v'' hl hE hp] at h
          cases h
    · rw [traceFromD_hit R o ov ctx e₀ c 0 e steps path v' hl] at h
      cases h
      exact ⟨0, Nat.le_refl 0, rfl, hl⟩
  | succ fuel ih =>
    intro e steps path e' v h
    rcases hl : c.lookup e with _ | v'
    · by_cases hE : e.cell = ctx.cell ∧ e ≠ e₀
      · rw [traceFromD_E R o ov ctx e₀ c (fuel + 1) e steps path hl hE] at h
        cases h
      · rcases hp : probe R ov e.cell e.side with _ | v''
        · by_cases hs : OnMirrorLine e
          · rw [traceFromD_axisSelf R o ov ctx e₀ c (fuel + 1) e steps path hl hE hp hs] at h
            cases h
          · by_cases ht : OnMirrorLine ((lookupTiling R o).internal e)
            · rw [traceFromD_axisMate R o ov ctx e₀ c (fuel + 1) e steps path hl hE hp hs ht] at h
              cases h
            · by_cases hc : traceStep R o e = e₀
              · rw [traceFromD_succ_closed R o ov ctx e₀ c fuel e steps path hl hE hp hs ht hc] at h
                cases h
              · rw [traceFromD_succ_cont R o ov ctx e₀ c fuel e steps path hl hE hp hs ht hc] at h
                obtain ⟨n, hn, hpow, hl'⟩ := ih (traceStep R o e) (steps + 1) (e :: path) e' v h
                refine ⟨n + 1, by omega, ?_, hl'⟩
                rw [(lookupTiling R o).curveGraph.power_succ_right]
                exact hpow
        · rw [traceFromD_found R o ov ctx e₀ c (fuel + 1) e steps path v'' hl hE hp] at h
          cases h
    · rw [traceFromD_hit R o ov ctx e₀ c (fuel + 1) e steps path v' hl] at h
      cases h
      exact ⟨0, by omega, rfl, hl⟩

/-- An E outcome is a directed state at the decision cell, distinct from the initial state. -/
theorem foundE_stateD : ∀ (fuel : Nat) (e : LatticeHalfEdge) (steps : Nat) (path : List LatticeHalfEdge)
    (e' : LatticeHalfEdge) (v : Parity),
    (traceFromD R o ov ctx e₀ c fuel e steps path).outcome = .foundDecisionAnchor e' v →
    ∃ n, n ≤ fuel ∧ (lookupTiling R o).curveGraph.power n e = e' ∧ e'.cell = ctx.cell ∧ e' ≠ e₀ ∧
      v = ctx.kind.eValue := by
  intro fuel
  induction fuel with
  | zero =>
    intro e steps path e' v h
    rcases hl : c.lookup e with _ | v'
    · by_cases hE : e.cell = ctx.cell ∧ e ≠ e₀
      · rw [traceFromD_E R o ov ctx e₀ c 0 e steps path hl hE] at h
        cases h
        exact ⟨0, Nat.le_refl 0, rfl, hE.1, hE.2, rfl⟩
      · rcases hp : probe R ov e.cell e.side with _ | v''
        · by_cases hs : OnMirrorLine e
          · rw [traceFromD_axisSelf R o ov ctx e₀ c 0 e steps path hl hE hp hs] at h
            cases h
          · by_cases ht : OnMirrorLine ((lookupTiling R o).internal e)
            · rw [traceFromD_axisMate R o ov ctx e₀ c 0 e steps path hl hE hp hs ht] at h
              cases h
            · rw [traceFromD_zero_none R o ov ctx e₀ c e steps path hl hE hp hs ht] at h
              cases h
        · rw [traceFromD_found R o ov ctx e₀ c 0 e steps path v'' hl hE hp] at h
          cases h
    · rw [traceFromD_hit R o ov ctx e₀ c 0 e steps path v' hl] at h
      cases h
  | succ fuel ih =>
    intro e steps path e' v h
    rcases hl : c.lookup e with _ | v'
    · by_cases hE : e.cell = ctx.cell ∧ e ≠ e₀
      · rw [traceFromD_E R o ov ctx e₀ c (fuel + 1) e steps path hl hE] at h
        cases h
        exact ⟨0, by omega, rfl, hE.1, hE.2, rfl⟩
      · rcases hp : probe R ov e.cell e.side with _ | v''
        · by_cases hs : OnMirrorLine e
          · rw [traceFromD_axisSelf R o ov ctx e₀ c (fuel + 1) e steps path hl hE hp hs] at h
            cases h
          · by_cases ht : OnMirrorLine ((lookupTiling R o).internal e)
            · rw [traceFromD_axisMate R o ov ctx e₀ c (fuel + 1) e steps path hl hE hp hs ht] at h
              cases h
            · by_cases hc : traceStep R o e = e₀
              · rw [traceFromD_succ_closed R o ov ctx e₀ c fuel e steps path hl hE hp hs ht hc] at h
                cases h
              · rw [traceFromD_succ_cont R o ov ctx e₀ c fuel e steps path hl hE hp hs ht hc] at h
                obtain ⟨n, hn, hpow, hcell, hne, hv⟩ := ih (traceStep R o e) (steps + 1) (e :: path) e' v h
                refine ⟨n + 1, by omega, ?_, hcell, hne, hv⟩
                rw [(lookupTiling R o).curveGraph.power_succ_right]
                exact hpow
        · rw [traceFromD_found R o ov ctx e₀ c (fuel + 1) e steps path v'' hl hE hp] at h
          cases h
    · rw [traceFromD_hit R o ov ctx e₀ c (fuel + 1) e steps path v' hl] at h
      cases h

/-- A core-anchor outcome is a directed state whose probe returned the value. -/
theorem foundCore_stateD : ∀ (fuel : Nat) (e : LatticeHalfEdge) (steps : Nat) (path : List LatticeHalfEdge)
    (w : Cell) (k : Side) (v : Parity),
    (traceFromD R o ov ctx e₀ c fuel e steps path).outcome = .foundCoreAnchor w k v →
    ∃ n, n ≤ fuel ∧ (lookupTiling R o).curveGraph.power n e = ⟨w, k⟩ ∧ probe R ov w k = some v := by
  intro fuel
  induction fuel with
  | zero =>
    intro e steps path w k v h
    rcases hl : c.lookup e with _ | v'
    · by_cases hE : e.cell = ctx.cell ∧ e ≠ e₀
      · rw [traceFromD_E R o ov ctx e₀ c 0 e steps path hl hE] at h
        cases h
      · rcases hp : probe R ov e.cell e.side with _ | v''
        · by_cases hs : OnMirrorLine e
          · rw [traceFromD_axisSelf R o ov ctx e₀ c 0 e steps path hl hE hp hs] at h
            cases h
          · by_cases ht : OnMirrorLine ((lookupTiling R o).internal e)
            · rw [traceFromD_axisMate R o ov ctx e₀ c 0 e steps path hl hE hp hs ht] at h
              cases h
            · rw [traceFromD_zero_none R o ov ctx e₀ c e steps path hl hE hp hs ht] at h
              cases h
        · rw [traceFromD_found R o ov ctx e₀ c 0 e steps path v'' hl hE hp] at h
          cases h
          exact ⟨0, Nat.le_refl 0, rfl, hp⟩
    · rw [traceFromD_hit R o ov ctx e₀ c 0 e steps path v' hl] at h
      cases h
  | succ fuel ih =>
    intro e steps path w k v h
    rcases hl : c.lookup e with _ | v'
    · by_cases hE : e.cell = ctx.cell ∧ e ≠ e₀
      · rw [traceFromD_E R o ov ctx e₀ c (fuel + 1) e steps path hl hE] at h
        cases h
      · rcases hp : probe R ov e.cell e.side with _ | v''
        · by_cases hs : OnMirrorLine e
          · rw [traceFromD_axisSelf R o ov ctx e₀ c (fuel + 1) e steps path hl hE hp hs] at h
            cases h
          · by_cases ht : OnMirrorLine ((lookupTiling R o).internal e)
            · rw [traceFromD_axisMate R o ov ctx e₀ c (fuel + 1) e steps path hl hE hp hs ht] at h
              cases h
            · by_cases hc : traceStep R o e = e₀
              · rw [traceFromD_succ_closed R o ov ctx e₀ c fuel e steps path hl hE hp hs ht hc] at h
                cases h
              · rw [traceFromD_succ_cont R o ov ctx e₀ c fuel e steps path hl hE hp hs ht hc] at h
                obtain ⟨n, hn, hpow, hpr⟩ := ih (traceStep R o e) (steps + 1) (e :: path) w k v h
                refine ⟨n + 1, by omega, ?_, hpr⟩
                rw [(lookupTiling R o).curveGraph.power_succ_right]
                exact hpow
        · rw [traceFromD_found R o ov ctx e₀ c (fuel + 1) e steps path v'' hl hE hp] at h
          cases h
          exact ⟨0, by omega, rfl, hp⟩
    · rw [traceFromD_hit R o ov ctx e₀ c (fuel + 1) e steps path v' hl] at h
      cases h

/-- **A D outcome is a directed state within the fuel, carrying the local endpoint witness**: its own midpoint
(self) or its tile mate's midpoint (mate) lies on the mirror line; it was a cache miss. -/
theorem foundAxis_stateD : ∀ (fuel : Nat) (e : LatticeHalfEdge) (steps : Nat) (path : List LatticeHalfEdge)
    (e' : LatticeHalfEdge) (w : AxisEnd),
    (traceFromD R o ov ctx e₀ c fuel e steps path).outcome = .foundAxis e' w →
    ∃ n, n ≤ fuel ∧ (lookupTiling R o).curveGraph.power n e = e' ∧ c.lookup e' = none ∧ AxisWitness R o e' w := by
  intro fuel
  induction fuel with
  | zero =>
    intro e steps path e' w h
    rcases hl : c.lookup e with _ | v'
    · by_cases hE : e.cell = ctx.cell ∧ e ≠ e₀
      · rw [traceFromD_E R o ov ctx e₀ c 0 e steps path hl hE] at h
        cases h
      · rcases hp : probe R ov e.cell e.side with _ | v''
        · by_cases hs : OnMirrorLine e
          · rw [traceFromD_axisSelf R o ov ctx e₀ c 0 e steps path hl hE hp hs] at h
            cases h
            exact ⟨0, Nat.le_refl 0, rfl, hl, hs⟩
          · by_cases ht : OnMirrorLine ((lookupTiling R o).internal e)
            · rw [traceFromD_axisMate R o ov ctx e₀ c 0 e steps path hl hE hp hs ht] at h
              cases h
              exact ⟨0, Nat.le_refl 0, rfl, hl, ht⟩
            · rw [traceFromD_zero_none R o ov ctx e₀ c e steps path hl hE hp hs ht] at h
              cases h
        · rw [traceFromD_found R o ov ctx e₀ c 0 e steps path v'' hl hE hp] at h
          cases h
    · rw [traceFromD_hit R o ov ctx e₀ c 0 e steps path v' hl] at h
      cases h
  | succ fuel ih =>
    intro e steps path e' w h
    rcases hl : c.lookup e with _ | v'
    · by_cases hE : e.cell = ctx.cell ∧ e ≠ e₀
      · rw [traceFromD_E R o ov ctx e₀ c (fuel + 1) e steps path hl hE] at h
        cases h
      · rcases hp : probe R ov e.cell e.side with _ | v''
        · by_cases hs : OnMirrorLine e
          · rw [traceFromD_axisSelf R o ov ctx e₀ c (fuel + 1) e steps path hl hE hp hs] at h
            cases h
            exact ⟨0, by omega, rfl, hl, hs⟩
          · by_cases ht : OnMirrorLine ((lookupTiling R o).internal e)
            · rw [traceFromD_axisMate R o ov ctx e₀ c (fuel + 1) e steps path hl hE hp hs ht] at h
              cases h
              exact ⟨0, by omega, rfl, hl, ht⟩
            · by_cases hc : traceStep R o e = e₀
              · rw [traceFromD_succ_closed R o ov ctx e₀ c fuel e steps path hl hE hp hs ht hc] at h
                cases h
              · rw [traceFromD_succ_cont R o ov ctx e₀ c fuel e steps path hl hE hp hs ht hc] at h
                obtain ⟨n, hn, hpow, hl', hw⟩ := ih (traceStep R o e) (steps + 1) (e :: path) e' w h
                refine ⟨n + 1, by omega, ?_, hl', hw⟩
                rw [(lookupTiling R o).curveGraph.power_succ_right]
                exact hpow
        · rw [traceFromD_found R o ov ctx e₀ c (fuel + 1) e steps path v'' hl hE hp] at h
          cases h
    · rw [traceFromD_hit R o ov ctx e₀ c (fuel + 1) e steps path v' hl] at h
      cases h

/-- A closed trace saw a cache miss, no E state, a negative probe and NO D — neither endpoint of the local
arc on the mirror line — at every directed state before the return to the initial state. -/
theorem closed_periodD : ∀ (fuel : Nat) (e : LatticeHalfEdge) (steps : Nat) (path : List LatticeHalfEdge),
    (traceFromD R o ov ctx e₀ c fuel e steps path).outcome = .closedWithoutAnchor →
    ∃ m, 0 < m ∧ m ≤ fuel ∧ (lookupTiling R o).curveGraph.power m e = e₀ ∧
      ∀ j, j < m →
        c.lookup ((lookupTiling R o).curveGraph.power j e) = none ∧
        ¬ (((lookupTiling R o).curveGraph.power j e).cell = ctx.cell ∧
            (lookupTiling R o).curveGraph.power j e ≠ e₀) ∧
        probe R ov ((lookupTiling R o).curveGraph.power j e).cell
          ((lookupTiling R o).curveGraph.power j e).side = none ∧
        ¬ OnMirrorLine ((lookupTiling R o).curveGraph.power j e) ∧
        ¬ OnMirrorLine ((lookupTiling R o).internal ((lookupTiling R o).curveGraph.power j e)) := by
  intro fuel
  induction fuel with
  | zero =>
    intro e steps path h
    rcases hl : c.lookup e with _ | v'
    · by_cases hE : e.cell = ctx.cell ∧ e ≠ e₀
      · rw [traceFromD_E R o ov ctx e₀ c 0 e steps path hl hE] at h
        cases h
      · rcases hp : probe R ov e.cell e.side with _ | v''
        · by_cases hs : OnMirrorLine e
          · rw [traceFromD_axisSelf R o ov ctx e₀ c 0 e steps path hl hE hp hs] at h
            cases h
          · by_cases ht : OnMirrorLine ((lookupTiling R o).internal e)
            · rw [traceFromD_axisMate R o ov ctx e₀ c 0 e steps path hl hE hp hs ht] at h
              cases h
            · rw [traceFromD_zero_none R o ov ctx e₀ c e steps path hl hE hp hs ht] at h
              cases h
        · rw [traceFromD_found R o ov ctx e₀ c 0 e steps path v'' hl hE hp] at h
          cases h
    · rw [traceFromD_hit R o ov ctx e₀ c 0 e steps path v' hl] at h
      cases h
  | succ fuel ih =>
    intro e steps path h
    rcases hl : c.lookup e with _ | v'
    · by_cases hE : e.cell = ctx.cell ∧ e ≠ e₀
      · rw [traceFromD_E R o ov ctx e₀ c (fuel + 1) e steps path hl hE] at h
        cases h
      · rcases hp : probe R ov e.cell e.side with _ | v''
        · by_cases hs : OnMirrorLine e
          · rw [traceFromD_axisSelf R o ov ctx e₀ c (fuel + 1) e steps path hl hE hp hs] at h
            cases h
          · by_cases ht : OnMirrorLine ((lookupTiling R o).internal e)
            · rw [traceFromD_axisMate R o ov ctx e₀ c (fuel + 1) e steps path hl hE hp hs ht] at h
              cases h
            · by_cases hc : traceStep R o e = e₀
              · refine ⟨1, by omega, by omega, hc, ?_⟩
                intro j hj
                have hj0 : j = 0 := by omega
                subst hj0
                exact ⟨hl, hE, hp, hs, ht⟩
              · rw [traceFromD_succ_cont R o ov ctx e₀ c fuel e steps path hl hE hp hs ht hc] at h
                obtain ⟨m, hm0, hmf, hpow, hinv⟩ := ih (traceStep R o e) (steps + 1) (e :: path) h
                refine ⟨m + 1, by omega, by omega, ?_, ?_⟩
                · rw [(lookupTiling R o).curveGraph.power_succ_right]
                  exact hpow
                · intro j hj
                  cases j with
                  | zero => exact ⟨hl, hE, hp, hs, ht⟩
                  | succ j =>
                    rw [(lookupTiling R o).curveGraph.power_succ_right]
                    exact hinv j (by omega)
        · rw [traceFromD_found R o ov ctx e₀ c (fuel + 1) e steps path v'' hl hE hp] at h
          cases h
    · rw [traceFromD_hit R o ov ctx e₀ c (fuel + 1) e steps path v' hl] at h
      cases h

/-! ### The exact recorded path -/

/-- The terminal relation of a D-aware outcome to the index of the last recorded state: a D outcome is at the
recorded state itself — inspecting the tile mate enters no further state. -/
def TerminalAtD (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor) (e₀ : LatticeHalfEdge)
    (fuel : Nat) (e : LatticeHalfEdge) (steps : Nat) : TraceOutcomeD → Nat → Prop
  | .cacheHit e' _, t => e' = (lookupTiling R o).curveGraph.power t e
  | .foundDecisionAnchor e' _, t => e' = (lookupTiling R o).curveGraph.power t e
  | .foundCoreAnchor w k _, t => (⟨w, k⟩ : LatticeHalfEdge) = (lookupTiling R o).curveGraph.power t e
  | .foundAxis e' _, t => e' = (lookupTiling R o).curveGraph.power t e
  | .exhausted e' s, t => e' = (lookupTiling R o).curveGraph.power t e ∧ t = fuel ∧ s = steps + fuel
  | .closedWithoutAnchor, t => (lookupTiling R o).curveGraph.power (t + 1) e = e₀ ∧ t + 1 ≤ fuel

/-- **The exact path**: the reverse of the visited prefix up to the last recorded state, appended to the
incoming path, with the terminal relation. -/
theorem traceFromD_path_exact : ∀ (fuel : Nat) (e : LatticeHalfEdge) (steps : Nat) (path : List LatticeHalfEdge),
    ∃ t, t ≤ fuel ∧
      (traceFromD R o ov ctx e₀ c fuel e steps path).path = (visitedPrefix (lookupTiling R o) e t).reverse ++ path ∧
      TerminalAtD R o e₀ fuel e steps (traceFromD R o ov ctx e₀ c fuel e steps path).outcome t := by
  intro fuel
  induction fuel with
  | zero =>
    intro e steps path
    refine ⟨0, Nat.le_refl 0, ?_⟩
    rcases hl : c.lookup e with _ | v
    · by_cases hE : e.cell = ctx.cell ∧ e ≠ e₀
      · rw [traceFromD_E R o ov ctx e₀ c 0 e steps path hl hE]
        exact ⟨rfl, rfl⟩
      · rcases hp : probe R ov e.cell e.side with _ | v'
        · by_cases hs : OnMirrorLine e
          · rw [traceFromD_axisSelf R o ov ctx e₀ c 0 e steps path hl hE hp hs]
            exact ⟨rfl, rfl⟩
          · by_cases ht : OnMirrorLine ((lookupTiling R o).internal e)
            · rw [traceFromD_axisMate R o ov ctx e₀ c 0 e steps path hl hE hp hs ht]
              exact ⟨rfl, rfl⟩
            · rw [traceFromD_zero_none R o ov ctx e₀ c e steps path hl hE hp hs ht]
              exact ⟨rfl, rfl, rfl, rfl⟩
        · rw [traceFromD_found R o ov ctx e₀ c 0 e steps path v' hl hE hp]
          exact ⟨rfl, rfl⟩
    · rw [traceFromD_hit R o ov ctx e₀ c 0 e steps path v hl]
      exact ⟨rfl, rfl⟩
  | succ fuel ih =>
    intro e steps path
    rcases hl : c.lookup e with _ | v
    · by_cases hE : e.cell = ctx.cell ∧ e ≠ e₀
      · refine ⟨0, by omega, ?_⟩
        rw [traceFromD_E R o ov ctx e₀ c (fuel + 1) e steps path hl hE]
        exact ⟨rfl, rfl⟩
      · rcases hp : probe R ov e.cell e.side with _ | v'
        · by_cases hs : OnMirrorLine e
          · refine ⟨0, by omega, ?_⟩
            rw [traceFromD_axisSelf R o ov ctx e₀ c (fuel + 1) e steps path hl hE hp hs]
            exact ⟨rfl, rfl⟩
          · by_cases ht : OnMirrorLine ((lookupTiling R o).internal e)
            · refine ⟨0, by omega, ?_⟩
              rw [traceFromD_axisMate R o ov ctx e₀ c (fuel + 1) e steps path hl hE hp hs ht]
              exact ⟨rfl, rfl⟩
            · by_cases hc : traceStep R o e = e₀
              · refine ⟨0, by omega, ?_⟩
                rw [traceFromD_succ_closed R o ov ctx e₀ c fuel e steps path hl hE hp hs ht hc]
                exact ⟨rfl, hc, by omega⟩
              · rw [traceFromD_succ_cont R o ov ctx e₀ c fuel e steps path hl hE hp hs ht hc]
                obtain ⟨t, ht', hpath, hterm⟩ := ih (traceStep R o e) (steps + 1) (e :: path)
                refine ⟨t + 1, by omega, ?_, ?_⟩
                · rw [hpath, visitedPrefix_succ_reverse]
                  rfl
                · unfold TerminalAtD at hterm ⊢
                  cases hout : (traceFromD R o ov ctx e₀ c fuel (traceStep R o e) (steps + 1) (e :: path)).outcome with
                  | cacheHit e' v' =>
                    rw [hout] at hterm
                    show e' = (lookupTiling R o).curveGraph.power (t + 1) e
                    rw [(lookupTiling R o).curveGraph.power_succ_right]
                    exact hterm
                  | foundDecisionAnchor e' v' =>
                    rw [hout] at hterm
                    show e' = (lookupTiling R o).curveGraph.power (t + 1) e
                    rw [(lookupTiling R o).curveGraph.power_succ_right]
                    exact hterm
                  | foundCoreAnchor w k v' =>
                    rw [hout] at hterm
                    show (⟨w, k⟩ : LatticeHalfEdge) = (lookupTiling R o).curveGraph.power (t + 1) e
                    rw [(lookupTiling R o).curveGraph.power_succ_right]
                    exact hterm
                  | foundAxis e' w =>
                    rw [hout] at hterm
                    show e' = (lookupTiling R o).curveGraph.power (t + 1) e
                    rw [(lookupTiling R o).curveGraph.power_succ_right]
                    exact hterm
                  | exhausted e' s =>
                    rw [hout] at hterm
                    obtain ⟨h1, h2, h3⟩ := hterm
                    show e' = (lookupTiling R o).curveGraph.power (t + 1) e ∧ t + 1 = fuel + 1 ∧ s = steps + (fuel + 1)
                    refine ⟨?_, by omega, by omega⟩
                    rw [(lookupTiling R o).curveGraph.power_succ_right]
                    exact h1
                  | closedWithoutAnchor =>
                    rw [hout] at hterm
                    obtain ⟨h1, h2⟩ := hterm
                    show (lookupTiling R o).curveGraph.power (t + 1 + 1) e = e₀ ∧ t + 1 + 1 ≤ fuel + 1
                    refine ⟨?_, by omega⟩
                    rw [(lookupTiling R o).curveGraph.power_succ_right]
                    exact h1
        · refine ⟨0, by omega, ?_⟩
          rw [traceFromD_found R o ov ctx e₀ c (fuel + 1) e steps path v' hl hE hp]
          exact ⟨rfl, rfl⟩
    · refine ⟨0, by omega, ?_⟩
      rw [traceFromD_hit R o ov ctx e₀ c (fuel + 1) e steps path v hl]
      exact ⟨rfl, rfl⟩

end Operational

section Public
variable (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
  (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (ctx : DecisionContext) (c : CurveCache) (fuel : Nat)

/-- The public tracer's path: the reverse of the visited prefix from the normalised start. -/
theorem traceD_path_exact :
    ∃ t, t ≤ fuel ∧
      (traceD R o ov ctx c fuel).path = (visitedPrefix (lookupTiling R o) (normalise R o ctx.start) t).reverse ∧
      TerminalAtD R o (normalise R o ctx.start) fuel (normalise R o ctx.start) 0 (traceD R o ov ctx c fuel).outcome t := by
  obtain ⟨t, ht, hpath, hterm⟩ :=
    traceFromD_path_exact R o ov ctx (normalise R o ctx.start) c fuel (normalise R o ctx.start) 0 []
  refine ⟨t, ht, ?_, hterm⟩
  rw [← List.append_nil ((visitedPrefix (lookupTiling R o) (normalise R o ctx.start) t).reverse)]
  exact hpath

theorem traceD_path_length : (traceD R o ov ctx c fuel).path.length ≤ fuel + 1 := by
  obtain ⟨t, ht, hpath, _⟩ := traceD_path_exact R o ov ctx c fuel
  rw [hpath, List.length_reverse, visitedPrefix_length]
  omega

/-- Every entry of the resulting cache is an initial entry or an observed key carrying the returned value. -/
theorem traceD_inserted_observed (p : LatticeHalfEdge × Parity) (hp : p ∈ (traceD R o ov ctx c fuel).cache.entries) :
    p ∈ c.entries ∨
      (p.1 ∈ (traceD R o ov ctx c fuel).path ∧ (traceD R o ov ctx c fuel).outcome.value = some p.2) := by
  cases hval : (traceD R o ov ctx c fuel).outcome.value with
  | none =>
    have h := cache_of_noneD R o ov ctx (normalise R o ctx.start) c fuel (normalise R o ctx.start) 0 [] hval
    unfold traceD at h hp
    rw [h] at hp
    exact Or.inl hp
  | some v =>
    have h := cache_of_valueD R o ov ctx (normalise R o ctx.start) c fuel (normalise R o ctx.start) 0 [] v hval
    unfold traceD at h hp
    rw [h] at hp
    rcases (CurveCache.mem_insert_iff _ _ _ p).mp hp with ⟨hk, hv⟩ | h'
    · right
      refine ⟨hk, ?_⟩
      rw [hv]
    · exact Or.inl h'

end Public

/-! ## At an actual return -/

section Actual
variable {R : StoredArcState} {σ₀ : SymbolField} {i : Nat}

/-- **Completeness.** With fuel at least the period, the trace from `power n e₀` ends with a value or a
closure. -/
theorem traceFromD_complete (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (ctx : DecisionContext) (e₀ : LatticeHalfEdge)
    (c : CurveCache) (L : CurvePeriod (tiling (lapIter i σ₀)) e₀) :
    ∀ (fuel n steps : Nat) (path : List LatticeHalfEdge), n < L.length → L.length - n ≤ fuel →
      (∃ v, (traceFromD R o ov ctx e₀ c fuel ((tiling (lapIter i σ₀)).curveGraph.power n e₀) steps path).outcome.value =
        some v) ∨
      (traceFromD R o ov ctx e₀ c fuel ((tiling (lapIter i σ₀)).curveGraph.power n e₀) steps path).outcome =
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
      · rw [traceFromD_E R o ov ctx e₀ c (fuel + 1) _ steps path hl hE]
        exact Or.inl ⟨_, rfl⟩
      · rcases hp : probe R ov ((tiling (lapIter i σ₀)).curveGraph.power n e₀).cell
          ((tiling (lapIter i σ₀)).curveGraph.power n e₀).side with _ | v'
        · by_cases hs : OnMirrorLine ((tiling (lapIter i σ₀)).curveGraph.power n e₀)
          · rw [traceFromD_axisSelf R o ov ctx e₀ c (fuel + 1) _ steps path hl hE hp hs]
            exact Or.inl ⟨_, rfl⟩
          · by_cases ht : OnMirrorLine ((lookupTiling R o).internal ((tiling (lapIter i σ₀)).curveGraph.power n e₀))
            · rw [traceFromD_axisMate R o ov ctx e₀ c (fuel + 1) _ steps path hl hE hp hs ht]
              exact Or.inl ⟨_, rfl⟩
            · have hstep := traceStep_power hR hb o ho e₀ n
              by_cases hc : traceStep R o ((tiling (lapIter i σ₀)).curveGraph.power n e₀) = e₀
              · rw [traceFromD_succ_closed R o ov ctx e₀ c fuel _ steps path hl hE hp hs ht hc]
                exact Or.inr rfl
              · rw [traceFromD_succ_cont R o ov ctx e₀ c fuel _ steps path hl hE hp hs ht hc, hstep]
                have hn1 : n + 1 < L.length := by
                  rcases Nat.lt_or_ge (n + 1) L.length with h | h
                  · exact h
                  · exfalso
                    apply hc
                    rw [hstep, show n + 1 = L.length by omega]
                    exact L.period
                exact ih (n + 1) (steps + 1) _ hn1 (by omega)
        · rw [traceFromD_found R o ov ctx e₀ c (fuel + 1) _ steps path v' hl hE hp]
          exact Or.inl ⟨_, rfl⟩
    · rw [traceFromD_hit R o ov ctx e₀ c (fuel + 1) _ steps path v hl]
      exact Or.inl ⟨_, rfl⟩

theorem traceD_complete (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (ctx : DecisionContext) (c : CurveCache)
    (L : CurvePeriod (tiling (lapIter i σ₀)) (normalise R o ctx.start)) (fuel : Nat)
    (hf : L.length ≤ fuel) :
    (∃ v, (traceD R o ov ctx c fuel).outcome.value = some v) ∨
      (traceD R o ov ctx c fuel).outcome = .closedWithoutAnchor :=
  traceFromD_complete hR hb o ho ov ctx (normalise R o ctx.start) c L fuel 0 0 [] L.positive (by omega)

theorem exists_sufficient_fuelD (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (ctx : DecisionContext) (c : CurveCache) :
    ∃ fuel, (∃ v, (traceD R o ov ctx c fuel).outcome.value = some v) ∨
      (traceD R o ov ctx c fuel).outcome = .closedWithoutAnchor := by
  obtain ⟨L⟩ := exists_curvePeriod_at_return σ₀ hb i (normalise R o ctx.start)
  exact ⟨L.length, traceD_complete hR hb o ho ov ctx c L L.length (Nat.le_refl _)⟩

/-- Every recorded key lies on the starting curve and is an entry half-edge. -/
theorem traceD_path_on_curve (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (ctx : DecisionContext) (c : CurveCache) (fuel : Nat)
    (k : LatticeHalfEdge) (hk : k ∈ (traceD R o ov ctx c fuel).path) :
    (tiling (lapIter i σ₀)).CurveConnected ctx.start k ∧ TruchetOrientation.isEntry k = true := by
  rcases path_memD R o ov ctx (normalise R o ctx.start) c fuel (normalise R o ctx.start) 0 [] k hk with h | ⟨n, _, hn⟩
  · cases h
  · rw [lookupTiling_eq hR hb o ho] at hn
    constructor
    · rw [← hn]
      exact (tiling (lapIter i σ₀)).curveGraph.connected_trans (normalise_connected_actual hR hb o ho ctx.start)
        ((tiling (lapIter i σ₀)).curveGraph.connected_power _ n)
    · rw [← hn, TruchetOrientation.power_entry]
      exact normalise_entry R o ctx.start

/-- **D is sound**: a D outcome gives the actual crossing parity 0 of the starting other arc. The recorded D
state lies on the start's curve, so the start's component meets the mirror line; the start is off the origin
component by validity; the axis-zero theorem applies. No oddness is needed. -/
theorem traceD_axis_sound (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hρ : ReflInvariant σ₀)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (ctx : DecisionContext) (hv : ValidContext σ₀ i ctx)
    (c : CurveCache) (fuel : Nat) (e' : LatticeHalfEdge) (w : AxisEnd)
    (h : (traceD R o ov ctx c fuel).outcome = .foundAxis e' w) : historyParity σ₀ hb i ctx.start = 0 := by
  obtain ⟨n, _, hn, _, hw⟩ := foundAxis_stateD R o ov ctx (normalise R o ctx.start) c fuel (normalise R o ctx.start) 0 [] e' w h
  have hm := hw.endpoint
  rw [lookupTiling_eq hR hb o ho] at hn hm
  have hconn : (tiling (lapIter i σ₀)).CurveConnected ctx.start e' := by
    rw [← hn]
    exact (tiling (lapIter i σ₀)).curveGraph.connected_trans (normalise_connected_actual hR hb o ho ctx.start)
      ((tiling (lapIter i σ₀)).curveGraph.connected_power _ n)
  apply axis_zero σ₀ hb hρ i ctx.start hv.start_off_gamma
  rcases hm with hl | hl
  · exact ⟨e', hconn, hl⟩
  · exact ⟨_, hconn.repairing, hl⟩

/-- **Every returned value is the actual crossing parity of the starting other arc**: a cache hit by the
soundness of the initial cache, a core anchor by `anchorValue_sound`, E by `E_recognised`, D by the axis-zero
theorem. -/
theorem traceD_value_sound (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hi : i % 2 = 1)
    (hρ : ReflInvariant σ₀) (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (hov : VisOracleCorrect σ₀ hb i R.erase ov)
    (ctx : DecisionContext) (hv : ValidContext σ₀ i ctx) (c : CurveCache) (hc : CurveCache.Sound σ₀ hb i c)
    (fuel : Nat) (v : Parity) (h : (traceD R o ov ctx c fuel).outcome.value = some v) :
    historyParity σ₀ hb i ctx.start = v := by
  have hcon : ∀ n, (tiling (lapIter i σ₀)).CurveConnected ctx.start
      ((tiling (lapIter i σ₀)).curveGraph.power n (normalise R o ctx.start)) := fun n =>
    (tiling (lapIter i σ₀)).curveGraph.connected_trans (normalise_connected_actual hR hb o ho ctx.start)
      ((tiling (lapIter i σ₀)).curveGraph.connected_power _ n)
  cases hout : (traceD R o ov ctx c fuel).outcome with
  | cacheHit e' v' =>
    rw [hout] at h
    cases h
    obtain ⟨n, _, hn, hl⟩ := hit_stateD R o ov ctx (normalise R o ctx.start) c fuel (normalise R o ctx.start) 0 [] e' v hout
    rw [lookupTiling_eq hR hb o ho] at hn
    rw [← CurveCache.lookup_sound hc e' v hl, ← hn]
    exact historyParity_connected σ₀ hb i hi (hcon n)
  | foundCoreAnchor w k v' =>
    rw [hout] at h
    cases h
    obtain ⟨n, _, hn, hpr⟩ := foundCore_stateD R o ov ctx (normalise R o ctx.start) c fuel (normalise R o ctx.start) 0 [] w k v hout
    rw [lookupTiling_eq hR hb o ho] at hn
    have hconn : (tiling (lapIter i σ₀)).CurveConnected ctx.start ⟨w, k⟩ := by
      rw [← hn]
      exact hcon n
    exact anchorValue_sound σ₀ hb i hi R.erase hR.erase_realises ctx.start hv.start_off_gamma w k hconn
      (obsOf R ov w) (obsOf_correct hb ov hov w) v hpr
  | foundDecisionAnchor e' v' =>
    rw [hout] at h
    cases h
    obtain ⟨n, _, hn, hcell, hne, hv'⟩ := foundE_stateD R o ov ctx (normalise R o ctx.start) c fuel (normalise R o ctx.start) 0 [] e' v hout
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
  | foundAxis e' w =>
    rw [hout] at h
    cases h
    exact traceD_axis_sound hR hb hρ o ho ov ctx hv c fuel e' w hout
  | closedWithoutAnchor =>
    rw [hout] at h
    cases h
  | exhausted e s =>
    rw [hout] at h
    cases h

/-- **The resulting cache is sound**, and its keys are entry representatives. -/
theorem traceD_cache_sound (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hi : i % 2 = 1)
    (hρ : ReflInvariant σ₀) (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (hov : VisOracleCorrect σ₀ hb i R.erase ov)
    (ctx : DecisionContext) (hv : ValidContext σ₀ i ctx) (c : CurveCache) (hc : CurveCache.Sound σ₀ hb i c)
    (hk : c.KeysEntry) (fuel : Nat) :
    CurveCache.Sound σ₀ hb i (traceD R o ov ctx c fuel).cache ∧ (traceD R o ov ctx c fuel).cache.KeysEntry := by
  cases hval : (traceD R o ov ctx c fuel).outcome.value with
  | none =>
    have h := cache_of_noneD R o ov ctx (normalise R o ctx.start) c fuel (normalise R o ctx.start) 0 [] hval
    unfold traceD
    rw [h]
    exact ⟨hc, hk⟩
  | some v =>
    have hvs := traceD_value_sound hR hb hi hρ o ho ov hov ctx hv c hc fuel v hval
    have hcache := cache_of_valueD R o ov ctx (normalise R o ctx.start) c fuel (normalise R o ctx.start) 0 [] v hval
    unfold traceD
    rw [hcache]
    constructor
    · apply CurveCache.insert_sound hc
      intro k hk'
      have hk'' := traceD_path_on_curve hR hb o ho ov ctx c fuel k hk'
      rw [← hvs]
      exact (historyParity_connected σ₀ hb i hi hk''.1).symm
    · apply CurveCache.insert_keysEntry hk
      intro k hk'
      exact (traceD_path_on_curve hR hb o ho ov ctx c fuel k hk').2

/-- **The decision bit**: p′ = v at node 7, π′ = 1 + v at node 11, for the returned value; D's τ = 0 gives
bit 0 at node 7 and bit 1 at node 11. -/
theorem traceD_decision (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hi : i % 2 = 1)
    (hρ : ReflInvariant σ₀) (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (hov : VisOracleCorrect σ₀ hb i R.erase ov)
    (ctx : DecisionContext) (hv : ValidContext σ₀ i ctx) (c : CurveCache) (hc : CurveCache.Sound σ₀ hb i c)
    (fuel : Nat) (v : Parity) (h : (traceD R o ov ctx c fuel).outcome.value = some v) :
    decisionParity σ₀ i ctx = ctx.kind.bitOf v := by
  rw [hv.decisionParity_eq hb hi, traceD_value_sound hR hb hi hρ o ho ov hov ctx hv c hc fuel v h]

theorem traceD_axis_decision (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hi : i % 2 = 1)
    (hρ : ReflInvariant σ₀) (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (ctx : DecisionContext) (hv : ValidContext σ₀ i ctx)
    (c : CurveCache) (fuel : Nat) (e' : LatticeHalfEdge) (w : AxisEnd)
    (h : (traceD R o ov ctx c fuel).outcome = .foundAxis e' w) :
    decisionParity σ₀ i ctx = ctx.kind.bitOf 0 := by
  rw [hv.decisionParity_eq hb hi, traceD_axis_sound hR hb hρ o ho ov ctx hv c fuel e' w h]

/-! ### Empty-cache corollaries -/

theorem traceD_value_sound_empty (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hi : i % 2 = 1)
    (hρ : ReflInvariant σ₀) (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (hov : VisOracleCorrect σ₀ hb i R.erase ov)
    (ctx : DecisionContext) (hv : ValidContext σ₀ i ctx) (fuel : Nat) (v : Parity)
    (h : (traceD R o ov ctx CurveCache.empty fuel).outcome.value = some v) :
    historyParity σ₀ hb i ctx.start = v :=
  traceD_value_sound hR hb hi hρ o ho ov hov ctx hv CurveCache.empty (CurveCache.empty_sound σ₀ hb i) fuel v h

theorem traceD_decision_empty (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hi : i % 2 = 1)
    (hρ : ReflInvariant σ₀) (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (hov : VisOracleCorrect σ₀ hb i R.erase ov)
    (ctx : DecisionContext) (hv : ValidContext σ₀ i ctx) (fuel : Nat) (v : Parity)
    (h : (traceD R o ov ctx CurveCache.empty fuel).outcome.value = some v) :
    decisionParity σ₀ i ctx = ctx.kind.bitOf v :=
  traceD_decision hR hb hi hρ o ho ov hov ctx hv CurveCache.empty (CurveCache.empty_sound σ₀ hb i) fuel v h

theorem traceD_cache_sound_empty (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hi : i % 2 = 1)
    (hρ : ReflInvariant σ₀) (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (hov : VisOracleCorrect σ₀ hb i R.erase ov)
    (ctx : DecisionContext) (hv : ValidContext σ₀ i ctx) (fuel : Nat) :
    CurveCache.Sound σ₀ hb i (traceD R o ov ctx CurveCache.empty fuel).cache ∧
      (traceD R o ov ctx CurveCache.empty fuel).cache.KeysEntry :=
  traceD_cache_sound hR hb hi hρ o ho ov hov ctx hv CurveCache.empty (CurveCache.empty_sound σ₀ hb i)
    CurveCache.empty_keysEntry fuel

/-! ### Closure and the mirror line -/

/-- **A closed trace certifies that the starting component does not meet the mirror line**: a closed trace
tested D negatively at every state of a period, and a period covers every entry representative of the
component — so no half-edge of the component, entry or exit, has its midpoint on the line. -/
theorem traceD_closed_not_meetsLine (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (ctx : DecisionContext) (c : CurveCache) (fuel : Nat)
    (h : (traceD R o ov ctx c fuel).outcome = .closedWithoutAnchor) :
    ¬ MeetsLine (tiling (lapIter i σ₀)) ctx.start := by
  rintro ⟨q, hq, hl⟩
  obtain ⟨m, hm0, _, hpow, hinv⟩ := closed_periodD R o ov ctx (normalise R o ctx.start) c fuel
    (normalise R o ctx.start) 0 [] h
  rw [lookupTiling_eq hR hb o ho] at hpow hinv
  obtain ⟨L⟩ := exists_curvePeriod_at_return σ₀ hb i (normalise R o ctx.start)
  have hLm : L.length ≤ m := L.length_le m hm0 hpow
  have hq' : (tiling (lapIter i σ₀)).CurveConnected (normalise R o ctx.start) q :=
    (tiling (lapIter i σ₀)).curveGraph.connected_trans
      ((tiling (lapIter i σ₀)).curveGraph.connected_symm (normalise_connected_actual hR hb o ho ctx.start)) hq
  cases hqe : TruchetOrientation.isEntry q with
  | true =>
    obtain ⟨n, hn, hnq⟩ := (L.entry_iff (normalise_entry R o ctx.start) q hqe).mp hq'
    have hneg := (hinv n (by omega)).2.2.2.1
    rw [hnq] at hneg
    exact hneg hl
  | false =>
    have hqe' : TruchetOrientation.isEntry ((tiling (lapIter i σ₀)).internal q) = true := by
      rw [TruchetOrientation.internal_entry, hqe]
      rfl
    have hq'' : (tiling (lapIter i σ₀)).CurveConnected (normalise R o ctx.start) ((tiling (lapIter i σ₀)).internal q) :=
      hq'.repairing
    obtain ⟨n, hn, hnq⟩ := (L.entry_iff (normalise_entry R o ctx.start) _ hqe').mp hq''
    have hneg := (hinv n (by omega)).2.2.2.2
    rw [hnq, Configuration.internal_involutive] at hneg
    exact hneg hl

/-- **A component meeting the mirror line receives a value under adequate fuel** — through the cache, E or a
core anchor if they resolve it first, through D otherwise; it cannot close. -/
theorem traceD_meetsLine_value (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (ctx : DecisionContext) (c : CurveCache)
    (L : CurvePeriod (tiling (lapIter i σ₀)) (normalise R o ctx.start)) (fuel : Nat) (hf : L.length ≤ fuel)
    (hmeet : MeetsLine (tiling (lapIter i σ₀)) ctx.start) :
    ∃ v, (traceD R o ov ctx c fuel).outcome.value = some v := by
  rcases traceD_complete hR hb o ho ov ctx c L fuel hf with h | h
  · exact h
  · exact absurd hmeet (traceD_closed_not_meetsLine hR hb o ho ov ctx c fuel h)

end Actual

end TurmiteLean.Parity
