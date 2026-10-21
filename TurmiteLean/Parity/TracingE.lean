import TurmiteLean.Parity.DecisionAnchor
import TurmiteLean.Parity.SemanticClosure

/-!
# The contextual tracer: the core anchors and the decision-cell anchor E

M7_PARITY_REDUCTION.md v4 §4: the anchor search tests, at each cell entered, "(E) w is the decision cell
itself, entered through its role arc — K then contains both arcs of the cell → return τ_i(K) = 0 at node (7′),
1 at node (11′)" before the (B1)–(B3) membership tests and (C). `traceE` is `trace` with that test: it
receives the refined record, the two domain-restricted oracles, the public `DecisionContext` (kind, cell,
other-arc side) and a fuel budget — no σ₀, history, future state, label, period or externally supplied E
value. The completed `TraceOutcome`, `trace` and `traceQ` are untouched; `TraceOutcomeE` adds the
provenance-distinct outcome `foundDecisionAnchor e v` (E recognised at the directed state e, the curve
value v = `NodeKind.eValue`).

**Order at the directed state e** (after the normalisation of the start to `e₀`, which may ask one rotor
question at the starting cell BEFORE the initial probe): (1) the E test `e.cell = ctx.cell ∧ e ≠ e₀` —
public traversal data only, no oracle question — gives `foundDecisionAnchor e (eValue kind)`; (2) the core
probe (B1–B3, C with the stored N on dom(N), the visitedness oracle off it) gives `foundCoreAnchor`; (3) no
fuel: `exhausted e steps`; (4) advance to `traceStep e`; if it is `e₀`, `closedWithoutAnchor`; else continue
with one unit of fuel less. At the start e = e₀, so the E test does not fire and the starting cell is probed
(including C); a later return to the starting cell through its OTHER arc is a directed state ≠ e₀, caught by
(1) at the next iteration — the closure check (4) fires only on the exact return to e₀, so no such state is
lost to closure. Exhaustion and closure return no parity (`TraceOutcomeE.value = none`).

Proved: completeness with fuel at least the minimal period of the start's component (`traceE_complete`,
`exists_sufficient_fuelE`); stability under more fuel (`traceE_stable`); the found-state and closure
structure (`foundE_state`, `foundCore_state`, `closedE_period`); soundness of every returned value against
the actual crossing parity of the starting other arc (`traceE_value_sound`: a core anchor through
`anchorValue_sound`, E through `E_recognised` and `ValidContext.E_history`); consistency of E with any
recognised core anchor on the same curve (`E_core_consistent`); the decision formulas by tracing
(`traceE_decision`: p′ = v, π′ = 1 + v); completeness of recognition — if a role arc lies on the traced
component, a sufficiently funded trace returns a value through E or an earlier sound core anchor
(`traceE_resolves`); and the closure certificates — no core anchor recognised (`traceE_closed_certifies`),
the semantic reading under both oracle promises (`traceE_closed_semantic`), and no E for this context
(`traceE_closed_no_E`). Closure is not "anchor-free" or "residual" in M7's complete sense: the axis anchor
(D) is outside this milestone.
-/

namespace TurmiteLean.Parity
open Classical

/-- The outcomes of the contextual tracer; E has its own constructor. -/
inductive TraceOutcomeE where
  | foundCoreAnchor (w : Cell) (k : Side) (v : Parity)
  | foundDecisionAnchor (e : LatticeHalfEdge) (v : Parity)
  | closedWithoutAnchor
  | exhausted (e : LatticeHalfEdge) (steps : Nat)

/-- The returned curve value, if any: none on closure and exhaustion. -/
def TraceOutcomeE.value : TraceOutcomeE → Option Parity
  | .foundCoreAnchor _ _ v => some v
  | .foundDecisionAnchor _ v => some v
  | .closedWithoutAnchor => none
  | .exhausted _ _ => none

/-- The contextual trace from the directed state `e` with the initial state `e₀`: E test, probe, fuel,
advance and closure check, in that order. -/
noncomputable def traceFromE (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (ctx : DecisionContext) (e₀ : LatticeHalfEdge) :
    Nat → LatticeHalfEdge → Nat → TraceOutcomeE
  | 0, e, steps =>
    if e.cell = ctx.cell ∧ e ≠ e₀ then .foundDecisionAnchor e ctx.kind.eValue
    else
      match probe R ov e.cell e.side with
      | some v => .foundCoreAnchor e.cell e.side v
      | none => .exhausted e steps
  | fuel + 1, e, steps =>
    if e.cell = ctx.cell ∧ e ≠ e₀ then .foundDecisionAnchor e ctx.kind.eValue
    else
      match probe R ov e.cell e.side with
      | some v => .foundCoreAnchor e.cell e.side v
      | none =>
        if traceStep R o e = e₀ then .closedWithoutAnchor
        else traceFromE R o ov ctx e₀ fuel (traceStep R o e) (steps + 1)

/-- The public contextual tracer. -/
noncomputable def traceE (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (ctx : DecisionContext) (fuel : Nat) : TraceOutcomeE :=
  traceFromE R o ov ctx (normalise R o ctx.start) fuel (normalise R o ctx.start) 0

section Operational
variable (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
  (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (ctx : DecisionContext) (e₀ : LatticeHalfEdge)

theorem traceFromE_E (fuel : Nat) (e : LatticeHalfEdge) (steps : Nat) (hE : e.cell = ctx.cell ∧ e ≠ e₀) :
    traceFromE R o ov ctx e₀ fuel e steps = .foundDecisionAnchor e ctx.kind.eValue := by
  have hc : (e.cell = ctx.cell ∧ e ≠ e₀) = True := eq_true hE
  cases fuel <;> simp only [traceFromE, hc, ↓reduceIte]

theorem traceFromE_found (fuel : Nat) (e : LatticeHalfEdge) (steps : Nat) (v : Parity)
    (hE : ¬ (e.cell = ctx.cell ∧ e ≠ e₀)) (h : probe R ov e.cell e.side = some v) :
    traceFromE R o ov ctx e₀ fuel e steps = .foundCoreAnchor e.cell e.side v := by
  cases fuel <;> simp only [traceFromE, hE, ↓reduceIte, h]

theorem traceFromE_zero_none (e : LatticeHalfEdge) (steps : Nat) (hE : ¬ (e.cell = ctx.cell ∧ e ≠ e₀))
    (h : probe R ov e.cell e.side = none) : traceFromE R o ov ctx e₀ 0 e steps = .exhausted e steps := by
  simp only [traceFromE, hE, ↓reduceIte, h]

theorem traceFromE_succ_closed (fuel : Nat) (e : LatticeHalfEdge) (steps : Nat)
    (hE : ¬ (e.cell = ctx.cell ∧ e ≠ e₀)) (h : probe R ov e.cell e.side = none) (hc : traceStep R o e = e₀) :
    traceFromE R o ov ctx e₀ (fuel + 1) e steps = .closedWithoutAnchor := by
  simp only [traceFromE, hE, ↓reduceIte, h, hc]

theorem traceFromE_succ_cont (fuel : Nat) (e : LatticeHalfEdge) (steps : Nat)
    (hE : ¬ (e.cell = ctx.cell ∧ e ≠ e₀)) (h : probe R ov e.cell e.side = none) (hc : traceStep R o e ≠ e₀) :
    traceFromE R o ov ctx e₀ (fuel + 1) e steps =
      traceFromE R o ov ctx e₀ fuel (traceStep R o e) (steps + 1) := by
  simp only [traceFromE, hE, ↓reduceIte, h, hc]

/-- An E outcome is a directed state of the trace at the decision cell, distinct from the initial state,
reached within the fuel, with the kind's E value. -/
theorem foundE_state : ∀ (fuel : Nat) (e : LatticeHalfEdge) (steps : Nat) (e' : LatticeHalfEdge) (v : Parity),
    traceFromE R o ov ctx e₀ fuel e steps = .foundDecisionAnchor e' v →
    ∃ n, n ≤ fuel ∧ (lookupTiling R o).curveGraph.power n e = e' ∧ e'.cell = ctx.cell ∧ e' ≠ e₀ ∧
      v = ctx.kind.eValue := by
  intro fuel
  induction fuel with
  | zero =>
    intro e steps e' v h
    by_cases hE : e.cell = ctx.cell ∧ e ≠ e₀
    · rw [traceFromE_E R o ov ctx e₀ 0 e steps hE] at h
      cases h
      exact ⟨0, Nat.le_refl 0, rfl, hE.1, hE.2, rfl⟩
    · rcases hp : probe R ov e.cell e.side with _ | v'
      · rw [traceFromE_zero_none R o ov ctx e₀ e steps hE hp] at h
        cases h
      · rw [traceFromE_found R o ov ctx e₀ 0 e steps v' hE hp] at h
        cases h
  | succ fuel ih =>
    intro e steps e' v h
    by_cases hE : e.cell = ctx.cell ∧ e ≠ e₀
    · rw [traceFromE_E R o ov ctx e₀ (fuel + 1) e steps hE] at h
      cases h
      exact ⟨0, by omega, rfl, hE.1, hE.2, rfl⟩
    · rcases hp : probe R ov e.cell e.side with _ | v'
      · by_cases hc : traceStep R o e = e₀
        · rw [traceFromE_succ_closed R o ov ctx e₀ fuel e steps hE hp hc] at h
          cases h
        · rw [traceFromE_succ_cont R o ov ctx e₀ fuel e steps hE hp hc] at h
          obtain ⟨n, hn, hpow, hcell, hne, hv⟩ := ih (traceStep R o e) (steps + 1) e' v h
          refine ⟨n + 1, by omega, ?_, hcell, hne, hv⟩
          rw [(lookupTiling R o).curveGraph.power_succ_right]
          exact hpow
      · rw [traceFromE_found R o ov ctx e₀ (fuel + 1) e steps v' hE hp] at h
        cases h

/-- A core-anchor outcome is a directed state of the trace whose probe returned the value. -/
theorem foundCore_state : ∀ (fuel : Nat) (e : LatticeHalfEdge) (steps : Nat) (w : Cell) (k : Side) (v : Parity),
    traceFromE R o ov ctx e₀ fuel e steps = .foundCoreAnchor w k v →
    ∃ n, n ≤ fuel ∧ (lookupTiling R o).curveGraph.power n e = ⟨w, k⟩ ∧ probe R ov w k = some v := by
  intro fuel
  induction fuel with
  | zero =>
    intro e steps w k v h
    by_cases hE : e.cell = ctx.cell ∧ e ≠ e₀
    · rw [traceFromE_E R o ov ctx e₀ 0 e steps hE] at h
      cases h
    · rcases hp : probe R ov e.cell e.side with _ | v'
      · rw [traceFromE_zero_none R o ov ctx e₀ e steps hE hp] at h
        cases h
      · rw [traceFromE_found R o ov ctx e₀ 0 e steps v' hE hp] at h
        cases h
        exact ⟨0, Nat.le_refl 0, rfl, hp⟩
  | succ fuel ih =>
    intro e steps w k v h
    by_cases hE : e.cell = ctx.cell ∧ e ≠ e₀
    · rw [traceFromE_E R o ov ctx e₀ (fuel + 1) e steps hE] at h
      cases h
    · rcases hp : probe R ov e.cell e.side with _ | v'
      · by_cases hc : traceStep R o e = e₀
        · rw [traceFromE_succ_closed R o ov ctx e₀ fuel e steps hE hp hc] at h
          cases h
        · rw [traceFromE_succ_cont R o ov ctx e₀ fuel e steps hE hp hc] at h
          obtain ⟨n, hn, hpow, hpr⟩ := ih (traceStep R o e) (steps + 1) w k v h
          refine ⟨n + 1, by omega, ?_, hpr⟩
          rw [(lookupTiling R o).curveGraph.power_succ_right]
          exact hpow
      · rw [traceFromE_found R o ov ctx e₀ (fuel + 1) e steps v' hE hp] at h
        cases h
        exact ⟨0, by omega, rfl, hp⟩

/-- A closed contextual trace returned to the initial state after a positive number of advances within the
fuel, with no E state and a negative probe at every directed state before the return. -/
theorem closedE_period : ∀ (fuel : Nat) (e : LatticeHalfEdge) (steps : Nat),
    traceFromE R o ov ctx e₀ fuel e steps = .closedWithoutAnchor →
    ∃ m, 0 < m ∧ m ≤ fuel ∧ (lookupTiling R o).curveGraph.power m e = e₀ ∧
      ∀ j, j < m →
        ¬ (((lookupTiling R o).curveGraph.power j e).cell = ctx.cell ∧
            (lookupTiling R o).curveGraph.power j e ≠ e₀) ∧
        probe R ov ((lookupTiling R o).curveGraph.power j e).cell
          ((lookupTiling R o).curveGraph.power j e).side = none := by
  intro fuel
  induction fuel with
  | zero =>
    intro e steps h
    by_cases hE : e.cell = ctx.cell ∧ e ≠ e₀
    · rw [traceFromE_E R o ov ctx e₀ 0 e steps hE] at h
      cases h
    · rcases hp : probe R ov e.cell e.side with _ | v'
      · rw [traceFromE_zero_none R o ov ctx e₀ e steps hE hp] at h
        cases h
      · rw [traceFromE_found R o ov ctx e₀ 0 e steps v' hE hp] at h
        cases h
  | succ fuel ih =>
    intro e steps h
    by_cases hE : e.cell = ctx.cell ∧ e ≠ e₀
    · rw [traceFromE_E R o ov ctx e₀ (fuel + 1) e steps hE] at h
      cases h
    · rcases hp : probe R ov e.cell e.side with _ | v'
      · by_cases hc : traceStep R o e = e₀
        · refine ⟨1, by omega, by omega, hc, ?_⟩
          intro j hj
          have hj0 : j = 0 := by omega
          subst hj0
          exact ⟨hE, hp⟩
        · rw [traceFromE_succ_cont R o ov ctx e₀ fuel e steps hE hp hc] at h
          obtain ⟨m, hm0, hmf, hpow, hinv⟩ := ih (traceStep R o e) (steps + 1) h
          refine ⟨m + 1, by omega, by omega, ?_, ?_⟩
          · rw [(lookupTiling R o).curveGraph.power_succ_right]
            exact hpow
          · intro j hj
            cases j with
            | zero => exact ⟨hE, hp⟩
            | succ j =>
              rw [(lookupTiling R o).curveGraph.power_succ_right]
              exact hinv j (by omega)
      · rw [traceFromE_found R o ov ctx e₀ (fuel + 1) e steps v' hE hp] at h
        cases h

/-- **Stability.** Completed outcomes (E, core anchor, closure) are unchanged by additional fuel. -/
theorem traceFromE_stable : ∀ (fuel : Nat) (e : LatticeHalfEdge) (steps fuel' steps' : Nat), fuel ≤ fuel' →
    (∀ e' v, traceFromE R o ov ctx e₀ fuel e steps = .foundDecisionAnchor e' v →
      traceFromE R o ov ctx e₀ fuel' e steps' = .foundDecisionAnchor e' v) ∧
    (∀ w k v, traceFromE R o ov ctx e₀ fuel e steps = .foundCoreAnchor w k v →
      traceFromE R o ov ctx e₀ fuel' e steps' = .foundCoreAnchor w k v) ∧
    (traceFromE R o ov ctx e₀ fuel e steps = .closedWithoutAnchor →
      traceFromE R o ov ctx e₀ fuel' e steps' = .closedWithoutAnchor) := by
  intro fuel
  induction fuel with
  | zero =>
    intro e steps fuel' steps' _
    by_cases hE : e.cell = ctx.cell ∧ e ≠ e₀
    · rw [traceFromE_E R o ov ctx e₀ 0 e steps hE, traceFromE_E R o ov ctx e₀ fuel' e steps' hE]
      exact ⟨fun _ _ h => h, fun _ _ _ h => (by cases h), fun h => (by cases h)⟩
    · rcases hp : probe R ov e.cell e.side with _ | v'
      · rw [traceFromE_zero_none R o ov ctx e₀ e steps hE hp]
        exact ⟨fun _ _ h => (by cases h), fun _ _ _ h => (by cases h), fun h => (by cases h)⟩
      · rw [traceFromE_found R o ov ctx e₀ 0 e steps v' hE hp,
          traceFromE_found R o ov ctx e₀ fuel' e steps' v' hE hp]
        exact ⟨fun _ _ h => (by cases h), fun _ _ _ h => h, fun h => (by cases h)⟩
  | succ fuel ih =>
    intro e steps fuel' steps' hle
    cases fuel' with
    | zero => exact absurd hle (by omega)
    | succ f'' =>
    by_cases hE : e.cell = ctx.cell ∧ e ≠ e₀
    · rw [traceFromE_E R o ov ctx e₀ (fuel + 1) e steps hE, traceFromE_E R o ov ctx e₀ (f'' + 1) e steps' hE]
      exact ⟨fun _ _ h => h, fun _ _ _ h => (by cases h), fun h => (by cases h)⟩
    · rcases hp : probe R ov e.cell e.side with _ | v'
      · by_cases hc : traceStep R o e = e₀
        · rw [traceFromE_succ_closed R o ov ctx e₀ fuel e steps hE hp hc,
            traceFromE_succ_closed R o ov ctx e₀ f'' e steps' hE hp hc]
          exact ⟨fun _ _ h => (by cases h), fun _ _ _ h => (by cases h), fun _ => rfl⟩
        · rw [traceFromE_succ_cont R o ov ctx e₀ fuel e steps hE hp hc,
            traceFromE_succ_cont R o ov ctx e₀ f'' e steps' hE hp hc]
          exact ih (traceStep R o e) (steps + 1) f'' (steps' + 1) (by omega)
      · rw [traceFromE_found R o ov ctx e₀ (fuel + 1) e steps v' hE hp,
          traceFromE_found R o ov ctx e₀ (f'' + 1) e steps' v' hE hp]
        exact ⟨fun _ _ h => (by cases h), fun _ _ _ h => h, fun h => (by cases h)⟩

theorem traceE_stable (fuel fuel' : Nat) (hle : fuel ≤ fuel') (v : Parity)
    (h : (traceE R o ov ctx fuel).value = some v) : (traceE R o ov ctx fuel').value = some v := by
  have hs := traceFromE_stable R o ov ctx (normalise R o ctx.start) fuel (normalise R o ctx.start) 0 fuel' 0 hle
  unfold traceE at h ⊢
  cases hout : traceFromE R o ov ctx (normalise R o ctx.start) fuel (normalise R o ctx.start) 0 with
  | foundCoreAnchor w k v' =>
    rw [hs.2.1 w k v' hout]
    rw [hout] at h
    exact h
  | foundDecisionAnchor e v' =>
    rw [hs.1 e v' hout]
    rw [hout] at h
    exact h
  | closedWithoutAnchor =>
    rw [hout] at h
    cases h
  | exhausted e s =>
    rw [hout] at h
    cases h

theorem traceE_closed_stable (fuel fuel' : Nat) (hle : fuel ≤ fuel')
    (h : traceE R o ov ctx fuel = .closedWithoutAnchor) : traceE R o ov ctx fuel' = .closedWithoutAnchor :=
  (traceFromE_stable R o ov ctx (normalise R o ctx.start) fuel (normalise R o ctx.start) 0 fuel' 0 hle).2.2 h

end Operational

/-! ## Correspondence with the actual curve: completeness, soundness, certificates -/

section Actual
variable {R : StoredArcState} {σ₀ : SymbolField} {i : Nat}

/-- **Completeness.** From the directed state `power n e₀` with `n < L` and fuel at least `L − n`, the
contextual trace ends in E, a core anchor or a closure. -/
theorem traceFromE_complete (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (ctx : DecisionContext) (e₀ : LatticeHalfEdge)
    (L : CurvePeriod (tiling (lapIter i σ₀)) e₀) :
    ∀ (fuel n steps : Nat), n < L.length → L.length - n ≤ fuel →
      (∃ e v, traceFromE R o ov ctx e₀ fuel ((tiling (lapIter i σ₀)).curveGraph.power n e₀) steps =
        .foundDecisionAnchor e v) ∨
      (∃ w k v, traceFromE R o ov ctx e₀ fuel ((tiling (lapIter i σ₀)).curveGraph.power n e₀) steps =
        .foundCoreAnchor w k v) ∨
      traceFromE R o ov ctx e₀ fuel ((tiling (lapIter i σ₀)).curveGraph.power n e₀) steps =
        .closedWithoutAnchor := by
  intro fuel
  induction fuel with
  | zero =>
    intro n steps hn hf
    omega
  | succ fuel ih =>
    intro n steps hn hf
    by_cases hE : ((tiling (lapIter i σ₀)).curveGraph.power n e₀).cell = ctx.cell ∧
        (tiling (lapIter i σ₀)).curveGraph.power n e₀ ≠ e₀
    · exact Or.inl ⟨_, _, traceFromE_E R o ov ctx e₀ (fuel + 1) _ steps hE⟩
    · rcases hp : probe R ov ((tiling (lapIter i σ₀)).curveGraph.power n e₀).cell
        ((tiling (lapIter i σ₀)).curveGraph.power n e₀).side with _ | v
      · have hstep := traceStep_power hR hb o ho e₀ n
        by_cases hc : traceStep R o ((tiling (lapIter i σ₀)).curveGraph.power n e₀) = e₀
        · exact Or.inr (Or.inr (traceFromE_succ_closed R o ov ctx e₀ fuel _ steps hE hp hc))
        · rw [traceFromE_succ_cont R o ov ctx e₀ fuel _ steps hE hp hc, hstep]
          have hn1 : n + 1 < L.length := by
            rcases Nat.lt_or_ge (n + 1) L.length with h | h
            · exact h
            · exfalso
              apply hc
              rw [hstep, show n + 1 = L.length by omega]
              exact L.period
          exact ih (n + 1) (steps + 1) hn1 (by omega)
      · exact Or.inr (Or.inl ⟨_, _, v, traceFromE_found R o ov ctx e₀ (fuel + 1) _ steps v hE hp⟩)

/-- **A sufficient budget**: the minimal period of the normalised start's component. -/
theorem traceE_complete (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (ctx : DecisionContext)
    (L : CurvePeriod (tiling (lapIter i σ₀)) (normalise R o ctx.start)) (fuel : Nat)
    (hf : L.length ≤ fuel) :
    (∃ e v, traceE R o ov ctx fuel = .foundDecisionAnchor e v) ∨
      (∃ w k v, traceE R o ov ctx fuel = .foundCoreAnchor w k v) ∨
      traceE R o ov ctx fuel = .closedWithoutAnchor :=
  traceFromE_complete hR hb o ho ov ctx (normalise R o ctx.start) L fuel 0 0 L.positive (by omega)

/-- A sufficient finite budget exists at every actual return, externally to the tracer. -/
theorem exists_sufficient_fuelE (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (ctx : DecisionContext) :
    ∃ fuel, (∃ e v, traceE R o ov ctx fuel = .foundDecisionAnchor e v) ∨
      (∃ w k v, traceE R o ov ctx fuel = .foundCoreAnchor w k v) ∨
      traceE R o ov ctx fuel = .closedWithoutAnchor := by
  obtain ⟨L⟩ := exists_curvePeriod_at_return σ₀ hb i (normalise R o ctx.start)
  exact ⟨L.length, traceE_complete hR hb o ho ov ctx L L.length (Nat.le_refl _)⟩

/-- **Soundness of a core anchor.** -/
theorem traceE_foundCore_sound (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hi : i % 2 = 1)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (hov : VisOracleCorrect σ₀ hb i R.erase ov)
    (ctx : DecisionContext) (hv : ValidContext σ₀ i ctx) (fuel : Nat) (w : Cell) (k : Side) (v : Parity)
    (h : traceE R o ov ctx fuel = .foundCoreAnchor w k v) : historyParity σ₀ hb i ctx.start = v := by
  obtain ⟨n, _, hn, hpr⟩ := foundCore_state R o ov ctx (normalise R o ctx.start) fuel
    (normalise R o ctx.start) 0 w k v h
  rw [lookupTiling_eq hR hb o ho] at hn
  have h1 := normalise_connected_actual hR hb o ho ctx.start
  have h2 : (tiling (lapIter i σ₀)).CurveConnected (normalise R o ctx.start) ⟨w, k⟩ := by
    rw [← hn]
    exact (tiling (lapIter i σ₀)).curveGraph.connected_power _ n
  exact anchorValue_sound σ₀ hb i hi R.erase hR.erase_realises ctx.start hv.start_off_gamma w k
    ((tiling (lapIter i σ₀)).curveGraph.connected_trans h1 h2) (obsOf R ov w) (obsOf_correct hb ov hov w) v hpr

/-- **Soundness of E.** The E state is an entry half-edge at the decision cell on the traced curve,
distinct from the initial state; by `E_recognised` it lies on a role arc, so the curve's parity is the
kind's E value. -/
theorem traceE_foundE_sound (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hi : i % 2 = 1)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (ctx : DecisionContext) (hv : ValidContext σ₀ i ctx)
    (fuel : Nat) (e : LatticeHalfEdge) (v : Parity) (h : traceE R o ov ctx fuel = .foundDecisionAnchor e v) :
    historyParity σ₀ hb i ctx.start = v := by
  obtain ⟨n, _, hn, hcell, hne, hv'⟩ := foundE_state R o ov ctx (normalise R o ctx.start) fuel
    (normalise R o ctx.start) 0 e v h
  rw [lookupTiling_eq hR hb o ho] at hn
  subst hv'
  have he : TruchetOrientation.isEntry e = true := by
    rw [← hn, TruchetOrientation.power_entry]
    exact normalise_entry R o ctx.start
  have hconn : (tiling (lapIter i σ₀)).CurveConnected ctx.start e := by
    rw [← hn]
    exact (tiling (lapIter i σ₀)).curveGraph.connected_trans (normalise_connected_actual hR hb o ho ctx.start)
      ((tiling (lapIter i σ₀)).curveGraph.connected_power _ n)
  obtain ⟨r, hr, _, hab⟩ := E_recognised hR hb o ho ctx hv e he hcell hne hconn
  exact hv.E_history hb hi r hr hab

/-- **Every returned value is the actual crossing parity of the starting other arc.** -/
theorem traceE_value_sound (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hi : i % 2 = 1)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (hov : VisOracleCorrect σ₀ hb i R.erase ov)
    (ctx : DecisionContext) (hv : ValidContext σ₀ i ctx) (fuel : Nat) (v : Parity)
    (h : (traceE R o ov ctx fuel).value = some v) : historyParity σ₀ hb i ctx.start = v := by
  cases hout : traceE R o ov ctx fuel with
  | foundCoreAnchor w k v' =>
    rw [hout] at h
    cases h
    exact traceE_foundCore_sound hR hb hi o ho ov hov ctx hv fuel w k v hout
  | foundDecisionAnchor e v' =>
    rw [hout] at h
    cases h
    exact traceE_foundE_sound hR hb hi o ho ov ctx hv fuel e v hout
  | closedWithoutAnchor =>
    rw [hout] at h
    cases h
  | exhausted e s =>
    rw [hout] at h
    cases h

/-- **Consistency of E with a core anchor on the same curve**: a recognised core anchor on the traced curve
and a role arc on it give the same value. -/
theorem E_core_consistent (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hi : i % 2 = 1)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (hov : VisOracleCorrect σ₀ hb i R.erase ov)
    (ctx : DecisionContext) (hv : ValidContext σ₀ i ctx) (w : Cell) (k : Side)
    (hk : (tiling (lapIter i σ₀)).CurveConnected ctx.start ⟨w, k⟩) (v : Parity)
    (hpr : probe R ov w k = some v) (r : Side) (hr : ctx.RoleSide σ₀ i r)
    (hab : (tiling (lapIter i σ₀)).CurveConnected ctx.start ⟨ctx.cell, r⟩) : v = ctx.kind.eValue := by
  rw [← anchorValue_sound σ₀ hb i hi R.erase hR.erase_realises ctx.start hv.start_off_gamma w k hk
    (obsOf R ov w) (obsOf_correct hb ov hov w) v hpr]
  exact hv.E_history hb hi r hr hab

/-- **The decision formulas by contextual tracing**: p′ = v at node (7′), π′ = 1 + v at node (11′), for the
returned value v. -/
theorem traceE_decision (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hi : i % 2 = 1)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (hov : VisOracleCorrect σ₀ hb i R.erase ov)
    (ctx : DecisionContext) (hv : ValidContext σ₀ i ctx) (fuel : Nat) (v : Parity)
    (h : (traceE R o ov ctx fuel).value = some v) : decisionParity σ₀ i ctx = ctx.kind.bitOf v := by
  rw [hv.decisionParity_eq hb hi, traceE_value_sound hR hb hi o ho ov hov ctx hv fuel v h]

/-- The role entry state and the normalised start are distinct directed states at the decision cell. -/
theorem role_entry_ne_start (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ctx : DecisionContext) (hv : ValidContext σ₀ i ctx) (r : Side) (hor : ctx.OtherArc σ₀ i r) :
    (⟨ctx.cell, arcEntry (oddColour ctx.cell) (tiling (lapIter i σ₀) ctx.cell) r⟩ : LatticeHalfEdge) ≠
      normalise R o ctx.start := by
  rw [normalise_eq_arcEntry hR hb o ho ctx.start]
  intro h
  have hs : arcEntry (oddColour ctx.cell) (tiling (lapIter i σ₀) ctx.cell) r =
      arcEntry (oddColour ctx.cell) (tiling (lapIter i σ₀) ctx.cell) ctx.other :=
    congrArg HalfEdge.side h
  have ht := hv.tile_eq
  have hab : r ≠ ctx.other := fun e => hor.1 e.symm
  have ham : r ≠ (tiling (lapIter i σ₀) ctx.cell).mate ctx.other := by
    intro e
    apply hor.2
    rw [ht, e, Tile.mate_involutive]
  rcases arcEntry_pair (oddColour ctx.cell) (tiling (lapIter i σ₀) ctx.cell) ctx.other r hab ham with
    ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2] at hs
    exact entryPair_ne (oddColour ctx.cell) hs.symm
  · rw [h1, h2] at hs
    exact entryPair_ne (oddColour ctx.cell) hs

/-- **Completeness of recognition.** If a role arc lies on the traced component, a trace with fuel at least
the component's period returns a value — through E or an earlier sound core anchor; it cannot close. -/
theorem traceE_resolves (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (ctx : DecisionContext) (hv : ValidContext σ₀ i ctx)
    (r : Side) (hor : ctx.OtherArc σ₀ i r)
    (hab : (tiling (lapIter i σ₀)).CurveConnected ctx.start ⟨ctx.cell, r⟩)
    (L : CurvePeriod (tiling (lapIter i σ₀)) (normalise R o ctx.start)) (fuel : Nat)
    (hf : L.length ≤ fuel) : ∃ v, (traceE R o ov ctx fuel).value = some v := by
  rcases traceE_complete hR hb o ho ov ctx L fuel hf with ⟨e, v, h⟩ | ⟨w, k, v, h⟩ | h
  · exact ⟨v, by rw [h]; rfl⟩
  · exact ⟨v, by rw [h]; rfl⟩
  · exfalso
    obtain ⟨m, hm0, _, hpow, hinv⟩ := closedE_period R o ov ctx (normalise R o ctx.start) fuel
      (normalise R o ctx.start) 0 h
    rw [lookupTiling_eq hR hb o ho] at hpow hinv
    have hLm : L.length ≤ m := L.length_le m hm0 hpow
    -- the role entry state is on the curve and reached within one period
    have hent : TruchetOrientation.isEntry
        (⟨ctx.cell, arcEntry (oddColour ctx.cell) (tiling (lapIter i σ₀) ctx.cell) r⟩ : LatticeHalfEdge) = true := by
      rw [isEntry_eq']
      exact arcEntry_entry _ _ r
    have hcon : (tiling (lapIter i σ₀)).CurveConnected (normalise R o ctx.start)
        ⟨ctx.cell, arcEntry (oddColour ctx.cell) (tiling (lapIter i σ₀) ctx.cell) r⟩ :=
      (tiling (lapIter i σ₀)).curveGraph.connected_trans
        ((tiling (lapIter i σ₀)).curveGraph.connected_symm (normalise_connected_actual hR hb o ho ctx.start))
        ((tiling (lapIter i σ₀)).curveGraph.connected_trans hab
          ((tiling (lapIter i σ₀)).curveGraph.connected_symm (arcEntry_connected _ ctx.cell r)))
    obtain ⟨n, hn, hnr⟩ := (L.entry_iff (normalise_entry R o ctx.start) _ hent).mp hcon
    have := (hinv n (by omega)).1
    apply this
    rw [hnr]
    exact ⟨rfl, role_entry_ne_start hR hb o ho ctx hv r hor⟩

/-- **Closure certificate: no E for this context.** A closed contextual trace shows that no role arc off
whose arc the start lies belongs to the traced curve. -/
theorem traceE_closed_no_E (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (ctx : DecisionContext) (hv : ValidContext σ₀ i ctx)
    (fuel : Nat) (h : traceE R o ov ctx fuel = .closedWithoutAnchor) (r : Side) (hor : ctx.OtherArc σ₀ i r) :
    ¬ (tiling (lapIter i σ₀)).CurveConnected ctx.start ⟨ctx.cell, r⟩ := by
  intro hab
  obtain ⟨L⟩ := exists_curvePeriod_at_return σ₀ hb i (normalise R o ctx.start)
  have hstable := traceE_closed_stable R o ov ctx fuel (max fuel L.length) (Nat.le_max_left _ _) h
  obtain ⟨v, hv'⟩ := traceE_resolves hR hb o ho ov ctx hv r hor hab L (max fuel L.length) (Nat.le_max_right _ _)
  rw [hstable] at hv'
  cases hv'

/-- **Closure certificate: no core anchor recognised** at any half-edge of the traced curve. -/
theorem traceE_closed_certifies (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (ctx : DecisionContext) (fuel : Nat)
    (h : traceE R o ov ctx fuel = .closedWithoutAnchor) (q : LatticeHalfEdge)
    (hq : (tiling (lapIter i σ₀)).CurveConnected ctx.start q) : probe R ov q.cell q.side = none := by
  obtain ⟨L⟩ := exists_curvePeriod_at_return σ₀ hb i (normalise R o ctx.start)
  obtain ⟨m, hm0, _, hpow, hinv⟩ := closedE_period R o ov ctx (normalise R o ctx.start) fuel
    (normalise R o ctx.start) 0 h
  rw [lookupTiling_eq hR hb o ho] at hpow hinv
  have hLm : L.length ≤ m := L.length_le m hm0 hpow
  have hq' : (tiling (lapIter i σ₀)).CurveConnected (normalise R o ctx.start) q :=
    (tiling (lapIter i σ₀)).curveGraph.connected_trans
      ((tiling (lapIter i σ₀)).curveGraph.connected_symm (normalise_connected_actual hR hb o ho ctx.start)) hq
  obtain ⟨n, hn, hq'' | hq''⟩ := L.halfEdge_covered (normalise_entry R o ctx.start) q hq'
  · rw [← hq'']
    exact (hinv n (by omega)).2
  · have hm := (hinv n (by omega)).2
    rw [hq''] at hm
    have hm' : probe R ov q.cell ((tiling (lapIter i σ₀) q.cell).mate q.side) = none := hm
    rw [probe_mate hR ov q.cell q.side] at hm'
    exact hm'

/-- A negative probe, under both oracle promises: the cell is off cells(Γ_i), cells(Γ_{i+1}), cells(Φ_i) and
visited at T_i. -/
theorem probe_none_semantic (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (hov : VisOracleCorrect σ₀ hb i R.erase ov) (w : Cell)
    (s : Side) (hp : probe R ov w s = none) :
    ¬ GammaCells σ₀ i w ∧ ¬ GammaCells σ₀ (i + 1) w ∧ ¬ AttachedCells σ₀ (i + 1) w ∧
      (W σ₀ (returnTime σ₀ hb.finiteRotorSupport i)).visited w = true := by
  obtain ⟨h0, h1, hpi, hN, hov'⟩ := (probe_eq_none_iff R ov w s).mp hp
  have hS := hR.erase_realises
  refine ⟨fun hg => h0 ((hS.gamma0_iff w).mpr hg), fun hg => h1 ((hS.gamma1_iff w).mpr hg), ?_, ?_⟩
  · intro hf
    exact hpi ⟨(hS.fosCell_iff w).mpr hf, h0, h1⟩
  · by_cases hn : R.erase.NDom w
    · rw [W_returnTime_visited σ₀ hb i, ← hS.N_eq w hn]
      exact hN hn
    · rw [← hov ⟨w, hn⟩]
      exact hov' hn

/-- **Semantic closure of a contextual trace**: every cell of the traced curve is off cells(Γ_i),
cells(Γ_{i+1}) and cells(Φ_i) and visited at T_i (with the no-E certificate `traceE_closed_no_E` beside it;
the axis anchor (D) is outside scope). -/
theorem traceE_closed_semantic (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (hov : VisOracleCorrect σ₀ hb i R.erase ov)
    (ctx : DecisionContext) (fuel : Nat) (h : traceE R o ov ctx fuel = .closedWithoutAnchor) (w : Cell)
    (s : Side) (hw : (tiling (lapIter i σ₀)).CurveConnected ctx.start ⟨w, s⟩) :
    ¬ GammaCells σ₀ i w ∧ ¬ GammaCells σ₀ (i + 1) w ∧ ¬ AttachedCells σ₀ (i + 1) w ∧
      (W σ₀ (returnTime σ₀ hb.finiteRotorSupport i)).visited w = true :=
  probe_none_semantic hR hb ov hov w s (traceE_closed_certifies hR hb o ho ov ctx fuel h ⟨w, s⟩ hw)

end Actual

end TurmiteLean.Parity
