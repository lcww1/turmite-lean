import TurmiteLean.Parity.CurvePeriod
import TurmiteLean.Parity.Lookups
import TurmiteLean.Parity.Anchors

/-!
# Finite tracing of one T_i curve and recognition of the core anchors

M7_PARITY_REDUCTION.md v4 §4 ("The anchor search"): ANCHOR(b) traces the T_i curve through an arc b of a
decision cell with the T_i rotor field — (K1) on the material, Q_rot elsewhere — one arc at a time by the
frozen step, testing at each cell entered the anchors (B1)–(B3) and (C) (the latter from N on dom(N_i), else
by Q_vis), and declares the curve anchor-free when the trace closes. This module is the one-curve, core-anchor
part of that search as a mathematical state-only function of the refined record, the two domain-restricted
oracles, a starting half-edge and a public fuel budget:

* `lookupTiling R o` is the tiling the lookups see (`Tile.ofRotor` of `rotorLookup`); `traceStep` is the
  EXISTING `curveGraph.Q` of that tiling (exit through the tile mate, then cross to the neighbour), and under
  a correct oracle at an actual return it is the actual Q (`traceStep_eq_Q`);
* `normalise` turns a named starting half-edge into an entry-side directed state: an entry half-edge is
  kept, an exit half-edge is replaced by its in-cell mate under the looked-up tile — the same tile arc, hence
  the same curve (`normalise_connected`) and the same crossing label (`normalise_label`); the starting cell
  is unchanged;
* `probe R ov w k` is `anchorValue` on the erased record at the cell w with the named arc side k, the (C)
  observation taken from the visitedness oracle only off dom(N) (`obsOf`; stored N on dom(N));
* `traceFrom`/`trace`: the order at each directed state e is PROBE e.cell (the starting cell first, so an
  unvisited decision cell is caught by (C) before any move) → if a value is found, `foundCoreAnchor e.cell
  e.side v`; else if the fuel is 0, `exhausted e steps`; else ADVANCE to `traceStep e` and CHECK CLOSURE —
  the advanced state equals the initial directed state — giving `closedWithoutCoreAnchor`, otherwise
  continue with one unit of fuel less. Closure is a positive return to the initial directed state after the
  probe of every state before it; a cell seen again through its other arc is a different directed state and
  never closes the trace.

Proved: completeness — with correct oracles at an actual return and fuel at least the minimal period L of
the normalised start's component (which exists by `exists_curvePeriod_at_return`), the outcome is
`foundCoreAnchor` or `closedWithoutCoreAnchor` (`trace_complete`; the probes cost no fuel, closure is
detected on the L-th advance, so L units suffice); stability of completed outcomes under more fuel
(`traceFrom_stable`); the closure certificate — a closed trace has probed every directed state of one period,
so no (B1)–(B3)/(C) anchor exists at any cell of the curve through any of its arcs
(`trace_closed_certifies`, using `probe_mate` for the exit sides); soundness — every `foundCoreAnchor` value
is the actual crossing parity of the traced curve at T_i (`trace_found_sound`, through `anchorValue_sound`
and `stageCertificate_eq_history`); and the decision formulas by tracing (`node7_trace`, `node11_trace`).
The tracer receives no σ₀, actual tiling, future state, complete curve, crossing label or period; the period
enters only the external sufficiency theorem. Exhaustion is a budget outcome, never a mathematical one. A
closed trace certifies the absence of the CORE anchors only; the (D)/(E) anchors of M7 are outside this
milestone, so "closed" is not "anchor-free" or "residual" in M7's complete sense.

Classical decisions: the branch tests of the lookups and probes are the record's propositions decided
classically; the tracer is a total noncomputable function, the proved operational model, not an extracted
executable implementation.
-/

namespace TurmiteLean.Parity
open Classical

/-! ## Later-stage corollaries of the lookup extensionality across returns -/

theorem rotorLookup1_ext_returns (σ₀ σ₀' : SymbolField) (hb : BlockAligned σ₀) (hb' : BlockAligned σ₀')
    (i i' : Nat) (R : StoredArcState) (hR : RealisesArcs R σ₀ i) (hR' : RealisesArcs R σ₀' i')
    (o o' : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ho' : RotorOracleCorrect σ₀' hb' i' R o') (x : Cell)
    (hx : ∀ h : ¬ R.Material x, o ⟨x, h⟩ = o' ⟨x, h⟩) :
    rotorOf ((W σ₀ (returnTime σ₀ hb.finiteRotorSupport (i + 1))).symbols x) =
      rotorOf ((W σ₀' (returnTime σ₀' hb'.finiteRotorSupport (i' + 1))).symbols x) := by
  rw [← hR.rotorLookup1_correct hb o ho x, ← hR'.rotorLookup1_correct hb' o' ho' x]
  exact R.rotorLookup1_ext o o' x hx

theorem rotorLookup2_ext_returns (σ₀ σ₀' : SymbolField) (hb : BlockAligned σ₀) (hb' : BlockAligned σ₀')
    (i i' : Nat) (R : StoredArcState) (hR : RealisesArcs R σ₀ i) (hR' : RealisesArcs R σ₀' i')
    (o o' : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ho' : RotorOracleCorrect σ₀' hb' i' R o') (x : Cell)
    (hx : ∀ h : ¬ R.Material x, o ⟨x, h⟩ = o' ⟨x, h⟩) :
    rotorOf ((W σ₀ (returnTime σ₀ hb.finiteRotorSupport (i + 2))).symbols x) =
      rotorOf ((W σ₀' (returnTime σ₀' hb'.finiteRotorSupport (i' + 2))).symbols x) := by
  rw [← hR.rotorLookup2_correct hb o ho x, ← hR'.rotorLookup2_correct hb' o' ho' x]
  exact R.rotorLookup2_ext o o' x hx

/-! ## The lookup tiling, the local frozen step and entry-side normalisation -/

/-- The tiling as the lookups see it: K1 on the material, the rotor oracle elsewhere. -/
noncomputable def lookupTiling (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor) :
    Configuration :=
  fun x => Tile.ofRotor (oddColour x) (R.rotorLookup o x)

/-- The local frozen step: the existing Q of the lookup tiling — exit through the tile mate, then cross. -/
noncomputable def traceStep (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (p : LatticeHalfEdge) : LatticeHalfEdge :=
  (lookupTiling R o).curveGraph.Q p

theorem traceStep_eq (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (p : LatticeHalfEdge) :
    traceStep R o p = cross ⟨p.cell, (lookupTiling R o p.cell).mate p.side⟩ := rfl

/-- Entry-side normalisation of a named starting half-edge: kept if it is an entry half-edge, else its
in-cell mate under the looked-up tile (the other half-edge of the same tile arc). -/
noncomputable def normalise (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (p : LatticeHalfEdge) : LatticeHalfEdge :=
  if TruchetOrientation.isEntry p = true then p else (lookupTiling R o).internal p

theorem normalise_entry (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (p : LatticeHalfEdge) : TruchetOrientation.isEntry (normalise R o p) = true := by
  unfold normalise
  by_cases h : TruchetOrientation.isEntry p = true
  · simp only [h, ↓reduceIte]
  · simp only [h, Bool.false_eq_true, ↓reduceIte]
    rw [TruchetOrientation.internal_entry]
    cases hh : TruchetOrientation.isEntry p
    · rfl
    · exact absurd hh h

/-- Normalisation keeps the curve of the lookup tiling (the same tile arc). -/
theorem normalise_connected (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (p : LatticeHalfEdge) : (lookupTiling R o).CurveConnected p (normalise R o p) := by
  unfold normalise
  by_cases h : TruchetOrientation.isEntry p = true
  · simp only [h, ↓reduceIte]
    exact .refl _
  · simp only [h, Bool.false_eq_true, ↓reduceIte]
    exact (AlternatingGraph.Connected.refl (G := (lookupTiling R o).curveGraph) p).repairing

/-- Normalisation keeps the starting cell. -/
theorem normalise_cell (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (p : LatticeHalfEdge) : (normalise R o p).cell = p.cell := by
  unfold normalise
  by_cases h : TruchetOrientation.isEntry p = true
  · simp only [h, ↓reduceIte]
  · simp only [h, Bool.false_eq_true, ↓reduceIte]
    rfl

/-! ## The probe: the core anchor rules at a directed state -/

/-- The (C) observation available to the probe: none on dom(N) (the stored N is used there), the
visitedness oracle's answer off dom(N). -/
noncomputable def obsOf (R : StoredArcState) (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (w : Cell) :
    Option Bool :=
  if h : R.erase.NDom w then none else some (ov ⟨w, h⟩)

/-- The probe at the cell w through the named arc side k: `anchorValue` on the erased record. -/
noncomputable def probe (R : StoredArcState) (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (w : Cell)
    (k : Side) : Option Parity :=
  anchorValue R.erase w k (obsOf R ov w)

theorem obsOf_stored (R : StoredArcState) (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (w : Cell)
    (h : R.erase.NDom w) : obsOf R ov w = none := by
  simp only [obsOf, h, ↓reduceDIte]

theorem obsOf_oracle (R : StoredArcState) (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (w : Cell)
    (h : ¬ R.erase.NDom w) : obsOf R ov w = some (ov ⟨w, h⟩) := by
  simp only [obsOf, h, ↓reduceDIte]

/-! ## The tracer -/

/-- The operational outcomes of a trace. -/
inductive TraceOutcome where
  /-- A core anchor recognised at the cell `w` through the named arc side `k`, with its value. -/
  | foundCoreAnchor (w : Cell) (k : Side) (v : Parity)
  /-- The trace returned to its initial directed state with every probe negative. -/
  | closedWithoutCoreAnchor
  /-- The fuel ran out at the directed state `e` after `steps` advances. -/
  | exhausted (e : LatticeHalfEdge) (steps : Nat)

/-- The fuel-bounded trace from the directed state `e` with the initial state `e₀`: probe, then (if fuel
remains) advance and check closure. -/
noncomputable def traceFrom (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (e₀ : LatticeHalfEdge) :
    Nat → LatticeHalfEdge → Nat → TraceOutcome
  | 0, e, steps =>
    match probe R ov e.cell e.side with
    | some v => .foundCoreAnchor e.cell e.side v
    | none => .exhausted e steps
  | fuel + 1, e, steps =>
    match probe R ov e.cell e.side with
    | some v => .foundCoreAnchor e.cell e.side v
    | none =>
      if traceStep R o e = e₀ then .closedWithoutCoreAnchor
      else traceFrom R o ov e₀ fuel (traceStep R o e) (steps + 1)

/-- The public tracer: the refined record, the two domain-restricted oracles, a starting half-edge and a
fuel budget. -/
noncomputable def trace (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (p₀ : LatticeHalfEdge) (fuel : Nat) : TraceOutcome :=
  traceFrom R o ov (normalise R o p₀) fuel (normalise R o p₀) 0

section Operational
variable (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)
  (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (e₀ : LatticeHalfEdge)

theorem traceFrom_found (fuel : Nat) (e : LatticeHalfEdge) (steps : Nat) (v : Parity)
    (h : probe R ov e.cell e.side = some v) :
    traceFrom R o ov e₀ fuel e steps = .foundCoreAnchor e.cell e.side v := by
  cases fuel <;> simp only [traceFrom, h]

theorem traceFrom_zero_none (e : LatticeHalfEdge) (steps : Nat) (h : probe R ov e.cell e.side = none) :
    traceFrom R o ov e₀ 0 e steps = .exhausted e steps := by
  simp only [traceFrom, h]

theorem traceFrom_succ_closed (fuel : Nat) (e : LatticeHalfEdge) (steps : Nat)
    (h : probe R ov e.cell e.side = none) (hc : traceStep R o e = e₀) :
    traceFrom R o ov e₀ (fuel + 1) e steps = .closedWithoutCoreAnchor := by
  simp only [traceFrom, h, hc, ↓reduceIte]

theorem traceFrom_succ_cont (fuel : Nat) (e : LatticeHalfEdge) (steps : Nat)
    (h : probe R ov e.cell e.side = none) (hc : traceStep R o e ≠ e₀) :
    traceFrom R o ov e₀ (fuel + 1) e steps = traceFrom R o ov e₀ fuel (traceStep R o e) (steps + 1) := by
  simp only [traceFrom, h, hc, ↓reduceIte]

/-- A found anchor is a directed state of the trace, reached within the fuel, whose probe returned the
value. -/
theorem found_state : ∀ (fuel : Nat) (e : LatticeHalfEdge) (steps : Nat) (w : Cell) (k : Side) (v : Parity),
    traceFrom R o ov e₀ fuel e steps = .foundCoreAnchor w k v →
    ∃ n, n ≤ fuel ∧ (lookupTiling R o).curveGraph.power n e = ⟨w, k⟩ ∧ probe R ov w k = some v := by
  intro fuel
  induction fuel with
  | zero =>
    intro e steps w k v h
    rcases hp : probe R ov e.cell e.side with _ | v'
    · rw [traceFrom_zero_none R o ov e₀ e steps hp] at h
      cases h
    · rw [traceFrom_found R o ov e₀ 0 e steps v' hp] at h
      cases h
      exact ⟨0, Nat.le_refl 0, rfl, hp⟩
  | succ fuel ih =>
    intro e steps w k v h
    rcases hp : probe R ov e.cell e.side with _ | v'
    · by_cases hc : traceStep R o e = e₀
      · rw [traceFrom_succ_closed R o ov e₀ fuel e steps hp hc] at h
        cases h
      · rw [traceFrom_succ_cont R o ov e₀ fuel e steps hp hc] at h
        obtain ⟨n, hn, hpow, hpr⟩ := ih (traceStep R o e) (steps + 1) w k v h
        refine ⟨n + 1, by omega, ?_, hpr⟩
        rw [(lookupTiling R o).curveGraph.power_succ_right]
        exact hpow
    · rw [traceFrom_found R o ov e₀ (fuel + 1) e steps v' hp] at h
      cases h
      exact ⟨0, by omega, rfl, hp⟩

/-- A closed trace returned to the initial state after a positive number of advances within the fuel, with
every directed state before the return probed negative. -/
theorem closed_period : ∀ (fuel : Nat) (e : LatticeHalfEdge) (steps : Nat),
    traceFrom R o ov e₀ fuel e steps = .closedWithoutCoreAnchor →
    ∃ m, 0 < m ∧ m ≤ fuel ∧ (lookupTiling R o).curveGraph.power m e = e₀ ∧
      ∀ j, j < m → probe R ov ((lookupTiling R o).curveGraph.power j e).cell
        ((lookupTiling R o).curveGraph.power j e).side = none := by
  intro fuel
  induction fuel with
  | zero =>
    intro e steps h
    rcases hp : probe R ov e.cell e.side with _ | v'
    · rw [traceFrom_zero_none R o ov e₀ e steps hp] at h
      cases h
    · rw [traceFrom_found R o ov e₀ 0 e steps v' hp] at h
      cases h
  | succ fuel ih =>
    intro e steps h
    rcases hp : probe R ov e.cell e.side with _ | v'
    · by_cases hc : traceStep R o e = e₀
      · refine ⟨1, by omega, by omega, hc, ?_⟩
        intro j hj
        have hj0 : j = 0 := by omega
        subst hj0
        exact hp
      · rw [traceFrom_succ_cont R o ov e₀ fuel e steps hp hc] at h
        obtain ⟨m, hm0, hmf, hpow, hpr⟩ := ih (traceStep R o e) (steps + 1) h
        refine ⟨m + 1, by omega, by omega, ?_, ?_⟩
        · rw [(lookupTiling R o).curveGraph.power_succ_right]
          exact hpow
        · intro j hj
          cases j with
          | zero => exact hp
          | succ j =>
            rw [(lookupTiling R o).curveGraph.power_succ_right]
            exact hpr j (by omega)
    · rw [traceFrom_found R o ov e₀ (fuel + 1) e steps v' hp] at h
      cases h

/-- **Stability.** A completed outcome (found or closed) is unchanged by additional fuel (and does not
depend on the step counter, which only labels exhaustion). -/
theorem traceFrom_stable : ∀ (fuel : Nat) (e : LatticeHalfEdge) (steps fuel' steps' : Nat), fuel ≤ fuel' →
    (∀ w k v, traceFrom R o ov e₀ fuel e steps = .foundCoreAnchor w k v →
      traceFrom R o ov e₀ fuel' e steps' = .foundCoreAnchor w k v) ∧
    (traceFrom R o ov e₀ fuel e steps = .closedWithoutCoreAnchor →
      traceFrom R o ov e₀ fuel' e steps' = .closedWithoutCoreAnchor) := by
  intro fuel
  induction fuel with
  | zero =>
    intro e steps fuel' steps' _
    rcases hp : probe R ov e.cell e.side with _ | v'
    · constructor
      · intro w k v h
        rw [traceFrom_zero_none R o ov e₀ e steps hp] at h
        cases h
      · intro h
        rw [traceFrom_zero_none R o ov e₀ e steps hp] at h
        cases h
    · constructor
      · intro w k v h
        rw [traceFrom_found R o ov e₀ 0 e steps v' hp] at h
        rw [traceFrom_found R o ov e₀ fuel' e steps' v' hp]
        exact h
      · intro h
        rw [traceFrom_found R o ov e₀ 0 e steps v' hp] at h
        cases h
  | succ fuel ih =>
    intro e steps fuel' steps' hle
    cases fuel' with
    | zero => exact absurd hle (by omega)
    | succ f'' =>
    rcases hp : probe R ov e.cell e.side with _ | v'
    · by_cases hc : traceStep R o e = e₀
      · rw [traceFrom_succ_closed R o ov e₀ fuel e steps hp hc,
          traceFrom_succ_closed R o ov e₀ f'' e steps' hp hc]
        exact ⟨fun w k v h => (by cases h), fun _ => rfl⟩
      · rw [traceFrom_succ_cont R o ov e₀ fuel e steps hp hc,
          traceFrom_succ_cont R o ov e₀ f'' e steps' hp hc]
        exact ih (traceStep R o e) (steps + 1) f'' (steps' + 1) (by omega)
    · rw [traceFrom_found R o ov e₀ (fuel + 1) e steps v' hp,
        traceFrom_found R o ov e₀ (f'' + 1) e steps' v' hp]
      exact ⟨fun w k v h => h, fun h => by cases h⟩

theorem trace_stable (p₀ : LatticeHalfEdge) (fuel fuel' : Nat) (hle : fuel ≤ fuel') :
    (∀ w k v, trace R o ov p₀ fuel = .foundCoreAnchor w k v → trace R o ov p₀ fuel' = .foundCoreAnchor w k v) ∧
    (trace R o ov p₀ fuel = .closedWithoutCoreAnchor → trace R o ov p₀ fuel' = .closedWithoutCoreAnchor) :=
  traceFrom_stable R o ov (normalise R o p₀) fuel (normalise R o p₀) 0 fuel' 0 hle

end Operational

/-! ## Correspondence with the actual curve at a return -/

section Actual
variable {R : StoredArcState} {σ₀ : SymbolField} {i : Nat}

/-- Under a correct oracle the lookup tiling is the actual T_i tiling. -/
theorem lookupTiling_eq (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o) :
    lookupTiling R o = tiling (lapIter i σ₀) := by
  funext x
  show Tile.ofRotor (oddColour x) (R.rotorLookup o x) = _
  rw [hR.rotorLookup_correct hb o ho x, W_returnTime_symbols σ₀ hb i, tiling_apply]

/-- The local frozen step is the actual Q. -/
theorem traceStep_eq_Q (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o) (p : LatticeHalfEdge) :
    traceStep R o p = (tiling (lapIter i σ₀)).curveGraph.Q p := by
  unfold traceStep
  rw [lookupTiling_eq hR hb o ho]

theorem traceStep_power (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o) (e : LatticeHalfEdge)
    (n : Nat) :
    traceStep R o ((tiling (lapIter i σ₀)).curveGraph.power n e) =
      (tiling (lapIter i σ₀)).curveGraph.power (n + 1) e := by
  rw [traceStep_eq_Q hR hb o ho]
  rfl

/-- Normalisation keeps the actual curve. -/
theorem normalise_connected_actual (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o) (p : LatticeHalfEdge) :
    (tiling (lapIter i σ₀)).CurveConnected p (normalise R o p) := by
  have h := normalise_connected R o p
  rw [lookupTiling_eq hR hb o ho] at h
  exact h

/-- Normalisation keeps the actual crossing label. -/
theorem normalise_label (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hi : i % 2 = 1)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o) (p : LatticeHalfEdge) :
    historyParity σ₀ hb i (normalise R o p) = historyParity σ₀ hb i p := by
  rw [← oddCertificate_τ σ₀ hb i hi, ← oddCertificate_τ σ₀ hb i hi]
  exact ((oddCertificate σ₀ hb i hi).constant_on_connected (normalise_connected_actual hR hb o ho p)).symm

/-- The probe's observation is correct when the visitedness oracle is. -/
theorem obsOf_correct (hb : BlockAligned σ₀) (ov : {u : Cell // ¬ R.erase.NDom u} → Bool)
    (hov : VisOracleCorrect σ₀ hb i R.erase ov) (w : Cell) :
    ObservationCorrect σ₀ hb i w (obsOf R ov w) := by
  intro b hb'
  unfold obsOf at hb'
  split at hb'
  case isTrue h => cases hb'
  case isFalse h =>
    rw [← Option.some.inj hb']
    exact (hov ⟨w, h⟩).symm

/-- The probe is the same through either half-edge of a tile arc (the exit side carries the same anchor
value as the entry side). -/
theorem probe_mate (hR : RealisesArcs R σ₀ i) (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (w : Cell)
    (k : Side) : probe R ov w ((tiling (lapIter i σ₀) w).mate k) = probe R ov w k :=
  anchorValue_mate σ₀ i R.erase hR.erase_realises w k (obsOf R ov w)

/-- **Completeness.** From the directed state `power n e₀` with `n < L` and fuel at least `L − n`, the trace
ends in a found anchor or a closure. -/
theorem traceFrom_complete (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (e₀ : LatticeHalfEdge)
    (L : CurvePeriod (tiling (lapIter i σ₀)) e₀) :
    ∀ (fuel n steps : Nat), n < L.length → L.length - n ≤ fuel →
      (∃ w k v, traceFrom R o ov e₀ fuel ((tiling (lapIter i σ₀)).curveGraph.power n e₀) steps =
        .foundCoreAnchor w k v) ∨
      traceFrom R o ov e₀ fuel ((tiling (lapIter i σ₀)).curveGraph.power n e₀) steps =
        .closedWithoutCoreAnchor := by
  intro fuel
  induction fuel with
  | zero =>
    intro n steps hn hf
    omega
  | succ fuel ih =>
    intro n steps hn hf
    rcases hp : probe R ov ((tiling (lapIter i σ₀)).curveGraph.power n e₀).cell
      ((tiling (lapIter i σ₀)).curveGraph.power n e₀).side with _ | v
    · have hstep := traceStep_power hR hb o ho e₀ n
      by_cases hc : traceStep R o ((tiling (lapIter i σ₀)).curveGraph.power n e₀) = e₀
      · exact Or.inr (traceFrom_succ_closed R o ov e₀ fuel _ steps hp hc)
      · rw [traceFrom_succ_cont R o ov e₀ fuel _ steps hp hc, hstep]
        have hn1 : n + 1 < L.length := by
          rcases Nat.lt_or_ge (n + 1) L.length with h | h
          · exact h
          · exfalso
            apply hc
            rw [hstep, show n + 1 = L.length by omega]
            exact L.period
        exact ih (n + 1) (steps + 1) hn1 (by omega)
    · exact Or.inl ⟨_, _, v, traceFrom_found R o ov e₀ (fuel + 1) _ steps v hp⟩

/-- **A sufficient budget.** With correct oracles and fuel at least the minimal period of the normalised
start's component, the trace finds a core anchor or closes. -/
theorem trace_complete (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (p₀ : LatticeHalfEdge)
    (L : CurvePeriod (tiling (lapIter i σ₀)) (normalise R o p₀)) (fuel : Nat) (hf : L.length ≤ fuel) :
    (∃ w k v, trace R o ov p₀ fuel = .foundCoreAnchor w k v) ∨
      trace R o ov p₀ fuel = .closedWithoutCoreAnchor :=
  traceFrom_complete hR hb o ho ov (normalise R o p₀) L fuel 0 0 L.positive (by omega)

/-- A sufficient finite budget exists at every actual return (from finite rotor support, externally to the
tracer). -/
theorem exists_sufficient_fuel (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (p₀ : LatticeHalfEdge) :
    ∃ fuel, (∃ w k v, trace R o ov p₀ fuel = .foundCoreAnchor w k v) ∨
      trace R o ov p₀ fuel = .closedWithoutCoreAnchor := by
  obtain ⟨L⟩ := exists_curvePeriod_at_return σ₀ hb i (normalise R o p₀)
  exact ⟨L.length, trace_complete hR hb o ho ov p₀ L L.length (Nat.le_refl _)⟩

/-- **The closure certificate (recognition).** A closed trace has probed every directed state of a period: no
core anchor (B1)–(B3), (C) is RECOGNISED by the probe — with the supplied visitedness oracle, whose
correctness is not assumed here — at any cell of the traced curve through any of its arcs. The semantic
reading under both oracle promises (every cell of the curve off cells(Γ_i), cells(Γ_{i+1}), cells(Φ_i) and
visited at T_i) is `trace_closed_semantic` in `SemanticClosure.lean`. (Nothing is said about the (D)/(E)
anchors of M7.) -/
theorem trace_closed_certifies (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (p₀ : LatticeHalfEdge) (fuel : Nat)
    (h : trace R o ov p₀ fuel = .closedWithoutCoreAnchor)
    (L : CurvePeriod (tiling (lapIter i σ₀)) (normalise R o p₀)) (q : LatticeHalfEdge)
    (hq : (tiling (lapIter i σ₀)).CurveConnected (normalise R o p₀) q) :
    probe R ov q.cell q.side = none := by
  obtain ⟨m, hm0, _, hpow, hpr⟩ := closed_period R o ov (normalise R o p₀) fuel (normalise R o p₀) 0 h
  rw [lookupTiling_eq hR hb o ho] at hpow hpr
  have hLm : L.length ≤ m := L.length_le m hm0 hpow
  obtain ⟨n, hn, hq' | hq'⟩ := L.halfEdge_covered (normalise_entry R o p₀) q hq
  · rw [← hq']
    exact hpr n (by omega)
  · have hm := hpr n (by omega)
    rw [hq'] at hm
    have hm' : probe R ov q.cell ((tiling (lapIter i σ₀) q.cell).mate q.side) = none := hm
    rw [probe_mate hR ov q.cell q.side] at hm'
    exact hm'

/-- The closure certificate in terms of the starting half-edge's curve. -/
theorem trace_closed_certifies' (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (p₀ : LatticeHalfEdge) (fuel : Nat)
    (h : trace R o ov p₀ fuel = .closedWithoutCoreAnchor) (q : LatticeHalfEdge)
    (hq : (tiling (lapIter i σ₀)).CurveConnected p₀ q) : probe R ov q.cell q.side = none := by
  obtain ⟨L⟩ := exists_curvePeriod_at_return σ₀ hb i (normalise R o p₀)
  exact trace_closed_certifies hR hb o ho ov p₀ fuel h L q
    ((tiling (lapIter i σ₀)).curveGraph.connected_trans
      ((tiling (lapIter i σ₀)).curveGraph.connected_symm (normalise_connected_actual hR hb o ho p₀)) hq)

/-- **Soundness.** For an odd return, a realising record, correct oracles and a starting half-edge off Γ_i,
every found value is the actual crossing parity of the traced curve at T_i. -/
theorem trace_found_sound (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hi : i % 2 = 1)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (hov : VisOracleCorrect σ₀ hb i R.erase ov)
    (p₀ : LatticeHalfEdge) (hp₀ : ¬ OnGamma (lapIter i σ₀) p₀) (fuel : Nat) (w : Cell) (k : Side)
    (v : Parity) (h : trace R o ov p₀ fuel = .foundCoreAnchor w k v) :
    historyParity σ₀ hb i p₀ = v := by
  obtain ⟨n, _, hn, hpr⟩ := found_state R o ov (normalise R o p₀) fuel (normalise R o p₀) 0 w k v h
  rw [lookupTiling_eq hR hb o ho] at hn
  have h1 := normalise_connected_actual hR hb o ho p₀
  have h2 : (tiling (lapIter i σ₀)).CurveConnected (normalise R o p₀) ⟨w, k⟩ := by
    rw [← hn]
    exact (tiling (lapIter i σ₀)).curveGraph.connected_power _ n
  have hconn := (tiling (lapIter i σ₀)).curveGraph.connected_trans h1 h2
  exact anchorValue_sound σ₀ hb i hi R.erase hR.erase_realises p₀ hp₀ w k hconn (obsOf R ov w)
    (obsOf_correct hb ov hov w) v hpr

/-- The found anchor lies on the traced curve. -/
theorem trace_found_on_curve (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (p₀ : LatticeHalfEdge) (fuel : Nat) (w : Cell)
    (k : Side) (v : Parity) (h : trace R o ov p₀ fuel = .foundCoreAnchor w k v) :
    (tiling (lapIter i σ₀)).CurveConnected p₀ ⟨w, k⟩ ∧ probe R ov w k = some v := by
  obtain ⟨n, _, hn, hpr⟩ := found_state R o ov (normalise R o p₀) fuel (normalise R o p₀) 0 w k v h
  rw [lookupTiling_eq hR hb o ho] at hn
  refine ⟨(tiling (lapIter i σ₀)).curveGraph.connected_trans (normalise_connected_actual hR hb o ho p₀) ?_,
    hpr⟩
  rw [← hn]
  exact (tiling (lapIter i σ₀)).curveGraph.connected_power _ n

end Actual

/-! ## The decision formulas by tracing -/

/-- **Node (7′) by tracing.** The trace from the other-arc side `b` of a node-(7) decision cell that finds
a core anchor returns p′(y), and lap i+3 exchanges y iff the value is 1. K ≠ Γ_i is derived from y being off
K2. -/
theorem node7_trace (σ₀ : SymbolField) (hb : BlockAligned σ₀) (i : Nat) (hi : i % 2 = 1) (y : Cell)
    (h : Node7Domain σ₀ i y) (a : Side) (ha : OnGamma (lapIter (i + 3) σ₀) ⟨y, a⟩) (b : Side)
    (hb1 : b ≠ a) (hb2 : b ≠ (tiling (lapIter (i + 3) σ₀) y).mate a) (R : StoredArcState)
    (hR : RealisesArcs R σ₀ i) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (ho : RotorOracleCorrect σ₀ hb i R o) (ov : {u : Cell // ¬ R.erase.NDom u} → Bool)
    (hov : VisOracleCorrect σ₀ hb i R.erase ov) (fuel : Nat) (w : Cell) (k : Side) (v : Parity)
    (ht : trace R o ov ⟨y, b⟩ fuel = .foundCoreAnchor w k v) :
    parity (lapIter (i + 3) σ₀ y) = v ∧ (ExchangeSet σ₀ (i + 3) y ↔ v = 1) := by
  have h' := h
  obtain ⟨_, _, hk2⟩ := h'
  have hq : ¬ OnGamma (lapIter i σ₀) ⟨y, b⟩ := fun hg => hk2 (Or.inl ⟨b, hg⟩)
  have hv := trace_found_sound hR hb hi o ho ov hov ⟨y, b⟩ hq fuel w k v ht
  rw [node7_history σ₀ hb i hi y h a ha b hb1 hb2, node7_exchange_history σ₀ hb i hi y h a ha b hb1 hb2,
    hv]
  exact ⟨rfl, Iff.rfl⟩

/-- **Node (11′) by tracing.** The trace from the other-arc side `b` of a node-(11) decision cell that finds
a core anchor returns 1 + π′(z). -/
theorem node11_trace (σ₀ : SymbolField) (hb : BlockAligned σ₀) (i : Nat) (hi : i % 2 = 1) (z : Cell)
    (h : Node11Domain σ₀ i z) (f : Side) (hf : AttachedArcs σ₀ (i + 3) ⟨z, f⟩) (b : Side) (hb1 : b ≠ f)
    (hb2 : b ≠ (tiling (lapIter (i + 3) σ₀) z).mate f) (R : StoredArcState) (hR : RealisesArcs R σ₀ i)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (hov : VisOracleCorrect σ₀ hb i R.erase ov) (fuel : Nat)
    (w : Cell) (k : Side) (v : Parity) (ht : trace R o ov ⟨z, b⟩ fuel = .foundCoreAnchor w k v) :
    parity (lapIter (i + 2) σ₀ z) = 1 + v := by
  have h' := h
  obtain ⟨_, hk2⟩ := h'
  have hq : ¬ OnGamma (lapIter i σ₀) ⟨z, b⟩ := fun hg => hk2 (Or.inl ⟨b, hg⟩)
  have hv := trace_found_sound hR hb hi o ho ov hov ⟨z, b⟩ hq fuel w k v ht
  rw [node11_history σ₀ hb i hi z h f hf b hb1 hb2, hv]

end TurmiteLean.Parity
