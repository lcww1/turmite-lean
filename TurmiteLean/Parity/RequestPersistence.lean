import TurmiteLean.Parity.RequestClosure

/-!
# Request localisation II: three-lap persistence of the component of a closed D-aware trace

**Scope** as in `RequestClosure.lean`: one fixed return T_i of a block-aligned start σ₀, a record realising T_i
and a correct restricted rotor oracle; no visitedness oracle, no oddness, no reflection invariance, no cache
soundness, no answer correctness; nothing for the paper's more general class 𝒜.

**Pure transport.** `visitedIter_add`, `countersIter_add` and `labelsIter_add` (beside the reviewed
`lapIter_add`): n + m laps are m laps after n. `connected_iff_of_untouched`: if every cell of the T(σ) component of
p is untouched by the lap of σ, then the component of p in the tiling after the lap is the same set of half-edges —
a TWO-WAY connectivity equivalence, proved by induction on connectivity in each direction after the reviewed
`unaffected_old_path_new` and `unaffected_new_path_old` (a segment step is tiling-independent; across a tile arc
the in-cell mate is the same because the tile is, `untouched_tile`); `connected_iff_of_untouchedDuring`: the same
across k laps; `component_iff_of_connected` moves such an equivalence along a connection.
`preserved_of_untouchedDuring` is the reviewed P1 transport (`iter_symbol`, `iter_tile`, `iter_counters`,
`iter_labels`, `iter_visited`) read at the absolute returns i + k, k ≤ 3, and `walker_preserved_of_untouchedDuring`
its actual-walker form (`W_returnTime_symbols`, `W_returnTime_counters`, `W_returnTime_visited`, and the actual
crossing parity `historyParity`).

**From closure.** For a closed D-aware trace:

* every cell of the component avoids cells(Γ_{i+2}) (`traceD_closed_not_gamma2`): it avoids cells(Γ_{i+1}) and
  cells(Φ_i) (`traceD_closed_cells`), and the reviewed inclusion cells(Γ_{i+2}) ⊆ cells(Γ_{i+1}) ∪ cells(Φ_i) is
  `gammaCells_succ_subset σ₀ (i + 1)` — used as a theorem, not reintroduced as an assumption;
* so, by the reviewed `untouched_of_not_K2` (¬K2_i, through the identification `K2_iff`, and ¬Γ_{i+2}), every cell
  is untouched during laps i, i+1 and i+2 (`traceD_closed_untouched`), and its symbol, tile, four crossing
  counters, four labels and visitedness are preserved at the returns i+1, i+2, i+3 (`traceD_closed_preserved`;
  actual-walker forms, with the actual crossing parities, `traceD_closed_preserved_actual`);
* the component through the same starting half-edge is THE SAME COMPONENT at the returns i, i+1, i+2 and i+3: the
  two-way equivalence of T_{i+k}- and T_i-connectivity from `ctx.start`, k ≤ 3
  (`traceD_closed_component_persists`; the three instances `traceD_closed_same_component`). The components of
  different tilings live in different quotient types, so this equivalence is how their equality is stated;
* it is not the origin component Γ_{i+k}, k ≤ 3 — no half-edge of it lies on Γ_{i+k} (`traceD_closed_not_onGamma`;
  the T_{i+3} instance, distinctness from the origin component at i+3, is `traceD_closed_distinct_origin`) — and it
  does not meet the mirror line at T_{i+k} (`traceD_closed_not_meetsLine_later`).

**Precision.** Distinct components may share cells: at T_{i+3} a node-(7) decision cell lies on Γ_{i+3}, and the
component through its other arc (the one its context traces) passes the same cell. No cell disjointness from
Γ_{i+3} is claimed (the i+3 statements are about half-edges, not cells). Avoiding K2_i is not avoiding the stored
material — the cells of the lap-i companions A_i are not excluded — and no statement about the material is made.

**Then of an emitted request.** `traceDX_input_not_gamma2`, `traceDX_input_untouched`, `traceDX_input_preserved`,
`traceDX_input_preserved_actual`, `traceDX_input_component_persists`, `traceDX_input_not_onGamma` and
`traceDX_input_not_meetsLine_later` restate these for the component of the request's entry.

Not claimed: any persistence beyond T_{i+3}; anything about the values of the preserved labels.
-/

namespace TurmiteLean.Parity

/-! ## Composition of the stage iterations -/

/-- n + m laps of the visited-set iteration are m laps after n (the companion of the reviewed `lapIter_add`). -/
theorem visitedIter_add (n m : Nat) (σ : SymbolField) (V : Cell → Bool) :
    visitedIter (n + m) σ V = visitedIter m (lapIter n σ) (visitedIter n σ V) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    show visitedIter (n + m + 1) σ V = visitedIter (m + 1) (lapIter n σ) (visitedIter n σ V)
    rw [visitedIter_succ' (n + m) σ V, ih, lapIter_add n m σ,
      ← visitedIter_succ' m (lapIter n σ) (visitedIter n σ V)]

/-- n + m laps of the abstract crossing-counter iteration are m laps after n. -/
theorem countersIter_add (n m : Nat) (σ : SymbolField) (t : Counters) :
    countersIter (n + m) σ t = countersIter m (lapIter n σ) (countersIter n σ t) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    show countersIter (n + m + 1) σ t = countersIter (m + 1) (lapIter n σ) (countersIter n σ t)
    rw [countersIter_succ' (n + m) σ t, ih, lapIter_add n m σ,
      ← countersIter_succ' m (lapIter n σ) (countersIter n σ t)]

/-- n + m laps of the label iteration are m laps after n. -/
theorem labelsIter_add (n m : Nat) (σ : SymbolField) (τ : Labels) :
    labelsIter (n + m) σ τ = labelsIter m (lapIter n σ) (labelsIter n σ τ) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    show labelsIter (n + m + 1) σ τ = labelsIter (m + 1) (lapIter n σ) (labelsIter n σ τ)
    rw [labelsIter_succ' (n + m) σ τ, ih, lapIter_add n m σ,
      ← labelsIter_succ' m (lapIter n σ) (labelsIter n σ τ)]

/-! ## Components through untouched cells -/

/-- **One lap keeps a component whose cells it does not touch** — a two-way connectivity equivalence, not only the
survival of one path. If every cell of the T(σ) component of p is untouched by the lap of σ, the half-edges
connected to p are the same before and after the lap. Both directions by induction on connectivity, after the
reviewed `unaffected_old_path_new` / `unaffected_new_path_old`: a segment step (`cross`) is tiling-independent; a
tile-arc step leaves from a half-edge of the old component (directly for old → new, by the induction hypothesis
for new → old), whose tile the lap leaves unchanged (`untouched_tile`). -/
theorem connected_iff_of_untouched (σ : SymbolField) (p : LatticeHalfEdge)
    (hK : ∀ q, (tiling σ).CurveConnected p q → Untouched σ q.cell) (q : LatticeHalfEdge) :
    (tiling (lapSymbols σ)).CurveConnected p q ↔ (tiling σ).CurveConnected p q := by
  have hint : ∀ r : LatticeHalfEdge, Untouched σ r.cell →
      (tiling (lapSymbols σ)).internal r = (tiling σ).internal r := by
    intro r hr
    show (⟨r.cell, (tiling (lapSymbols σ) r.cell).mate r.side⟩ : LatticeHalfEdge) =
      ⟨r.cell, (tiling σ r.cell).mate r.side⟩
    rw [untouched_tile hr]
  constructor
  · intro h
    induction h with
    | refl => exact .refl _
    | segment _ ih => exact ih.segment
    | @repairing r _ ih =>
      change (tiling σ).CurveConnected p ((tiling (lapSymbols σ)).internal r)
      rw [hint r (hK r ih)]
      exact ih.repairing
  · intro h
    induction h with
    | refl => exact .refl _
    | segment _ ih => exact ih.segment
    | @repairing r hr ih =>
      change (tiling (lapSymbols σ)).CurveConnected p ((tiling σ).internal r)
      rw [← hint r (hK r hr)]
      exact ih.repairing

/-- **k laps keep a component whose cells they do not touch**: if every cell of the T(σ) component of p is untouched
during the laps 0, …, k − 1 from σ, the component of p after k laps is the same set of half-edges (induction on k
through `connected_iff_of_untouched` and `untouchedDuring_succ_iff`). -/
theorem connected_iff_of_untouchedDuring : ∀ (k : Nat) (σ : SymbolField) (p : LatticeHalfEdge),
    (∀ q, (tiling σ).CurveConnected p q → UntouchedDuring σ k q.cell) →
    ∀ q, (tiling (lapIter k σ)).CurveConnected p q ↔ (tiling σ).CurveConnected p q
  | 0, _, _, _, _ => Iff.rfl
  | k + 1, σ, p, hK, q => by
    have h1 : ∀ q, (tiling σ).CurveConnected p q → Untouched σ q.cell :=
      fun q hq => ((untouchedDuring_succ_iff σ k q.cell).mp (hK q hq)).1
    have hK' : ∀ q, (tiling (lapSymbols σ)).CurveConnected p q → UntouchedDuring (lapSymbols σ) k q.cell :=
      fun q hq => ((untouchedDuring_succ_iff σ k q.cell).mp (hK q ((connected_iff_of_untouched σ p h1 q).mp hq))).2
    show (tiling (lapIter k (lapSymbols σ))).CurveConnected p q ↔ (tiling σ).CurveConnected p q
    exact (connected_iff_of_untouchedDuring k (lapSymbols σ) p hK' q).trans (connected_iff_of_untouched σ p h1 q)

/-- A connectivity equivalence between two tilings at p holds at every half-edge p' connected to p. -/
theorem component_iff_of_connected {T T' : Configuration} {p p' : LatticeHalfEdge}
    (hiff : ∀ q, T'.CurveConnected p q ↔ T.CurveConnected p q) (hpp : T.CurveConnected p p')
    (q : LatticeHalfEdge) : T'.CurveConnected p' q ↔ T.CurveConnected p' q := by
  have hpp' : T'.CurveConnected p p' := (hiff p').mpr hpp
  constructor
  · intro hq
    exact T.curveGraph.connected_trans (T.curveGraph.connected_symm hpp)
      ((hiff q).mp (T'.curveGraph.connected_trans hpp' hq))
  · intro hq
    exact T'.curveGraph.connected_trans (T'.curveGraph.connected_symm hpp')
      ((hiff q).mpr (T.curveGraph.connected_trans hpp hq))

/-! ## Preservation at an untouched cell, at the absolute returns i + k -/

/-- **The P1 transport at the absolute returns i + k, k ≤ 3.** A cell untouched during laps i, i+1, i+2 keeps its
symbol and tile, its four abstract crossing counters and four labels (for every initial counter and label field)
and its visitedness (for every initial visited set): the reviewed `iter_symbol`, `iter_tile`, `iter_counters`,
`iter_labels` and `iter_visited`, through `lapIter_add`, `countersIter_add`, `labelsIter_add`, `visitedIter_add`. -/
theorem preserved_of_untouchedDuring (σ₀ : SymbolField) (i : Nat) (w : Cell)
    (hU : UntouchedDuring (lapIter i σ₀) 3 w) : ∀ k, k ≤ 3 →
      lapIter (i + k) σ₀ w = lapIter i σ₀ w ∧
      tiling (lapIter (i + k) σ₀) w = tiling (lapIter i σ₀) w ∧
      (∀ (t : Counters) (s' : Side), countersIter (i + k) σ₀ t ⟨w, s'⟩ = countersIter i σ₀ t ⟨w, s'⟩) ∧
      (∀ (τ : Labels) (s' : Side), labelsIter (i + k) σ₀ τ ⟨w, s'⟩ = labelsIter i σ₀ τ ⟨w, s'⟩) ∧
      (∀ V : Cell → Bool, visitedIter (i + k) σ₀ V w = visitedIter i σ₀ V w) := by
  intro k hk
  have hU' := untouchedDuring_mono hk hU
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [lapIter_add i k σ₀]
    exact iter_symbol k w hU'
  · rw [lapIter_add i k σ₀]
    exact iter_tile k w hU'
  · intro t s'
    rw [countersIter_add i k σ₀ t]
    exact iter_counters k w hU' _ s'
  · intro τ s'
    rw [labelsIter_add i k σ₀ τ]
    exact iter_labels k w hU' _ s'
  · intro V
    rw [visitedIter_add i k σ₀ V]
    exact iter_visited k w hU' _

/-- **The same on the actual walker**, at the absolute return times T_i and T_{i+k}, k ≤ 3, of the trajectory from
σ₀ (block-aligned): the actual symbol, tile, four crossing counters, four actual crossing parities and visited flag
of an untouched cell are unchanged (`W_returnTime_symbols`, `W_returnTime_counters`, `W_returnTime_visited`). -/
theorem walker_preserved_of_untouchedDuring (σ₀ : SymbolField) (hb : BlockAligned σ₀) (i : Nat) (w : Cell)
    (hU : UntouchedDuring (lapIter i σ₀) 3 w) : ∀ k, k ≤ 3 →
      (W σ₀ (returnTime σ₀ hb.finiteRotorSupport (i + k))).symbols w =
        (W σ₀ (returnTime σ₀ hb.finiteRotorSupport i)).symbols w ∧
      tiling (W σ₀ (returnTime σ₀ hb.finiteRotorSupport (i + k))).symbols w =
        tiling (W σ₀ (returnTime σ₀ hb.finiteRotorSupport i)).symbols w ∧
      (∀ s' : Side, (W σ₀ (returnTime σ₀ hb.finiteRotorSupport (i + k))).counters ⟨w, s'⟩ =
        (W σ₀ (returnTime σ₀ hb.finiteRotorSupport i)).counters ⟨w, s'⟩) ∧
      (∀ s' : Side, historyParity σ₀ hb (i + k) ⟨w, s'⟩ = historyParity σ₀ hb i ⟨w, s'⟩) ∧
      (W σ₀ (returnTime σ₀ hb.finiteRotorSupport (i + k))).visited w =
        (W σ₀ (returnTime σ₀ hb.finiteRotorSupport i)).visited w := by
  intro k hk
  obtain ⟨hs, ht, hc, _, hv⟩ := preserved_of_untouchedDuring σ₀ i w hU k hk
  have hcw : ∀ s' : Side, (W σ₀ (returnTime σ₀ hb.finiteRotorSupport (i + k))).counters ⟨w, s'⟩ =
      (W σ₀ (returnTime σ₀ hb.finiteRotorSupport i)).counters ⟨w, s'⟩ := by
    intro s'
    rw [W_returnTime_counters σ₀ hb (i + k), W_returnTime_counters σ₀ hb i]
    exact hc zeroCounters s'
  refine ⟨?_, ?_, hcw, ?_, ?_⟩
  · rw [W_returnTime_symbols σ₀ hb (i + k), W_returnTime_symbols σ₀ hb i]
    exact hs
  · rw [W_returnTime_symbols σ₀ hb (i + k), W_returnTime_symbols σ₀ hb i]
    exact ht
  · intro s'
    apply Fin.ext
    show (W σ₀ (returnTime σ₀ hb.finiteRotorSupport (i + k))).counters ⟨w, s'⟩ % 2 =
      (W σ₀ (returnTime σ₀ hb.finiteRotorSupport i)).counters ⟨w, s'⟩ % 2
    rw [hcw s']
  · rw [W_returnTime_visited σ₀ hb (i + k), W_returnTime_visited σ₀ hb i]
    exact hv emptyVisited

/-! ## Three laps from a closed D-aware trace -/

section Persistence
variable {R : StoredArcState} {σ₀ : SymbolField} {i : Nat}

/-- **Every cell of the component avoids cells(Γ_{i+2}).** It avoids cells(Γ_{i+1}) and cells(Φ_i)
(`traceD_closed_cells`), and the reviewed inclusion cells(Γ_{i+2}) ⊆ cells(Γ_{i+1}) ∪ cells(Φ_i) is
`gammaCells_succ_subset σ₀ (i + 1)` — a theorem on block-aligned starts, not an assumption. Hypotheses: a realising
record, block alignment, a correct rotor oracle and the closure. -/
theorem traceD_closed_not_gamma2 (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (ctx : DecisionContext) (c : CurveCache) (fuel : Nat)
    (h : (traceD R o ov ctx c fuel).outcome = .closedWithoutAnchor) (w : Cell) (s : Side)
    (hw : (tiling (lapIter i σ₀)).CurveConnected ctx.start ⟨w, s⟩) : ¬ GammaCells σ₀ (i + 2) w := by
  obtain ⟨_, h1, hA, _⟩ := traceD_closed_cells hR hb o ho ov ctx c fuel h w s hw
  intro hg
  have hg' : GammaCells σ₀ (i + 1 + 1) w := hg
  rcases gammaCells_succ_subset σ₀ (i + 1) w hg' with h' | h'
  · exact h1 h'
  · exact hA h'

/-- **Every cell of the component is untouched during laps i, i+1 and i+2** (and so at each of the stage fields
`lapIter (i + k) σ₀`, k < 3): the reviewed `untouched_of_not_K2` from ¬K2_i and ¬Γ_{i+2}. Hypotheses as in
`traceD_closed_not_gamma2`. -/
theorem traceD_closed_untouched (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (ctx : DecisionContext) (c : CurveCache) (fuel : Nat)
    (h : (traceD R o ov ctx c fuel).outcome = .closedWithoutAnchor) (w : Cell) (s : Side)
    (hw : (tiling (lapIter i σ₀)).CurveConnected ctx.start ⟨w, s⟩) :
    UntouchedDuring (lapIter i σ₀) 3 w ∧ ∀ k, k < 3 → Untouched (lapIter (i + k) σ₀) w := by
  have hU := untouched_of_not_K2 σ₀ i w (traceD_closed_cells hR hb o ho ov ctx c fuel h w s hw).2.2.2
    (traceD_closed_not_gamma2 hR hb o ho ov ctx c fuel h w s hw)
  refine ⟨hU, fun k hk => ?_⟩
  rw [lapIter_add i k σ₀]
  exact hU k hk

/-- **Preservation through the three laps**: at every cell of the component, the symbol, the tile, the four
crossing counters, the four labels and the visitedness at the returns i + k, k ≤ 3, are those at T_i
(`preserved_of_untouchedDuring`). Hypotheses as in `traceD_closed_not_gamma2`. -/
theorem traceD_closed_preserved (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (ctx : DecisionContext) (c : CurveCache) (fuel : Nat)
    (h : (traceD R o ov ctx c fuel).outcome = .closedWithoutAnchor) (w : Cell) (s : Side)
    (hw : (tiling (lapIter i σ₀)).CurveConnected ctx.start ⟨w, s⟩) : ∀ k, k ≤ 3 →
      lapIter (i + k) σ₀ w = lapIter i σ₀ w ∧
      tiling (lapIter (i + k) σ₀) w = tiling (lapIter i σ₀) w ∧
      (∀ (t : Counters) (s' : Side), countersIter (i + k) σ₀ t ⟨w, s'⟩ = countersIter i σ₀ t ⟨w, s'⟩) ∧
      (∀ (τ : Labels) (s' : Side), labelsIter (i + k) σ₀ τ ⟨w, s'⟩ = labelsIter i σ₀ τ ⟨w, s'⟩) ∧
      (∀ V : Cell → Bool, visitedIter (i + k) σ₀ V w = visitedIter i σ₀ V w) :=
  preserved_of_untouchedDuring σ₀ i w (traceD_closed_untouched hR hb o ho ov ctx c fuel h w s hw).1

/-- **Preservation on the actual walker**, at the absolute return times T_i and T_{i+k}, k ≤ 3: symbol, tile, four
crossing counters, four actual crossing parities and visited flag (`walker_preserved_of_untouchedDuring`).
Hypotheses as in `traceD_closed_not_gamma2`. -/
theorem traceD_closed_preserved_actual (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (ctx : DecisionContext) (c : CurveCache) (fuel : Nat)
    (h : (traceD R o ov ctx c fuel).outcome = .closedWithoutAnchor) (w : Cell) (s : Side)
    (hw : (tiling (lapIter i σ₀)).CurveConnected ctx.start ⟨w, s⟩) : ∀ k, k ≤ 3 →
      (W σ₀ (returnTime σ₀ hb.finiteRotorSupport (i + k))).symbols w =
        (W σ₀ (returnTime σ₀ hb.finiteRotorSupport i)).symbols w ∧
      tiling (W σ₀ (returnTime σ₀ hb.finiteRotorSupport (i + k))).symbols w =
        tiling (W σ₀ (returnTime σ₀ hb.finiteRotorSupport i)).symbols w ∧
      (∀ s' : Side, (W σ₀ (returnTime σ₀ hb.finiteRotorSupport (i + k))).counters ⟨w, s'⟩ =
        (W σ₀ (returnTime σ₀ hb.finiteRotorSupport i)).counters ⟨w, s'⟩) ∧
      (∀ s' : Side, historyParity σ₀ hb (i + k) ⟨w, s'⟩ = historyParity σ₀ hb i ⟨w, s'⟩) ∧
      (W σ₀ (returnTime σ₀ hb.finiteRotorSupport (i + k))).visited w =
        (W σ₀ (returnTime σ₀ hb.finiteRotorSupport i)).visited w :=
  walker_preserved_of_untouchedDuring σ₀ hb i w (traceD_closed_untouched hR hb o ho ov ctx c fuel h w s hw).1

/-- **The same component at the returns i, i+1, i+2 and i+3.** For k ≤ 3, a half-edge is T_{i+k}-connected to the
start exactly when it is T_i-connected to it — a two-way equivalence (`connected_iff_of_untouchedDuring`, from
`traceD_closed_untouched`). Hypotheses as in `traceD_closed_not_gamma2`. -/
theorem traceD_closed_component_persists (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (ctx : DecisionContext) (c : CurveCache) (fuel : Nat)
    (h : (traceD R o ov ctx c fuel).outcome = .closedWithoutAnchor) : ∀ k, k ≤ 3 → ∀ q,
      (tiling (lapIter (i + k) σ₀)).CurveConnected ctx.start q ↔
        (tiling (lapIter i σ₀)).CurveConnected ctx.start q := by
  intro k hk q
  rw [lapIter_add i k σ₀]
  exact connected_iff_of_untouchedDuring k (lapIter i σ₀) ctx.start
    (fun q' hq' => untouchedDuring_mono hk
      (traceD_closed_untouched hR hb o ho ov ctx c fuel h q'.cell q'.side hq').1) q

/-- The three instances of `traceD_closed_component_persists`: the component of the start at T_{i+1}, T_{i+2} and
T_{i+3} is its component at T_i. -/
theorem traceD_closed_same_component (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (ctx : DecisionContext) (c : CurveCache) (fuel : Nat)
    (h : (traceD R o ov ctx c fuel).outcome = .closedWithoutAnchor) :
    (∀ q, (tiling (lapIter (i + 1) σ₀)).CurveConnected ctx.start q ↔
      (tiling (lapIter i σ₀)).CurveConnected ctx.start q) ∧
    (∀ q, (tiling (lapIter (i + 2) σ₀)).CurveConnected ctx.start q ↔
      (tiling (lapIter i σ₀)).CurveConnected ctx.start q) ∧
    (∀ q, (tiling (lapIter (i + 3) σ₀)).CurveConnected ctx.start q ↔
      (tiling (lapIter i σ₀)).CurveConnected ctx.start q) :=
  ⟨traceD_closed_component_persists hR hb o ho ov ctx c fuel h 1 (by decide),
    traceD_closed_component_persists hR hb o ho ov ctx c fuel h 2 (by decide),
    traceD_closed_component_persists hR hb o ho ov ctx c fuel h 3 (by decide)⟩

/-- **Not the origin component at T_{i+k}, k ≤ 3**: no half-edge of the component lies on Γ_{i+k}. Otherwise, by
persistence, the start would be T_i-connected to the axis edge, i.e. its cell would lie on Γ_i, which
`traceD_closed_cells` excludes. A statement about half-edges: the component may still share CELLS with Γ_{i+3}.
Hypotheses as in `traceD_closed_not_gamma2`. -/
theorem traceD_closed_not_onGamma (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (ctx : DecisionContext) (c : CurveCache) (fuel : Nat)
    (h : (traceD R o ov ctx c fuel).outcome = .closedWithoutAnchor) : ∀ k, k ≤ 3 → ∀ q,
      (tiling (lapIter i σ₀)).CurveConnected ctx.start q → ¬ OnGamma (lapIter (i + k) σ₀) q := by
  intro k hk q hq hg
  have hpers := traceD_closed_component_persists hR hb o ho ov ctx c fuel h k hk
  have hq' : (tiling (lapIter (i + k) σ₀)).CurveConnected ctx.start q := (hpers q).mpr hq
  have hg' : (tiling (lapIter (i + k) σ₀)).CurveConnected axisEdge q := hg
  have hsa : (tiling (lapIter (i + k) σ₀)).CurveConnected ctx.start axisEdge :=
    (tiling (lapIter (i + k) σ₀)).curveGraph.connected_trans hq'
      ((tiling (lapIter (i + k) σ₀)).curveGraph.connected_symm hg')
  have hg0 : OnGamma (lapIter i σ₀) ctx.start :=
    (tiling (lapIter i σ₀)).curveGraph.connected_symm ((hpers axisEdge).mp hsa)
  exact (traceD_closed_cells hR hb o ho ov ctx c fuel h ctx.cell ctx.other (.refl _)).1 ⟨ctx.other, hg0⟩

/-- **Distinct from the origin component at i + 3**: no half-edge of the component lies on Γ_{i+3} (this is
`traceD_closed_not_onGamma` at k = 3). Distinct components may share cells; cell disjointness from Γ_{i+3} is
not claimed. -/
theorem traceD_closed_distinct_origin (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (ctx : DecisionContext) (c : CurveCache) (fuel : Nat)
    (h : (traceD R o ov ctx c fuel).outcome = .closedWithoutAnchor) (q : LatticeHalfEdge)
    (hq : (tiling (lapIter i σ₀)).CurveConnected ctx.start q) : ¬ OnGamma (lapIter (i + 3) σ₀) q :=
  traceD_closed_not_onGamma hR hb o ho ov ctx c fuel h 3 (by decide) q hq

/-- **Off the mirror line at T_{i+k}, k ≤ 3**: the persistent component does not meet the mirror line in the later
tilings either (`OnMirrorLine` is a property of the half-edge alone, and the component is the same set of
half-edges). Hypotheses as in `traceD_closed_not_gamma2`. -/
theorem traceD_closed_not_meetsLine_later (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (ctx : DecisionContext) (c : CurveCache) (fuel : Nat)
    (h : (traceD R o ov ctx c fuel).outcome = .closedWithoutAnchor) :
    ∀ k, k ≤ 3 → ¬ MeetsLine (tiling (lapIter (i + k) σ₀)) ctx.start := by
  rintro k hk ⟨q, hq, hl⟩
  exact traceD_closed_not_meetsLine hR hb o ho ov ctx c fuel h
    ⟨q, (traceD_closed_component_persists hR hb o ho ov ctx c fuel h k hk q).mp hq, hl⟩

end Persistence

/-! ## Three laps from an emitted request -/

section PersistenceRequest
variable {R : StoredArcState} {σ₀ : SymbolField} {i : Nat}

/-- Request form of `traceD_closed_not_gamma2`. -/
theorem traceDX_input_not_gamma2 (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (a : ParityRequest → Parity) (ctx : DecisionContext)
    (c : CurveCache) (fuel : Nat) (req : ParityRequest) (v : Parity)
    (hin : (traceDX R o ov a ctx c fuel).input = some (req, v)) (w : Cell) (s : Side)
    (hw : (tiling (lapIter i σ₀)).CurveConnected req.entry ⟨w, s⟩) : ¬ GammaCells σ₀ (i + 2) w := by
  obtain ⟨hc, _, _, _, _, hiff⟩ := traceDX_input_closure hR hb o ho ov a ctx c fuel req v hin
  exact traceD_closed_not_gamma2 hR hb o ho ov ctx c fuel hc w s ((hiff _).mp hw)

/-- Request form of `traceD_closed_untouched`. -/
theorem traceDX_input_untouched (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (a : ParityRequest → Parity) (ctx : DecisionContext)
    (c : CurveCache) (fuel : Nat) (req : ParityRequest) (v : Parity)
    (hin : (traceDX R o ov a ctx c fuel).input = some (req, v)) (w : Cell) (s : Side)
    (hw : (tiling (lapIter i σ₀)).CurveConnected req.entry ⟨w, s⟩) :
    UntouchedDuring (lapIter i σ₀) 3 w ∧ ∀ k, k < 3 → Untouched (lapIter (i + k) σ₀) w := by
  obtain ⟨hc, _, _, _, _, hiff⟩ := traceDX_input_closure hR hb o ho ov a ctx c fuel req v hin
  exact traceD_closed_untouched hR hb o ho ov ctx c fuel hc w s ((hiff _).mp hw)

/-- Request form of `traceD_closed_preserved`. -/
theorem traceDX_input_preserved (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (a : ParityRequest → Parity) (ctx : DecisionContext)
    (c : CurveCache) (fuel : Nat) (req : ParityRequest) (v : Parity)
    (hin : (traceDX R o ov a ctx c fuel).input = some (req, v)) (w : Cell) (s : Side)
    (hw : (tiling (lapIter i σ₀)).CurveConnected req.entry ⟨w, s⟩) : ∀ k, k ≤ 3 →
      lapIter (i + k) σ₀ w = lapIter i σ₀ w ∧
      tiling (lapIter (i + k) σ₀) w = tiling (lapIter i σ₀) w ∧
      (∀ (t : Counters) (s' : Side), countersIter (i + k) σ₀ t ⟨w, s'⟩ = countersIter i σ₀ t ⟨w, s'⟩) ∧
      (∀ (τ : Labels) (s' : Side), labelsIter (i + k) σ₀ τ ⟨w, s'⟩ = labelsIter i σ₀ τ ⟨w, s'⟩) ∧
      (∀ V : Cell → Bool, visitedIter (i + k) σ₀ V w = visitedIter i σ₀ V w) := by
  obtain ⟨hc, _, _, _, _, hiff⟩ := traceDX_input_closure hR hb o ho ov a ctx c fuel req v hin
  exact traceD_closed_preserved hR hb o ho ov ctx c fuel hc w s ((hiff _).mp hw)

/-- Request form of `traceD_closed_preserved_actual` (the actual walker at the absolute returns). -/
theorem traceDX_input_preserved_actual (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (a : ParityRequest → Parity) (ctx : DecisionContext)
    (c : CurveCache) (fuel : Nat) (req : ParityRequest) (v : Parity)
    (hin : (traceDX R o ov a ctx c fuel).input = some (req, v)) (w : Cell) (s : Side)
    (hw : (tiling (lapIter i σ₀)).CurveConnected req.entry ⟨w, s⟩) : ∀ k, k ≤ 3 →
      (W σ₀ (returnTime σ₀ hb.finiteRotorSupport (i + k))).symbols w =
        (W σ₀ (returnTime σ₀ hb.finiteRotorSupport i)).symbols w ∧
      tiling (W σ₀ (returnTime σ₀ hb.finiteRotorSupport (i + k))).symbols w =
        tiling (W σ₀ (returnTime σ₀ hb.finiteRotorSupport i)).symbols w ∧
      (∀ s' : Side, (W σ₀ (returnTime σ₀ hb.finiteRotorSupport (i + k))).counters ⟨w, s'⟩ =
        (W σ₀ (returnTime σ₀ hb.finiteRotorSupport i)).counters ⟨w, s'⟩) ∧
      (∀ s' : Side, historyParity σ₀ hb (i + k) ⟨w, s'⟩ = historyParity σ₀ hb i ⟨w, s'⟩) ∧
      (W σ₀ (returnTime σ₀ hb.finiteRotorSupport (i + k))).visited w =
        (W σ₀ (returnTime σ₀ hb.finiteRotorSupport i)).visited w := by
  obtain ⟨hc, _, _, _, _, hiff⟩ := traceDX_input_closure hR hb o ho ov a ctx c fuel req v hin
  exact traceD_closed_preserved_actual hR hb o ho ov ctx c fuel hc w s ((hiff _).mp hw)

/-- Request form of `traceD_closed_component_persists`, for the component of the request's entry: the same
component at the returns i, i+1, i+2 and i+3 (moved from the context's start by `component_iff_of_connected`). -/
theorem traceDX_input_component_persists (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (a : ParityRequest → Parity) (ctx : DecisionContext)
    (c : CurveCache) (fuel : Nat) (req : ParityRequest) (v : Parity)
    (hin : (traceDX R o ov a ctx c fuel).input = some (req, v)) : ∀ k, k ≤ 3 → ∀ q,
      (tiling (lapIter (i + k) σ₀)).CurveConnected req.entry q ↔
        (tiling (lapIter i σ₀)).CurveConnected req.entry q := by
  obtain ⟨hc, _, _, _, hse, _⟩ := traceDX_input_closure hR hb o ho ov a ctx c fuel req v hin
  intro k hk q
  exact component_iff_of_connected (traceD_closed_component_persists hR hb o ho ov ctx c fuel hc k hk) hse q

/-- Request form of `traceD_closed_not_onGamma`: no half-edge of the request's component lies on Γ_{i+k}, k ≤ 3
(half-edges, not cells). -/
theorem traceDX_input_not_onGamma (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (a : ParityRequest → Parity) (ctx : DecisionContext)
    (c : CurveCache) (fuel : Nat) (req : ParityRequest) (v : Parity)
    (hin : (traceDX R o ov a ctx c fuel).input = some (req, v)) : ∀ k, k ≤ 3 → ∀ q,
      (tiling (lapIter i σ₀)).CurveConnected req.entry q → ¬ OnGamma (lapIter (i + k) σ₀) q := by
  obtain ⟨hc, _, _, _, _, hiff⟩ := traceDX_input_closure hR hb o ho ov a ctx c fuel req v hin
  intro k hk q hq
  exact traceD_closed_not_onGamma hR hb o ho ov ctx c fuel hc k hk q ((hiff q).mp hq)

/-- Request form of `traceD_closed_not_meetsLine_later`, at the request's entry. -/
theorem traceDX_input_not_meetsLine_later (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (a : ParityRequest → Parity) (ctx : DecisionContext)
    (c : CurveCache) (fuel : Nat) (req : ParityRequest) (v : Parity)
    (hin : (traceDX R o ov a ctx c fuel).input = some (req, v)) :
    ∀ k, k ≤ 3 → ¬ MeetsLine (tiling (lapIter (i + k) σ₀)) req.entry := by
  obtain ⟨hc, _, _, _, hse, _⟩ := traceDX_input_closure hR hb o ho ov a ctx c fuel req v hin
  intro k hk hm
  have hse' : (tiling (lapIter (i + k) σ₀)).CurveConnected ctx.start req.entry :=
    (traceD_closed_component_persists hR hb o ho ov ctx c fuel hc k hk req.entry).mpr hse
  exact traceD_closed_not_meetsLine_later hR hb o ho ov ctx c fuel hc k hk
    ((meetsLine_iff_of_connected _ hse').mpr hm)

end PersistenceRequest

end TurmiteLean.Parity
