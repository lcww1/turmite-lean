import TurmiteLean.Parity.CompletionD

/-!
# Request localisation I: what a closed D-aware trace certifies about its actual component

**Scope.** One fixed return T_i of a BLOCK-ALIGNED start σ₀ (`BlockAligned σ₀`), a record realising T_i
(`RealisesArcs R σ₀ i`) and a correct restricted rotor oracle (`RotorOracleCorrect σ₀ hb i R o`). A correct
visitedness oracle (`VisOracleCorrect σ₀ hb i R.erase ov`) is added only where actual visitedness is concluded,
and a valid decision context (`ValidContext σ₀ i ctx`) only for the role-arc consequence of no-E. No oddness of i,
reflection invariance, cache soundness or answer correctness is assumed anywhere, and nothing is stated for the
paper's more general class 𝒜.

**The component.** The component of a decision context is the T_i component of its starting half-edge: the
half-edges q, entry AND exit, with `(tiling (lapIter i σ₀)).CurveConnected ctx.start q`. The normalised start
`normalise R o ctx.start` lies on it (`normalise_connected_actual`).

**From the closed execution, not from an assumption.** Every theorem starts from the outcome
`(traceD R o ov ctx c fuel).outcome = .closedWithoutAnchor` of the UNCHANGED D-aware tracer, with an ARBITRARY
incoming cache `c` (never assumed empty). The facts are derived from `closed_periodD` (a cache miss, no E, a
negative probe and no D at every directed state of the closing period), the minimal period of the actual component
(`exists_curvePeriod_at_return`, `CurvePeriod.length_le`) and the coverage of the component by one period
(`CurvePeriod.entry_iff` for the entry half-edges; `CurvePeriod.halfEdge_covered` and `probe_mate` for the exit
half-edges, through their tile mates). No semantic absence of anchors is an input.

* **Recognition facts** — what the record, the supplied visitedness oracle and the incoming cache say; no
  visitedness-oracle correctness: every entry representative of the component passed the five negative tests of
  the closing period (`traceD_closed_entry_tests`); every half-edge, entry or exit, has a negative core probe
  (`traceD_closed_certifies`); every entry representative is a miss in the actual incoming cache `c`
  (`traceD_closed_miss`); every cell is off the stored cells(Γ_i), cells(Γ_{i+1}), Π, the stored fossil cells
  (arcsFos, the population of cells(Φ_i) recorded in the T_{i+1} tiling) and the stored K2, its stored N bit is
  `true` on dom(N) and the supplied visitedness oracle answered `true` off dom(N) (`traceD_closed_stored`, from the
  hypothesis-free `probe_none_stored`).
* **Semantic cell facts under realisation**: every cell is off cells(Γ_i), cells(Γ_{i+1}) and cells(Φ_i)
  (`AttachedCells σ₀ (i + 1)`), equivalently off K2_i (`not_K2_iff`, from the reviewed `K2_iff`)
  (`traceD_closed_cells`, from `probe_none_cells`: the part of the reviewed `probe_none_semantic` that needs no
  visitedness oracle).
* **Actual visitedness**: every cell is visited at T_i (`traceD_closed_visited`, through the reviewed
  `probe_none_semantic` and `W_returnTime_visited`; the one theorem of the closure layer that takes `hov`).
* **E**: among the entry representatives of the component at the decision cell only the normalised start occurs
  (`traceD_closed_no_E`); hence the component meets the decision cell through the start's arc only
  (`traceD_closed_decision_arc`). For a valid context, no side r with `ctx.OtherArc σ₀ i r` — the role side that
  validity provides is one — lies on the component (`traceD_closed_no_role_arc`, with the reviewed
  `role_entry_ne_start`).
* **D**: no half-edge of the component, entry or exit, has its midpoint on the mirror line
  (`traceD_closed_not_onMirrorLine`), the pointwise form of the reviewed `traceD_closed_not_meetsLine`.

**Then of an actually emitted request.** A recorded input `(traceDX R o ov a ctx c fuel).input = some (req, v)`
arises only from a closure (the reviewed request provenance `traceDX_input_some`); `traceDX_input_closure`
records it together with the fact that the component of `req.entry` is the context's component, and
`traceDX_input_certifies`, `traceDX_input_miss`, `traceDX_input_stored`, `traceDX_input_cells`,
`traceDX_input_visited`, `traceDX_input_no_E`, `traceDX_input_decision_arc`, `traceDX_input_no_role_arc` and
`traceDX_input_not_onMirrorLine` are the request forms. **Exhaustion is not a closure certificate**: an
`exhausted` outcome records no input and no value and leaves the cache unchanged (the reviewed
`traceDX_exhausted`), so none of these theorems applies to it; a D outcome `foundAxis` records no input either
(`traceDX_axis`).

Not claimed: anything about the components of T_i that no closure reached; that a component with these properties
emits a request; anything about the request's label; anything at later returns (`RequestPersistence.lean`).
-/

namespace TurmiteLean.Parity

/-! ## Two pure facts -/

/-- **K2_i, cell by cell.** A cell is off K2_i exactly when it is off cells(Γ_i), cells(Γ_{i+1}) and cells(Φ_i),
the cells of the companions attached by lap i+1 (`AttachedCells σ₀ (i + 1)`): the reviewed identification
`K2_iff`. No hypothesis. -/
theorem not_K2_iff (σ₀ : SymbolField) (i : Nat) (x : Cell) :
    ¬ K2 σ₀ i x ↔ ¬ GammaCells σ₀ i x ∧ ¬ GammaCells σ₀ (i + 1) x ∧ ¬ AttachedCells σ₀ (i + 1) x := by
  rw [K2_iff]
  constructor
  · intro h
    exact ⟨fun h0 => h (Or.inl h0), fun h1 => h (Or.inr (Or.inl h1)), fun hA => h (Or.inr (Or.inr hA))⟩
  · rintro ⟨h0, h1, hA⟩ (h | h | h)
    · exact h0 h
    · exact h1 h
    · exact hA h

/-- Two sides of a tile whose arcs have the same entry side lie on one arc: the side is the other one or its
in-tile mate (a finite table fact, decided over all colours, tiles and sides). -/
theorem sameArc_of_arcEntry_eq (odd : Bool) (t : Tile) (s b : Side) (h : arcEntry odd t s = arcEntry odd t b) :
    s = b ∨ s = t.mate b := by
  cases odd <;> cases t <;> cases s <;> cases b <;> revert h <;> decide

/-! ## A negative probe: recognition and realisation -/

/-- **A negative probe, read on the stored record (recognition, no hypothesis).** The cell is off the stored
cells(Γ_i), cells(Γ_{i+1}) and Π, hence off the stored fossil cells (`FosCell`, the population recorded in
arcsFos) and off the stored K2; its stored N bit is `true` on dom(N); off dom(N) the supplied visitedness oracle
answered `true`. From the reviewed `probe_eq_none_iff`; nothing is assumed about the oracle or the record. -/
theorem probe_none_stored (R : StoredArcState) (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (w : Cell) (s : Side)
    (hp : probe R ov w s = none) :
    ¬ R.erase.Gamma0Cell w ∧ ¬ R.erase.Gamma1Cell w ∧ ¬ R.erase.PiDom w ∧ ¬ R.erase.FosCell w ∧
      ¬ R.erase.K2Dom w ∧ (∀ hn : R.erase.NDom w, R.erase.N ⟨w, hn⟩ = true) ∧
      (∀ hn : ¬ R.erase.NDom w, ov ⟨w, hn⟩ = true) := by
  obtain ⟨h0, h1, hpi, hN, hov⟩ := (probe_eq_none_iff R ov w s).mp hp
  have hf : ¬ R.erase.FosCell w := fun hf => hpi ⟨hf, h0, h1⟩
  refine ⟨h0, h1, hpi, hf, ?_, hN, hov⟩
  rintro (hk | hk | hk)
  · exact h0 hk
  · exact h1 hk
  · exact hpi hk

/-- **A negative probe, read semantically (realisation only).** For a record realising T_i, the cell is off
cells(Γ_i), cells(Γ_{i+1}) and cells(Φ_i), hence off K2_i. This is the part of the reviewed
`probe_none_semantic` that needs no visitedness oracle: the same derivation, through `RealisesArcs.erase_realises`
(`Realises.gamma0_iff`, `Realises.gamma1_iff`, `Realises.fosCell_iff`), with `not_K2_iff`. -/
theorem probe_none_cells {R : StoredArcState} {σ₀ : SymbolField} {i : Nat} (hR : RealisesArcs R σ₀ i)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (w : Cell) (s : Side) (hp : probe R ov w s = none) :
    ¬ GammaCells σ₀ i w ∧ ¬ GammaCells σ₀ (i + 1) w ∧ ¬ AttachedCells σ₀ (i + 1) w ∧ ¬ K2 σ₀ i w := by
  obtain ⟨h0, h1, _, hf, _, _, _⟩ := probe_none_stored R ov w s hp
  have hS := hR.erase_realises
  have hg0 : ¬ GammaCells σ₀ i w := fun hg => h0 ((hS.gamma0_iff w).mpr hg)
  have hg1 : ¬ GammaCells σ₀ (i + 1) w := fun hg => h1 ((hS.gamma1_iff w).mpr hg)
  have hA : ¬ AttachedCells σ₀ (i + 1) w := fun hg => hf ((hS.fosCell_iff w).mpr hg)
  exact ⟨hg0, hg1, hA, (not_K2_iff σ₀ i w).mpr ⟨hg0, hg1, hA⟩⟩

/-! ## Consequences of an actual D-aware closure -/

section Closure
variable {R : StoredArcState} {σ₀ : SymbolField} {i : Nat}

/-- **The closing period covers the entry representatives.** For a closed D-aware trace (block-aligned σ₀, a
realising record, a correct rotor oracle; any visitedness oracle, any incoming cache `c`), every entry
representative q of the actual component of the start passed the five negative tests of `closed_periodD`: a miss in
`c`, no E, a negative probe, and neither its midpoint nor its tile mate's midpoint on the mirror line. Proof: the
closing period is a positive period of the normalised start, hence at least the minimal one
(`exists_curvePeriod_at_return`, `CurvePeriod.length_le`), and every entry half-edge of the component is a directed
state of the minimal period (`CurvePeriod.entry_iff`). -/
theorem traceD_closed_entry_tests (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (ctx : DecisionContext) (c : CurveCache) (fuel : Nat)
    (h : (traceD R o ov ctx c fuel).outcome = .closedWithoutAnchor) (q : LatticeHalfEdge)
    (hq : TruchetOrientation.isEntry q = true) (hconn : (tiling (lapIter i σ₀)).CurveConnected ctx.start q) :
    c.lookup q = none ∧ ¬ (q.cell = ctx.cell ∧ q ≠ normalise R o ctx.start) ∧ probe R ov q.cell q.side = none ∧
      ¬ OnMirrorLine q ∧ ¬ OnMirrorLine ((tiling (lapIter i σ₀)).internal q) := by
  obtain ⟨L⟩ := exists_curvePeriod_at_return σ₀ hb i (normalise R o ctx.start)
  obtain ⟨m, hm0, _, hpow, hinv⟩ := closed_periodD R o ov ctx (normalise R o ctx.start) c fuel
    (normalise R o ctx.start) 0 [] h
  rw [lookupTiling_eq hR hb o ho] at hpow hinv
  have hLm : L.length ≤ m := L.length_le m hm0 hpow
  have hq' : (tiling (lapIter i σ₀)).CurveConnected (normalise R o ctx.start) q :=
    (tiling (lapIter i σ₀)).curveGraph.connected_trans
      ((tiling (lapIter i σ₀)).curveGraph.connected_symm (normalise_connected_actual hR hb o ho ctx.start)) hconn
  obtain ⟨n, hn, hnq⟩ := (L.entry_iff (normalise_entry R o ctx.start) q hq).mp hq'
  have ht := hinv n (Nat.lt_of_lt_of_le hn hLm)
  rw [hnq] at ht
  exact ht

/-- **Every half-edge of the actual component has a negative core probe** — entry and exit half-edges: an entry
half-edge is a directed state of the closing period, an exit half-edge is the tile mate of one
(`CurvePeriod.halfEdge_covered`) and the probe is the same through either side of a tile arc (`probe_mate`).
Hypotheses as in `traceD_closed_entry_tests`. A recognition fact: the visitedness oracle is not assumed correct. -/
theorem traceD_closed_certifies (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (ctx : DecisionContext) (c : CurveCache) (fuel : Nat)
    (h : (traceD R o ov ctx c fuel).outcome = .closedWithoutAnchor) (q : LatticeHalfEdge)
    (hq : (tiling (lapIter i σ₀)).CurveConnected ctx.start q) : probe R ov q.cell q.side = none := by
  obtain ⟨L⟩ := exists_curvePeriod_at_return σ₀ hb i (normalise R o ctx.start)
  obtain ⟨m, hm0, _, hpow, hinv⟩ := closed_periodD R o ov ctx (normalise R o ctx.start) c fuel
    (normalise R o ctx.start) 0 [] h
  rw [lookupTiling_eq hR hb o ho] at hpow hinv
  have hLm : L.length ≤ m := L.length_le m hm0 hpow
  have hq' : (tiling (lapIter i σ₀)).CurveConnected (normalise R o ctx.start) q :=
    (tiling (lapIter i σ₀)).curveGraph.connected_trans
      ((tiling (lapIter i σ₀)).curveGraph.connected_symm (normalise_connected_actual hR hb o ho ctx.start)) hq
  obtain ⟨n, hn, hq'' | hq''⟩ := L.halfEdge_covered (normalise_entry R o ctx.start) q hq'
  · rw [← hq'']
    exact (hinv n (Nat.lt_of_lt_of_le hn hLm)).2.2.1
  · have hm := (hinv n (Nat.lt_of_lt_of_le hn hLm)).2.2.1
    rw [hq''] at hm
    have hm' : probe R ov q.cell ((tiling (lapIter i σ₀) q.cell).mate q.side) = none := hm
    rw [probe_mate hR ov q.cell q.side] at hm'
    exact hm'

/-- **Every entry representative of the component is a miss in the ACTUAL incoming cache `c`** — whatever `c` is;
no emptiness is assumed. Hypotheses as in `traceD_closed_entry_tests`. -/
theorem traceD_closed_miss (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (ctx : DecisionContext) (c : CurveCache) (fuel : Nat)
    (h : (traceD R o ov ctx c fuel).outcome = .closedWithoutAnchor) (q : LatticeHalfEdge)
    (hq : TruchetOrientation.isEntry q = true) (hconn : (tiling (lapIter i σ₀)).CurveConnected ctx.start q) :
    c.lookup q = none :=
  (traceD_closed_entry_tests hR hb o ho ov ctx c fuel h q hq hconn).1

/-- **Recognition at every cell of the component.** The cell is off the stored cells(Γ_i), cells(Γ_{i+1}), Π, the
stored fossil cells and the stored K2; its stored N bit is `true` on dom(N) and the supplied visitedness oracle
answered `true` off it. Hypotheses as in `traceD_closed_entry_tests`; the visitedness oracle is not assumed
correct. -/
theorem traceD_closed_stored (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (ctx : DecisionContext) (c : CurveCache) (fuel : Nat)
    (h : (traceD R o ov ctx c fuel).outcome = .closedWithoutAnchor) (w : Cell) (s : Side)
    (hw : (tiling (lapIter i σ₀)).CurveConnected ctx.start ⟨w, s⟩) :
    ¬ R.erase.Gamma0Cell w ∧ ¬ R.erase.Gamma1Cell w ∧ ¬ R.erase.PiDom w ∧ ¬ R.erase.FosCell w ∧
      ¬ R.erase.K2Dom w ∧ (∀ hn : R.erase.NDom w, R.erase.N ⟨w, hn⟩ = true) ∧
      (∀ hn : ¬ R.erase.NDom w, ov ⟨w, hn⟩ = true) :=
  probe_none_stored R ov w s (traceD_closed_certifies hR hb o ho ov ctx c fuel h ⟨w, s⟩ hw)

/-- **Every cell of the component is off cells(Γ_i), cells(Γ_{i+1}) and cells(Φ_i), equivalently off K2_i.**
Hypotheses as in `traceD_closed_entry_tests` (realisation gives the semantic reading; no visitedness oracle). -/
theorem traceD_closed_cells (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (ctx : DecisionContext) (c : CurveCache) (fuel : Nat)
    (h : (traceD R o ov ctx c fuel).outcome = .closedWithoutAnchor) (w : Cell) (s : Side)
    (hw : (tiling (lapIter i σ₀)).CurveConnected ctx.start ⟨w, s⟩) :
    ¬ GammaCells σ₀ i w ∧ ¬ GammaCells σ₀ (i + 1) w ∧ ¬ AttachedCells σ₀ (i + 1) w ∧ ¬ K2 σ₀ i w :=
  probe_none_cells hR ov w s (traceD_closed_certifies hR hb o ho ov ctx c fuel h ⟨w, s⟩ hw)

/-- **Every cell of the component is visited at T_i**, for the actual walker and for the stage visited set. The
one closure theorem that takes a correct visitedness oracle `hov`: through the reviewed `probe_none_semantic` and
`W_returnTime_visited`. -/
theorem traceD_closed_visited (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (hov : VisOracleCorrect σ₀ hb i R.erase ov)
    (ctx : DecisionContext) (c : CurveCache) (fuel : Nat)
    (h : (traceD R o ov ctx c fuel).outcome = .closedWithoutAnchor) (w : Cell) (s : Side)
    (hw : (tiling (lapIter i σ₀)).CurveConnected ctx.start ⟨w, s⟩) :
    (W σ₀ (returnTime σ₀ hb.finiteRotorSupport i)).visited w = true ∧ visitedIter i σ₀ emptyVisited w = true := by
  have hv := (probe_none_semantic hR hb ov hov w s
    (traceD_closed_certifies hR hb o ho ov ctx c fuel h ⟨w, s⟩ hw)).2.2.2
  refine ⟨hv, ?_⟩
  rw [← W_returnTime_visited σ₀ hb i]
  exact hv

/-- **No E.** Among the entry representatives of the component at the decision cell, only the normalised starting
representative occurs: the E test of `closed_periodD` was negative at every directed state of a period. No
`ValidContext`; hypotheses as in `traceD_closed_entry_tests`. -/
theorem traceD_closed_no_E (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (ctx : DecisionContext) (c : CurveCache) (fuel : Nat)
    (h : (traceD R o ov ctx c fuel).outcome = .closedWithoutAnchor) (q : LatticeHalfEdge)
    (hq : TruchetOrientation.isEntry q = true) (hconn : (tiling (lapIter i σ₀)).CurveConnected ctx.start q)
    (hcell : q.cell = ctx.cell) : q = normalise R o ctx.start := by
  have ht := (traceD_closed_entry_tests hR hb o ho ov ctx c fuel h q hq hconn).2.1
  exact Classical.byContradiction fun hne => ht ⟨hcell, hne⟩

/-- **The component meets the decision cell only through the start's arc**: a side of the decision cell on the
component is the named other side or its mate in the T_i tile. From no-E: the entry side of that side's arc is an
entry representative at the decision cell, so it is the normalised start (`normalise_eq_arcEntry`), and equal entry
sides mean one arc (`sameArc_of_arcEntry_eq`). No `ValidContext`; hypotheses as in `traceD_closed_entry_tests`. -/
theorem traceD_closed_decision_arc (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (ctx : DecisionContext) (c : CurveCache) (fuel : Nat)
    (h : (traceD R o ov ctx c fuel).outcome = .closedWithoutAnchor) (s : Side)
    (hs : (tiling (lapIter i σ₀)).CurveConnected ctx.start ⟨ctx.cell, s⟩) :
    s = ctx.other ∨ s = (tiling (lapIter i σ₀) ctx.cell).mate ctx.other := by
  have hent : TruchetOrientation.isEntry
      (⟨ctx.cell, arcEntry (oddColour ctx.cell) (tiling (lapIter i σ₀) ctx.cell) s⟩ : LatticeHalfEdge) = true := by
    rw [isEntry_eq']
    exact arcEntry_entry _ _ s
  have hcon : (tiling (lapIter i σ₀)).CurveConnected ctx.start
      ⟨ctx.cell, arcEntry (oddColour ctx.cell) (tiling (lapIter i σ₀) ctx.cell) s⟩ :=
    (tiling (lapIter i σ₀)).curveGraph.connected_trans hs
      ((tiling (lapIter i σ₀)).curveGraph.connected_symm (arcEntry_connected _ ctx.cell s))
  have he := traceD_closed_no_E hR hb o ho ov ctx c fuel h _ hent hcon rfl
  rw [normalise_eq_arcEntry hR hb o ho ctx.start] at he
  have hside : arcEntry (oddColour ctx.cell) (tiling (lapIter i σ₀) ctx.cell) s =
      arcEntry (oddColour ctx.cell) (tiling (lapIter i σ₀) ctx.cell) ctx.other := congrArg HalfEdge.side he
  exact sameArc_of_arcEntry_eq _ _ s ctx.other hside

/-- **No role arc off the start's arc on the component (valid context).** For a valid context, no side r off
whose arc the named other side lies (`ctx.OtherArc σ₀ i r`; validity provides a role side with this property)
lies on the component: the entry side of r's arc would be an entry representative at the decision cell distinct
from the normalised start (the reviewed `role_entry_ne_start`), contradicting no-E. Nothing is said about a role
side on the start's own arc. The one closure theorem that takes `hv`. -/
theorem traceD_closed_no_role_arc (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (ctx : DecisionContext) (hv : ValidContext σ₀ i ctx)
    (c : CurveCache) (fuel : Nat) (h : (traceD R o ov ctx c fuel).outcome = .closedWithoutAnchor) (r : Side)
    (hor : ctx.OtherArc σ₀ i r) : ¬ (tiling (lapIter i σ₀)).CurveConnected ctx.start ⟨ctx.cell, r⟩ := by
  intro hab
  have hent : TruchetOrientation.isEntry
      (⟨ctx.cell, arcEntry (oddColour ctx.cell) (tiling (lapIter i σ₀) ctx.cell) r⟩ : LatticeHalfEdge) = true := by
    rw [isEntry_eq']
    exact arcEntry_entry _ _ r
  have hcon : (tiling (lapIter i σ₀)).CurveConnected ctx.start
      ⟨ctx.cell, arcEntry (oddColour ctx.cell) (tiling (lapIter i σ₀) ctx.cell) r⟩ :=
    (tiling (lapIter i σ₀)).curveGraph.connected_trans hab
      ((tiling (lapIter i σ₀)).curveGraph.connected_symm (arcEntry_connected _ ctx.cell r))
  exact role_entry_ne_start hR hb o ho ctx hv r hor (traceD_closed_no_E hR hb o ho ov ctx c fuel h _ hent hcon rfl)

/-- **D: no half-edge of the component, entry or exit, has its midpoint on the mirror line.** The pointwise form of
the reviewed `traceD_closed_not_meetsLine` (which already covers the exit half-edges through the tile mates).
Hypotheses as in `traceD_closed_entry_tests`. -/
theorem traceD_closed_not_onMirrorLine (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (ctx : DecisionContext) (c : CurveCache) (fuel : Nat)
    (h : (traceD R o ov ctx c fuel).outcome = .closedWithoutAnchor) (q : LatticeHalfEdge)
    (hq : (tiling (lapIter i σ₀)).CurveConnected ctx.start q) : ¬ OnMirrorLine q :=
  fun hl => traceD_closed_not_meetsLine hR hb o ho ov ctx c fuel h ⟨q, hq, hl⟩

end Closure

/-! ## Consequences of an actually emitted request -/

section Request
variable {R : StoredArcState} {σ₀ : SymbolField} {i : Nat}

/-- **An emitted request comes from a closure, and its component is the context's component.** From the reviewed
request provenance `traceDX_input_some`: the trace closed, the request's entry is the normalised start and its path
the recorded path, the recorded answer is `a req`; moreover `req.entry` lies on the T_i component of `ctx.start`
(`normalise_connected_actual`), so the two components coincide. Exhaustion and D outcomes record no input
(`traceDX_exhausted`, `traceDX_axis`). Hypotheses: a realising record, block alignment, a correct rotor oracle. -/
theorem traceDX_input_closure (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (a : ParityRequest → Parity) (ctx : DecisionContext)
    (c : CurveCache) (fuel : Nat) (req : ParityRequest) (v : Parity)
    (hin : (traceDX R o ov a ctx c fuel).input = some (req, v)) :
    (traceD R o ov ctx c fuel).outcome = .closedWithoutAnchor ∧ req.entry = normalise R o ctx.start ∧
      req.path = (traceD R o ov ctx c fuel).path ∧ v = a req ∧
      (tiling (lapIter i σ₀)).CurveConnected ctx.start req.entry ∧
      ∀ q, (tiling (lapIter i σ₀)).CurveConnected req.entry q ↔
        (tiling (lapIter i σ₀)).CurveConnected ctx.start q := by
  obtain ⟨hc, he, hp, hv⟩ := traceDX_input_some R o ov a ctx c fuel req v hin
  have hse : (tiling (lapIter i σ₀)).CurveConnected ctx.start req.entry := by
    rw [he]
    exact normalise_connected_actual hR hb o ho ctx.start
  refine ⟨hc, he, hp, hv, hse, fun q => ⟨fun hq => ?_, fun hq => ?_⟩⟩
  · exact (tiling (lapIter i σ₀)).curveGraph.connected_trans hse hq
  · exact (tiling (lapIter i σ₀)).curveGraph.connected_trans
      ((tiling (lapIter i σ₀)).curveGraph.connected_symm hse) hq

/-- Request form of `traceD_closed_certifies`: every half-edge of the component of an emitted request's entry has a
negative core probe. -/
theorem traceDX_input_certifies (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (a : ParityRequest → Parity) (ctx : DecisionContext)
    (c : CurveCache) (fuel : Nat) (req : ParityRequest) (v : Parity)
    (hin : (traceDX R o ov a ctx c fuel).input = some (req, v)) (q : LatticeHalfEdge)
    (hq : (tiling (lapIter i σ₀)).CurveConnected req.entry q) : probe R ov q.cell q.side = none := by
  obtain ⟨hc, _, _, _, _, hiff⟩ := traceDX_input_closure hR hb o ho ov a ctx c fuel req v hin
  exact traceD_closed_certifies hR hb o ho ov ctx c fuel hc q ((hiff q).mp hq)

/-- Request form of `traceD_closed_miss`: every entry representative of the request's component is a miss in the
actual incoming cache `c` of the step that emitted it. -/
theorem traceDX_input_miss (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (a : ParityRequest → Parity) (ctx : DecisionContext)
    (c : CurveCache) (fuel : Nat) (req : ParityRequest) (v : Parity)
    (hin : (traceDX R o ov a ctx c fuel).input = some (req, v)) (q : LatticeHalfEdge)
    (hq : TruchetOrientation.isEntry q = true) (hconn : (tiling (lapIter i σ₀)).CurveConnected req.entry q) :
    c.lookup q = none := by
  obtain ⟨hc, _, _, _, _, hiff⟩ := traceDX_input_closure hR hb o ho ov a ctx c fuel req v hin
  exact traceD_closed_miss hR hb o ho ov ctx c fuel hc q hq ((hiff q).mp hconn)

/-- Request form of `traceD_closed_stored` (recognition; no visitedness-oracle correctness). -/
theorem traceDX_input_stored (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (a : ParityRequest → Parity) (ctx : DecisionContext)
    (c : CurveCache) (fuel : Nat) (req : ParityRequest) (v : Parity)
    (hin : (traceDX R o ov a ctx c fuel).input = some (req, v)) (w : Cell) (s : Side)
    (hw : (tiling (lapIter i σ₀)).CurveConnected req.entry ⟨w, s⟩) :
    ¬ R.erase.Gamma0Cell w ∧ ¬ R.erase.Gamma1Cell w ∧ ¬ R.erase.PiDom w ∧ ¬ R.erase.FosCell w ∧
      ¬ R.erase.K2Dom w ∧ (∀ hn : R.erase.NDom w, R.erase.N ⟨w, hn⟩ = true) ∧
      (∀ hn : ¬ R.erase.NDom w, ov ⟨w, hn⟩ = true) := by
  obtain ⟨hc, _, _, _, _, hiff⟩ := traceDX_input_closure hR hb o ho ov a ctx c fuel req v hin
  exact traceD_closed_stored hR hb o ho ov ctx c fuel hc w s ((hiff _).mp hw)

/-- Request form of `traceD_closed_cells`: every cell of the request's component is off cells(Γ_i),
cells(Γ_{i+1}), cells(Φ_i) and K2_i. -/
theorem traceDX_input_cells (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (a : ParityRequest → Parity) (ctx : DecisionContext)
    (c : CurveCache) (fuel : Nat) (req : ParityRequest) (v : Parity)
    (hin : (traceDX R o ov a ctx c fuel).input = some (req, v)) (w : Cell) (s : Side)
    (hw : (tiling (lapIter i σ₀)).CurveConnected req.entry ⟨w, s⟩) :
    ¬ GammaCells σ₀ i w ∧ ¬ GammaCells σ₀ (i + 1) w ∧ ¬ AttachedCells σ₀ (i + 1) w ∧ ¬ K2 σ₀ i w := by
  obtain ⟨hc, _, _, _, _, hiff⟩ := traceDX_input_closure hR hb o ho ov a ctx c fuel req v hin
  exact traceD_closed_cells hR hb o ho ov ctx c fuel hc w s ((hiff _).mp hw)

/-- Request form of `traceD_closed_visited`: with a correct visitedness oracle (`hov`), every cell of the
request's component is visited at T_i. -/
theorem traceDX_input_visited (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (hov : VisOracleCorrect σ₀ hb i R.erase ov)
    (a : ParityRequest → Parity) (ctx : DecisionContext) (c : CurveCache) (fuel : Nat) (req : ParityRequest)
    (v : Parity) (hin : (traceDX R o ov a ctx c fuel).input = some (req, v)) (w : Cell) (s : Side)
    (hw : (tiling (lapIter i σ₀)).CurveConnected req.entry ⟨w, s⟩) :
    (W σ₀ (returnTime σ₀ hb.finiteRotorSupport i)).visited w = true ∧ visitedIter i σ₀ emptyVisited w = true := by
  obtain ⟨hc, _, _, _, _, hiff⟩ := traceDX_input_closure hR hb o ho ov a ctx c fuel req v hin
  exact traceD_closed_visited hR hb o ho ov hov ctx c fuel hc w s ((hiff _).mp hw)

/-- Request form of `traceD_closed_no_E`: the only entry representative of the request's component at the
decision cell is the request's entry itself. -/
theorem traceDX_input_no_E (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (a : ParityRequest → Parity) (ctx : DecisionContext)
    (c : CurveCache) (fuel : Nat) (req : ParityRequest) (v : Parity)
    (hin : (traceDX R o ov a ctx c fuel).input = some (req, v)) (q : LatticeHalfEdge)
    (hq : TruchetOrientation.isEntry q = true) (hconn : (tiling (lapIter i σ₀)).CurveConnected req.entry q)
    (hcell : q.cell = ctx.cell) : q = req.entry := by
  obtain ⟨hc, he, _, _, _, hiff⟩ := traceDX_input_closure hR hb o ho ov a ctx c fuel req v hin
  rw [he]
  exact traceD_closed_no_E hR hb o ho ov ctx c fuel hc q hq ((hiff q).mp hconn) hcell

/-- Request form of `traceD_closed_decision_arc`: the request's component meets the decision cell only through
the start's arc. -/
theorem traceDX_input_decision_arc (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (a : ParityRequest → Parity) (ctx : DecisionContext)
    (c : CurveCache) (fuel : Nat) (req : ParityRequest) (v : Parity)
    (hin : (traceDX R o ov a ctx c fuel).input = some (req, v)) (s : Side)
    (hs : (tiling (lapIter i σ₀)).CurveConnected req.entry ⟨ctx.cell, s⟩) :
    s = ctx.other ∨ s = (tiling (lapIter i σ₀) ctx.cell).mate ctx.other := by
  obtain ⟨hc, _, _, _, _, hiff⟩ := traceDX_input_closure hR hb o ho ov a ctx c fuel req v hin
  exact traceD_closed_decision_arc hR hb o ho ov ctx c fuel hc s ((hiff _).mp hs)

/-- Request form of `traceD_closed_no_role_arc` (valid context `hv`): no side r of the decision cell with
`ctx.OtherArc σ₀ i r` lies on the request's component. -/
theorem traceDX_input_no_role_arc (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (a : ParityRequest → Parity) (ctx : DecisionContext)
    (hv : ValidContext σ₀ i ctx) (c : CurveCache) (fuel : Nat) (req : ParityRequest) (v : Parity)
    (hin : (traceDX R o ov a ctx c fuel).input = some (req, v)) (r : Side) (hor : ctx.OtherArc σ₀ i r) :
    ¬ (tiling (lapIter i σ₀)).CurveConnected req.entry ⟨ctx.cell, r⟩ := by
  obtain ⟨hc, _, _, _, _, hiff⟩ := traceDX_input_closure hR hb o ho ov a ctx c fuel req v hin
  intro hab
  exact traceD_closed_no_role_arc hR hb o ho ov ctx hv c fuel hc r hor ((hiff _).mp hab)

/-- Request form of `traceD_closed_not_onMirrorLine`: no half-edge of the request's component, entry or exit, is
on the mirror line. -/
theorem traceDX_input_not_onMirrorLine (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (a : ParityRequest → Parity) (ctx : DecisionContext)
    (c : CurveCache) (fuel : Nat) (req : ParityRequest) (v : Parity)
    (hin : (traceDX R o ov a ctx c fuel).input = some (req, v)) (q : LatticeHalfEdge)
    (hq : (tiling (lapIter i σ₀)).CurveConnected req.entry q) : ¬ OnMirrorLine q := by
  obtain ⟨hc, _, _, _, _, hiff⟩ := traceDX_input_closure hR hb o ho ov a ctx c fuel req v hin
  exact traceD_closed_not_onMirrorLine hR hb o ho ov ctx c fuel hc q ((hiff q).mp hq)

end Request

end TurmiteLean.Parity
