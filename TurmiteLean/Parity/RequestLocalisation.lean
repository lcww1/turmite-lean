import TurmiteLean.Parity.RequestPersistence
import TurmiteLean.Parity.MirrorCompression

/-!
# Request localisation III: the geometric certificate of an emitted request and the request interface

**The certificate.** `ComponentCertificate σ₀ i p` bundles the geometric conclusions of `RequestClosure.lean` and
`RequestPersistence.lean` for the T_i component of a half-edge p: every cell is off cells(Γ_i), cells(Γ_{i+1}),
cells(Φ_i), K2_i and cells(Γ_{i+2}) and untouched during laps i, i+1, i+2; the component is the same at T_{i+1},
T_{i+2} and T_{i+3} (three two-way connectivity equivalences); p is off Γ_{i+k} and its component off the mirror
line at T_{i+k}, k ≤ 3. It mentions no record, oracle, cache, tracer or label. It is a property of the component
(`ComponentCertificate.of_connected`); `ComponentCertificate.same`, `ComponentCertificate.notGamma_component`,
`ComponentCertificate.not_onMirrorLine`, `ComponentCertificate.preserved`, `ComponentCertificate.walker` and
`ComponentCertificate.walker_components` unpack it, the last two on the ACTUAL walker at the absolute return times
of i, i+1, i+2, i+3 — σ₀ and the absolute indices are kept; nothing is restarted at a later return.

**Closure and request.** `traceD_closed_certificate`: a closed D-aware trace certifies the component of its start.
`traceDX_input_certificate`: an emitted request certifies the components of the context's start and of the
request's entry (through the reviewed request provenance `traceDX_input_some`). `traceDX_input_walker` and
`traceDX_input_walker_visited` are the actual-walker restatements. The recognition-level facts (cache misses in the
actual incoming cache, stored-domain absences, no-E) mention the record, the oracle, the cache and the context, and
stay the separate theorems of `RequestClosure.lean`.

**Fold and schedule.** For a request emitted by the completed D-aware fold `foldDX` — any answer function, any
initial cache — `foldDX_request_origin` derives from the reviewed provenance theorems `mem_requestsD_iff`,
`receiptDX_exec` and `receiptsDX_align` its originating receipt, that receipt's context and budget (an item of the
supplied list) and its ACTUAL incoming cache `rc.cacheBefore` — the threaded cache of `receiptsDX_threaded`, never
assumed empty (in an empty-cache fold it is empty at the first receipt and is whatever the earlier steps produced
at the later ones) — with the closure, the request's entry and path, the recorded answer, the certificates of the
context's start and of the request's entry, the cache misses of every entry representative in that incoming cache
and no-E (`foldDX_receipt_certificate` per receipt; `foldDX_request_visited` adds actual visitedness with `hov`;
`foldDX_request_valid` the role-arc consequence for valid supplied contexts). For the answer-independent schedule
`scheduleD`: `scheduleD_request_origin` (in the fold with ANY answer function, through `scheduleD_eq`),
`scheduleD_request_certificate`, `scheduleD_position_certificate`, `scheduleD_request_valid`.

**Compressed representatives.** Request positions `a : Fin sched.length`, representative positions
`repFin sched k` / `repPos sched a` (mirror-orbit representatives by first position, themselves positions),
entry half-edges (the representatives of components) and compressed coordinates `k : Fin (cdim sched)` are kept
apart. `compressed_representative_certificate`: the request at the representative position of every coordinate has
a certified component (it is a schedule member, `List.getElem_mem`). `compCorrect_certified`: the k-th clause of the
reviewed `CompCorrect` is, by definition, about the actual crossing parity of exactly that certified component — a
restriction on what a coordinate is about, never on its value. `scheduleD_class_certificate` (the one theorem with
`ReflInvariant σ₀`): the entry at a position and the entry at its representative are `SameOrbit`
(`scheduleD_rep_sameOrbit`), each component certified in its own right (no reflection equivariance of the
certificate is claimed or used). `compressed_input_certificate`: every recorded input `(req, v)` of the compressed
fold is a scheduled request at some position a, and v is the supplied value `w (coord sched a)` of the request's
coordinate, not the coordinate itself (the reviewed `compressed_input_root_coordinate`), with certified components
for the request, for its coordinate's representative and for its receipt's context.

**Unchanged execution.** This is an additive proof layer: no oracle question, transcript, cache behaviour or tracer
is added, and the reviewed footprint and determinism results apply unchanged — `traceDX_det`, `foldDX_det`,
`scheduleD_det`, `compressedFold_footprint_det`; every event stays lawful (`traceDX_events_lawful`,
`foldDX_lawful`).

**The blank start.** `blank_traceDX_input_certificate`, `blank_traceDX_input_walker`,
`blank_traceDX_input_walker_visited`, `blank_foldDX_request_origin`, `blank_scheduleD_request_certificate` and
`blank_compressed_representative_certificate` are the general statements with σ₀ := `blank` and
hb := `blank_blockAligned`, for an arbitrary realising record and correct oracles: restrictions on any emitted
request of the blank trajectory. Nothing here asserts that such a request exists.

**Scope.** Block-aligned starts, one fixed return, a realising record and a correct rotor oracle; not the paper's
class 𝒜. Not claimed: that every certified (geometrically eligible) component emits a request; that the requests are
a minimal M7 residual; that their labels are zero, necessary or determined by stored data; that labels or
components persist beyond T_{i+3}; cross-stage caching or compressed-vector savings.
-/

namespace TurmiteLean.Parity

/-! ## The geometric certificate of a component -/

/-- **The geometric certificate of the T_i component of p** (σ₀ any symbol field; meaningful at the returns of a
block-aligned start). Purely geometric: no record, oracle, cache, tracer or label occurs. -/
structure ComponentCertificate (σ₀ : SymbolField) (i : Nat) (p : LatticeHalfEdge) : Prop where
  /-- Every cell of the component is off cells(Γ_i), cells(Γ_{i+1}) and cells(Φ_i) (`AttachedCells σ₀ (i + 1)`),
  hence off K2_i, and off cells(Γ_{i+2}). -/
  cells : ∀ (w : Cell) (s : Side), (tiling (lapIter i σ₀)).CurveConnected p ⟨w, s⟩ →
    ¬ GammaCells σ₀ i w ∧ ¬ GammaCells σ₀ (i + 1) w ∧ ¬ AttachedCells σ₀ (i + 1) w ∧ ¬ K2 σ₀ i w ∧
      ¬ GammaCells σ₀ (i + 2) w
  /-- Every cell of the component is untouched during laps i, i+1 and i+2. -/
  untouched : ∀ (w : Cell) (s : Side), (tiling (lapIter i σ₀)).CurveConnected p ⟨w, s⟩ →
    UntouchedDuring (lapIter i σ₀) 3 w
  /-- The component of p at T_{i+1} is its component at T_i. -/
  same1 : ∀ q, (tiling (lapIter (i + 1) σ₀)).CurveConnected p q ↔ (tiling (lapIter i σ₀)).CurveConnected p q
  /-- The component of p at T_{i+2} is its component at T_i. -/
  same2 : ∀ q, (tiling (lapIter (i + 2) σ₀)).CurveConnected p q ↔ (tiling (lapIter i σ₀)).CurveConnected p q
  /-- The component of p at T_{i+3} is its component at T_i. -/
  same3 : ∀ q, (tiling (lapIter (i + 3) σ₀)).CurveConnected p q ↔ (tiling (lapIter i σ₀)).CurveConnected p q
  /-- p is not on the origin curve Γ_{i+k}, k ≤ 3 (half-edges; cells may be shared). -/
  notGamma : ∀ k, k ≤ 3 → ¬ OnGamma (lapIter (i + k) σ₀) p
  /-- The component of p at T_{i+k}, k ≤ 3, does not meet the mirror line. -/
  notLine : ∀ k, k ≤ 3 → ¬ MeetsLine (tiling (lapIter (i + k) σ₀)) p

namespace ComponentCertificate
variable {σ₀ : SymbolField} {i : Nat} {p : LatticeHalfEdge}

/-- The three connectivity equivalences as one statement for every k ≤ 3 (k = 0 is trivial). -/
theorem same (hC : ComponentCertificate σ₀ i p) : ∀ k, k ≤ 3 → ∀ q,
    (tiling (lapIter (i + k) σ₀)).CurveConnected p q ↔ (tiling (lapIter i σ₀)).CurveConnected p q := by
  intro k hk
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl | rfl | rfl | rfl
  · exact fun _ => Iff.rfl
  · exact hC.same1
  · exact hC.same2
  · exact hC.same3

/-- **The certificate is a property of the component**: it passes to every half-edge T_i-connected to p. -/
theorem of_connected (hC : ComponentCertificate σ₀ i p) {p' : LatticeHalfEdge}
    (hpp : (tiling (lapIter i σ₀)).CurveConnected p p') : ComponentCertificate σ₀ i p' where
  cells w s hw := hC.cells w s ((tiling (lapIter i σ₀)).curveGraph.connected_trans hpp hw)
  untouched w s hw := hC.untouched w s ((tiling (lapIter i σ₀)).curveGraph.connected_trans hpp hw)
  same1 := component_iff_of_connected hC.same1 hpp
  same2 := component_iff_of_connected hC.same2 hpp
  same3 := component_iff_of_connected hC.same3 hpp
  notGamma k hk := by
    intro hg
    have hpk : (tiling (lapIter (i + k) σ₀)).CurveConnected p p' := (hC.same k hk p').mpr hpp
    have hg' : (tiling (lapIter (i + k) σ₀)).CurveConnected axisEdge p' := hg
    exact hC.notGamma k hk ((tiling (lapIter (i + k) σ₀)).curveGraph.connected_trans hg'
      ((tiling (lapIter (i + k) σ₀)).curveGraph.connected_symm hpk))
  notLine k hk := by
    intro hm
    have hpk : (tiling (lapIter (i + k) σ₀)).CurveConnected p p' := (hC.same k hk p').mpr hpp
    exact hC.notLine k hk ((meetsLine_iff_of_connected _ hpk).mpr hm)

/-- No half-edge of a certified component lies on Γ_{i+k}, k ≤ 3 — the component is not the origin component at
those returns. A statement about half-edges: it may share cells with Γ_{i+3}. -/
theorem notGamma_component (hC : ComponentCertificate σ₀ i p) : ∀ k, k ≤ 3 → ∀ q,
    (tiling (lapIter i σ₀)).CurveConnected p q → ¬ OnGamma (lapIter (i + k) σ₀) q :=
  fun k hk _ hq => (hC.of_connected hq).notGamma k hk

/-- No half-edge of a certified component, entry or exit, is on the mirror line. -/
theorem not_onMirrorLine (hC : ComponentCertificate σ₀ i p) (q : LatticeHalfEdge)
    (hq : (tiling (lapIter i σ₀)).CurveConnected p q) : ¬ OnMirrorLine q :=
  fun hl => hC.notLine 0 (Nat.zero_le 3) ⟨q, hq, hl⟩

/-- **Preservation at the stage fields**: symbol, tile, four crossing counters, four labels and visitedness of
every cell of a certified component at the returns i + k, k ≤ 3 (`preserved_of_untouchedDuring`). -/
theorem preserved (hC : ComponentCertificate σ₀ i p) (w : Cell) (s : Side)
    (hw : (tiling (lapIter i σ₀)).CurveConnected p ⟨w, s⟩) : ∀ k, k ≤ 3 →
      lapIter (i + k) σ₀ w = lapIter i σ₀ w ∧
      tiling (lapIter (i + k) σ₀) w = tiling (lapIter i σ₀) w ∧
      (∀ (t : Counters) (s' : Side), countersIter (i + k) σ₀ t ⟨w, s'⟩ = countersIter i σ₀ t ⟨w, s'⟩) ∧
      (∀ (τ : Labels) (s' : Side), labelsIter (i + k) σ₀ τ ⟨w, s'⟩ = labelsIter i σ₀ τ ⟨w, s'⟩) ∧
      (∀ V : Cell → Bool, visitedIter (i + k) σ₀ V w = visitedIter i σ₀ V w) :=
  preserved_of_untouchedDuring σ₀ i w (hC.untouched w s hw)

/-- **Preservation on the actual walker** at the absolute return times of i and i + k, k ≤ 3, for a block-aligned
σ₀: actual symbol, tile, four crossing counters, four actual crossing parities and visited flag of every cell of a
certified component (`walker_preserved_of_untouchedDuring`). -/
theorem walker (hC : ComponentCertificate σ₀ i p) (hb : BlockAligned σ₀) (w : Cell) (s : Side)
    (hw : (tiling (lapIter i σ₀)).CurveConnected p ⟨w, s⟩) : ∀ k, k ≤ 3 →
      (W σ₀ (returnTime σ₀ hb.finiteRotorSupport (i + k))).symbols w =
        (W σ₀ (returnTime σ₀ hb.finiteRotorSupport i)).symbols w ∧
      tiling (W σ₀ (returnTime σ₀ hb.finiteRotorSupport (i + k))).symbols w =
        tiling (W σ₀ (returnTime σ₀ hb.finiteRotorSupport i)).symbols w ∧
      (∀ s' : Side, (W σ₀ (returnTime σ₀ hb.finiteRotorSupport (i + k))).counters ⟨w, s'⟩ =
        (W σ₀ (returnTime σ₀ hb.finiteRotorSupport i)).counters ⟨w, s'⟩) ∧
      (∀ s' : Side, historyParity σ₀ hb (i + k) ⟨w, s'⟩ = historyParity σ₀ hb i ⟨w, s'⟩) ∧
      (W σ₀ (returnTime σ₀ hb.finiteRotorSupport (i + k))).visited w =
        (W σ₀ (returnTime σ₀ hb.finiteRotorSupport i)).visited w :=
  walker_preserved_of_untouchedDuring σ₀ hb i w (hC.untouched w s hw)

/-- **The component on the actual walker**: in the tilings of the actual walker states at the return times of
i + k, k ≤ 3, the component of p is its component at T_i, p is not on the origin curve and the component does not
meet the mirror line (`W_returnTime_symbols`). -/
theorem walker_components (hC : ComponentCertificate σ₀ i p) (hb : BlockAligned σ₀) : ∀ k, k ≤ 3 →
    (∀ q, (tiling (W σ₀ (returnTime σ₀ hb.finiteRotorSupport (i + k))).symbols).CurveConnected p q ↔
      (tiling (W σ₀ (returnTime σ₀ hb.finiteRotorSupport i)).symbols).CurveConnected p q) ∧
    ¬ OnGamma (W σ₀ (returnTime σ₀ hb.finiteRotorSupport (i + k))).symbols p ∧
    ¬ MeetsLine (tiling (W σ₀ (returnTime σ₀ hb.finiteRotorSupport (i + k))).symbols) p := by
  intro k hk
  rw [W_returnTime_symbols σ₀ hb (i + k), W_returnTime_symbols σ₀ hb i]
  exact ⟨hC.same k hk, hC.notGamma k hk, hC.notLine k hk⟩

end ComponentCertificate

/-! ## Closure, request and the actual walker -/

section Localisation
variable {R : StoredArcState} {σ₀ : SymbolField} {i : Nat}

/-- **A closed D-aware trace certifies the component of its start** — every field from `RequestClosure.lean`
and `RequestPersistence.lean`. Hypotheses: a realising record, block alignment, a correct rotor oracle, the
closure; any visitedness oracle and any incoming cache. -/
theorem traceD_closed_certificate (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (ctx : DecisionContext) (c : CurveCache) (fuel : Nat)
    (h : (traceD R o ov ctx c fuel).outcome = .closedWithoutAnchor) : ComponentCertificate σ₀ i ctx.start where
  cells w s hw :=
    have hc := traceD_closed_cells hR hb o ho ov ctx c fuel h w s hw
    ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2, traceD_closed_not_gamma2 hR hb o ho ov ctx c fuel h w s hw⟩
  untouched w s hw := (traceD_closed_untouched hR hb o ho ov ctx c fuel h w s hw).1
  same1 := (traceD_closed_same_component hR hb o ho ov ctx c fuel h).1
  same2 := (traceD_closed_same_component hR hb o ho ov ctx c fuel h).2.1
  same3 := (traceD_closed_same_component hR hb o ho ov ctx c fuel h).2.2
  notGamma k hk := traceD_closed_not_onGamma hR hb o ho ov ctx c fuel h k hk ctx.start (.refl _)
  notLine := traceD_closed_not_meetsLine_later hR hb o ho ov ctx c fuel h

/-- **An emitted request certifies its component**, at the context's start and at the request's entry (the
reviewed `traceDX_input_some` through `traceDX_input_closure`, then `ComponentCertificate.of_connected`).
Hypotheses as in `traceD_closed_certificate`, with the recorded input in place of the closure. -/
theorem traceDX_input_certificate (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (a : ParityRequest → Parity) (ctx : DecisionContext)
    (c : CurveCache) (fuel : Nat) (req : ParityRequest) (v : Parity)
    (hin : (traceDX R o ov a ctx c fuel).input = some (req, v)) :
    ComponentCertificate σ₀ i ctx.start ∧ ComponentCertificate σ₀ i req.entry := by
  obtain ⟨hc, _, _, _, hse, _⟩ := traceDX_input_closure hR hb o ho ov a ctx c fuel req v hin
  have hC := traceD_closed_certificate hR hb o ho ov ctx c fuel hc
  exact ⟨hC, hC.of_connected hse⟩

/-- **The emitted request on the actual walker, with absolute return indices.** For k ≤ 3, in the tilings of the
actual walker states at the return times of i and i + k (σ₀ kept, nothing restarted): the request's component is
the same, its entry is not on the origin curve, the component does not meet the mirror line, and every cell of it
keeps its actual symbol, tile, four crossing counters, four actual crossing parities and visited flag. -/
theorem traceDX_input_walker (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (a : ParityRequest → Parity) (ctx : DecisionContext)
    (c : CurveCache) (fuel : Nat) (req : ParityRequest) (v : Parity)
    (hin : (traceDX R o ov a ctx c fuel).input = some (req, v)) : ∀ k, k ≤ 3 →
      (∀ q, (tiling (W σ₀ (returnTime σ₀ hb.finiteRotorSupport (i + k))).symbols).CurveConnected req.entry q ↔
        (tiling (W σ₀ (returnTime σ₀ hb.finiteRotorSupport i)).symbols).CurveConnected req.entry q) ∧
      ¬ OnGamma (W σ₀ (returnTime σ₀ hb.finiteRotorSupport (i + k))).symbols req.entry ∧
      ¬ MeetsLine (tiling (W σ₀ (returnTime σ₀ hb.finiteRotorSupport (i + k))).symbols) req.entry ∧
      ∀ (w : Cell) (s : Side),
        (tiling (W σ₀ (returnTime σ₀ hb.finiteRotorSupport i)).symbols).CurveConnected req.entry ⟨w, s⟩ →
        (W σ₀ (returnTime σ₀ hb.finiteRotorSupport (i + k))).symbols w =
          (W σ₀ (returnTime σ₀ hb.finiteRotorSupport i)).symbols w ∧
        tiling (W σ₀ (returnTime σ₀ hb.finiteRotorSupport (i + k))).symbols w =
          tiling (W σ₀ (returnTime σ₀ hb.finiteRotorSupport i)).symbols w ∧
        (∀ s' : Side, (W σ₀ (returnTime σ₀ hb.finiteRotorSupport (i + k))).counters ⟨w, s'⟩ =
          (W σ₀ (returnTime σ₀ hb.finiteRotorSupport i)).counters ⟨w, s'⟩) ∧
        (∀ s' : Side, historyParity σ₀ hb (i + k) ⟨w, s'⟩ = historyParity σ₀ hb i ⟨w, s'⟩) ∧
        (W σ₀ (returnTime σ₀ hb.finiteRotorSupport (i + k))).visited w =
          (W σ₀ (returnTime σ₀ hb.finiteRotorSupport i)).visited w := by
  have hC := (traceDX_input_certificate hR hb o ho ov a ctx c fuel req v hin).2
  intro k hk
  obtain ⟨h1, h2, h3⟩ := hC.walker_components hb k hk
  refine ⟨h1, h2, h3, fun w s hw => ?_⟩
  rw [W_returnTime_symbols σ₀ hb i] at hw
  exact hC.walker hb w s hw k hk

/-- **Actual visitedness at the returns i, i+1, i+2, i+3**: with a correct visitedness oracle (`hov`), every cell of
the request's component is visited by the actual walker at the return times of i + k, k ≤ 3 (visited at T_i by
`traceDX_input_visited`, and the flag is preserved). -/
theorem traceDX_input_walker_visited (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (hov : VisOracleCorrect σ₀ hb i R.erase ov)
    (a : ParityRequest → Parity) (ctx : DecisionContext) (c : CurveCache) (fuel : Nat) (req : ParityRequest)
    (v : Parity) (hin : (traceDX R o ov a ctx c fuel).input = some (req, v)) (w : Cell) (s : Side)
    (hw : (tiling (W σ₀ (returnTime σ₀ hb.finiteRotorSupport i)).symbols).CurveConnected req.entry ⟨w, s⟩) :
    ∀ k, k ≤ 3 → (W σ₀ (returnTime σ₀ hb.finiteRotorSupport (i + k))).visited w = true := by
  rw [W_returnTime_symbols σ₀ hb i] at hw
  have hv := (traceDX_input_visited hR hb o ho ov hov a ctx c fuel req v hin w s hw).1
  have hC := (traceDX_input_certificate hR hb o ho ov a ctx c fuel req v hin).2
  intro k hk
  rw [(hC.walker hb w s hw k hk).2.2.2.2]
  exact hv

/-! ## The fold and the schedule -/

/-- **A receipt that recorded a request.** For every receipt of the completed D-aware fold (any answer function
`a`, any initial cache `c`) whose recorded input is `(req, v)`: its context and budget are an item of the supplied
list (`receiptsDX_align`), it is the execution at its own ACTUAL incoming cache `rc.cacheBefore`
(`receiptDX_exec`), that trace closed, the request's entry is the normalised start and its path the recorded path,
`v = a req`, the context's start and the request's entry have certified components, every entry representative of
the component is a miss in `rc.cacheBefore`, and no-E holds at the context's cell. -/
theorem foldDX_receipt_certificate (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (a : ParityRequest → Parity)
    (items : List (DecisionContext × Nat)) (c : CurveCache) (rc : ReceiptDX)
    (hrc : rc ∈ (foldDX R o ov a items c).1) (req : ParityRequest) (v : Parity)
    (hin : rc.result.input = some (req, v)) :
    (rc.ctx, rc.fuel) ∈ items ∧ rc.result = traceDX R o ov a rc.ctx rc.cacheBefore rc.fuel ∧
      (traceD R o ov rc.ctx rc.cacheBefore rc.fuel).outcome = .closedWithoutAnchor ∧
      req.entry = normalise R o rc.ctx.start ∧ req.path = (traceD R o ov rc.ctx rc.cacheBefore rc.fuel).path ∧
      v = a req ∧ ComponentCertificate σ₀ i rc.ctx.start ∧ ComponentCertificate σ₀ i req.entry ∧
      (∀ q, TruchetOrientation.isEntry q = true → (tiling (lapIter i σ₀)).CurveConnected req.entry q →
        rc.cacheBefore.lookup q = none) ∧
      (∀ q, TruchetOrientation.isEntry q = true → (tiling (lapIter i σ₀)).CurveConnected req.entry q →
        q.cell = rc.ctx.cell → q = req.entry) := by
  have hexec := receiptDX_exec R o ov a items c rc hrc
  have hitem : (rc.ctx, rc.fuel) ∈ items := by
    rw [← receiptsDX_align R o ov a items c]
    exact List.mem_map.mpr ⟨rc, hrc, rfl⟩
  rw [hexec] at hin
  obtain ⟨hc, he, hp, hv, _, _⟩ := traceDX_input_closure hR hb o ho ov a rc.ctx rc.cacheBefore rc.fuel req v hin
  obtain ⟨hC1, hC2⟩ := traceDX_input_certificate hR hb o ho ov a rc.ctx rc.cacheBefore rc.fuel req v hin
  exact ⟨hitem, hexec, hc, he, hp, hv, hC1, hC2,
    fun q hq hconn => traceDX_input_miss hR hb o ho ov a rc.ctx rc.cacheBefore rc.fuel req v hin q hq hconn,
    fun q hq hconn hcell => traceDX_input_no_E hR hb o ho ov a rc.ctx rc.cacheBefore rc.fuel req v hin q hq
      hconn hcell⟩

/-- **The origin of an emitted request of the fold**: its originating receipt (`mem_requestsD_iff`), with that
receipt's context, budget and actual incoming cache and all the facts of `foldDX_receipt_certificate`. -/
theorem foldDX_request_origin (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (a : ParityRequest → Parity)
    (items : List (DecisionContext × Nat)) (c : CurveCache) (req : ParityRequest)
    (hreq : req ∈ ReceiptDX.requests (foldDX R o ov a items c).1) :
    ∃ rc ∈ (foldDX R o ov a items c).1, ∃ v, rc.result.input = some (req, v) ∧
      (rc.ctx, rc.fuel) ∈ items ∧ rc.result = traceDX R o ov a rc.ctx rc.cacheBefore rc.fuel ∧
      (traceD R o ov rc.ctx rc.cacheBefore rc.fuel).outcome = .closedWithoutAnchor ∧
      req.entry = normalise R o rc.ctx.start ∧ req.path = (traceD R o ov rc.ctx rc.cacheBefore rc.fuel).path ∧
      v = a req ∧ ComponentCertificate σ₀ i rc.ctx.start ∧ ComponentCertificate σ₀ i req.entry ∧
      (∀ q, TruchetOrientation.isEntry q = true → (tiling (lapIter i σ₀)).CurveConnected req.entry q →
        rc.cacheBefore.lookup q = none) ∧
      (∀ q, TruchetOrientation.isEntry q = true → (tiling (lapIter i σ₀)).CurveConnected req.entry q →
        q.cell = rc.ctx.cell → q = req.entry) := by
  obtain ⟨rc, hrc, v, hin⟩ := (mem_requestsD_iff _ req).mp hreq
  exact ⟨rc, hrc, v, hin, foldDX_receipt_certificate hR hb o ho ov a items c rc hrc req v hin⟩

/-- **Actual visitedness of an emitted request's component** (with a correct visitedness oracle `hov`): every cell
is visited at T_i. -/
theorem foldDX_request_visited (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (hov : VisOracleCorrect σ₀ hb i R.erase ov)
    (a : ParityRequest → Parity) (items : List (DecisionContext × Nat)) (c : CurveCache) (req : ParityRequest)
    (hreq : req ∈ ReceiptDX.requests (foldDX R o ov a items c).1) :
    ∃ rc ∈ (foldDX R o ov a items c).1, ∃ v, rc.result.input = some (req, v) ∧
      ∀ (w : Cell) (s : Side), (tiling (lapIter i σ₀)).CurveConnected req.entry ⟨w, s⟩ →
        (W σ₀ (returnTime σ₀ hb.finiteRotorSupport i)).visited w = true := by
  obtain ⟨rc, hrc, v, hin⟩ := (mem_requestsD_iff _ req).mp hreq
  refine ⟨rc, hrc, v, hin, fun w s hw => ?_⟩
  rw [receiptDX_exec R o ov a items c rc hrc] at hin
  exact (traceDX_input_visited hR hb o ho ov hov a rc.ctx rc.cacheBefore rc.fuel req v hin w s hw).1

/-- **Valid supplied contexts**: if every supplied context is valid (`hvalid`; at the stage level this is the
reviewed `node7_items_valid` / `node11_items_valid`), the originating context of an emitted request is valid and no
side r of its decision cell with `rc.ctx.OtherArc σ₀ i r` (validity provides a role side with this property) lies
on the request's component. -/
theorem foldDX_request_valid (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (a : ParityRequest → Parity)
    (items : List (DecisionContext × Nat)) (c : CurveCache) (hvalid : ∀ x ∈ items, ValidContext σ₀ i x.1)
    (req : ParityRequest) (hreq : req ∈ ReceiptDX.requests (foldDX R o ov a items c).1) :
    ∃ rc ∈ (foldDX R o ov a items c).1, ∃ v, rc.result.input = some (req, v) ∧ ValidContext σ₀ i rc.ctx ∧
      ∀ r, rc.ctx.OtherArc σ₀ i r → ¬ (tiling (lapIter i σ₀)).CurveConnected req.entry ⟨rc.ctx.cell, r⟩ := by
  obtain ⟨rc, hrc, v, hin⟩ := (mem_requestsD_iff _ req).mp hreq
  have hitem : (rc.ctx, rc.fuel) ∈ items := by
    rw [← receiptsDX_align R o ov a items c]
    exact List.mem_map.mpr ⟨rc, hrc, rfl⟩
  have hv : ValidContext σ₀ i rc.ctx := hvalid _ hitem
  refine ⟨rc, hrc, v, hin, hv, fun r hor => ?_⟩
  rw [receiptDX_exec R o ov a items c rc hrc] at hin
  exact traceDX_input_no_role_arc hR hb o ho ov a rc.ctx hv rc.cacheBefore rc.fuel req v hin r hor

/-- **The origin of a scheduled request**, in the empty-cache fold with ANY answer function `a` (the schedule is
answer-independent, `scheduleD_eq`): the facts of `foldDX_request_origin`. The incoming cache of the originating
receipt is the actual threaded one (`receiptsDX_threaded`), never assumed empty. -/
theorem scheduleD_request_origin (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (items : List (DecisionContext × Nat))
    (a : ParityRequest → Parity) (req : ParityRequest) (hreq : req ∈ scheduleD R o ov items) :
    ∃ rc ∈ (foldDXFromEmpty R o ov a items).1, ∃ v, rc.result.input = some (req, v) ∧
      (rc.ctx, rc.fuel) ∈ items ∧ rc.result = traceDX R o ov a rc.ctx rc.cacheBefore rc.fuel ∧
      (traceD R o ov rc.ctx rc.cacheBefore rc.fuel).outcome = .closedWithoutAnchor ∧
      req.entry = normalise R o rc.ctx.start ∧ req.path = (traceD R o ov rc.ctx rc.cacheBefore rc.fuel).path ∧
      v = a req ∧ ComponentCertificate σ₀ i rc.ctx.start ∧ ComponentCertificate σ₀ i req.entry ∧
      (∀ q, TruchetOrientation.isEntry q = true → (tiling (lapIter i σ₀)).CurveConnected req.entry q →
        rc.cacheBefore.lookup q = none) ∧
      (∀ q, TruchetOrientation.isEntry q = true → (tiling (lapIter i σ₀)).CurveConnected req.entry q →
        q.cell = rc.ctx.cell → q = req.entry) := by
  have hreq' : req ∈ ReceiptDX.requests (foldDX R o ov a items CurveCache.empty).1 := by
    have hs : ReceiptDX.requests (foldDXFromEmpty R o ov a items).1 = scheduleD R o ov items :=
      scheduleD_eq R o ov a items
    have hreq'' : req ∈ ReceiptDX.requests (foldDXFromEmpty R o ov a items).1 := by
      rw [hs]
      exact hreq
    exact hreq''
  exact foldDX_request_origin hR hb o ho ov a items CurveCache.empty req hreq'

/-- **Every scheduled request's entry has a certified component.** -/
theorem scheduleD_request_certificate (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (items : List (DecisionContext × Nat)) :
    ∀ req ∈ scheduleD R o ov items, ComponentCertificate σ₀ i req.entry := by
  intro req hreq
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hC, _⟩ :=
    scheduleD_request_origin hR hb o ho ov items dummyAnswer req hreq
  exact hC

/-- **Every schedule position** `a : Fin sched.length` carries a request whose entry has a certified component. -/
theorem scheduleD_position_certificate (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (items : List (DecisionContext × Nat))
    (a : Fin (scheduleD R o ov items).length) :
    ComponentCertificate σ₀ i ((scheduleD R o ov items)[a.1]'a.2).entry :=
  scheduleD_request_certificate hR hb o ho ov items _ (List.getElem_mem a.2)

/-- The schedule form of `foldDX_request_valid` (the empty-cache fold with the answer-independent schedule). -/
theorem scheduleD_request_valid (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (items : List (DecisionContext × Nat))
    (hvalid : ∀ x ∈ items, ValidContext σ₀ i x.1) (req : ParityRequest) (hreq : req ∈ scheduleD R o ov items) :
    ∃ rc ∈ (foldDXFromEmpty R o ov dummyAnswer items).1, ∃ v, rc.result.input = some (req, v) ∧
      ValidContext σ₀ i rc.ctx ∧
      ∀ r, rc.ctx.OtherArc σ₀ i r → ¬ (tiling (lapIter i σ₀)).CurveConnected req.entry ⟨rc.ctx.cell, r⟩ :=
  foldDX_request_valid hR hb o ho ov dummyAnswer items CurveCache.empty hvalid req hreq

/-! ## Compressed representatives -/

/-- **Every compressed coordinate's representative request has a certified component.** For a coordinate
`k : Fin (cdim sched)`, the representative position `repFin sched k : Fin sched.length` carries a schedule member
(`List.getElem_mem`), whose entry's component is certified. Positions, representatives and coordinates stay
distinct objects. -/
theorem compressed_representative_certificate (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (items : List (DecisionContext × Nat))
    (k : Fin (cdim (scheduleD R o ov items))) :
    ComponentCertificate σ₀ i ((scheduleD R o ov items)[(repFin (scheduleD R o ov items) k).1]'
      (repFin (scheduleD R o ov items) k).2).entry :=
  scheduleD_position_certificate hR hb o ho ov items (repFin (scheduleD R o ov items) k)

/-- **What a compressed coordinate is about.** The reviewed compressed correctness predicate `CompCorrect` states,
coordinate by coordinate and by definition (`Iff.rfl`), the actual crossing parity at the entry of the
representative request — and that entry's component is certified. A restriction on what each coordinate can be
about; nothing is said about its value, and no correctness of any vector is assumed. -/
theorem compCorrect_certified (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (items : List (DecisionContext × Nat))
    (w : Fin (cdim (scheduleD R o ov items)) → Parity) :
    (CompCorrect σ₀ hb i (scheduleD R o ov items) w ↔
      ∀ k : Fin (cdim (scheduleD R o ov items)),
        historyParity σ₀ hb i ((scheduleD R o ov items)[(repFin (scheduleD R o ov items) k).1]'
          (repFin (scheduleD R o ov items) k).2).entry = w k) ∧
    ∀ k : Fin (cdim (scheduleD R o ov items)),
      ComponentCertificate σ₀ i ((scheduleD R o ov items)[(repFin (scheduleD R o ov items) k).1]'
        (repFin (scheduleD R o ov items) k).2).entry :=
  ⟨Iff.rfl, compressed_representative_certificate hR hb o ho ov items⟩

/-- **The class of a position** (reflection-invariant σ₀ — the one theorem of this layer that uses `hρ`): the
representative of the coordinate of a position a is its representative position (`repFin_coord`); the entries at a
and at that representative are `SameOrbit` (the reviewed `scheduleD_rep_sameOrbit`: equal components or mirror
images); and both components are certified in their own right. -/
theorem scheduleD_class_certificate (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hρ : ReflInvariant σ₀)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (items : List (DecisionContext × Nat))
    (a : Fin (scheduleD R o ov items).length) :
    repFin (scheduleD R o ov items) (coord (scheduleD R o ov items) a) = repPos (scheduleD R o ov items) a ∧
    SameOrbit (tiling (lapIter i σ₀)) ((scheduleD R o ov items)[a.1]'a.2).entry
      ((scheduleD R o ov items)[(repPos (scheduleD R o ov items) a).1]'(repPos (scheduleD R o ov items) a).2).entry ∧
    ComponentCertificate σ₀ i ((scheduleD R o ov items)[a.1]'a.2).entry ∧
    ComponentCertificate σ₀ i
      ((scheduleD R o ov items)[(repPos (scheduleD R o ov items) a).1]'(repPos (scheduleD R o ov items) a).2).entry :=
  ⟨repFin_coord _ a, scheduleD_rep_sameOrbit hR hb hρ o ho ov items a.1 a.2,
    scheduleD_position_certificate hR hb o ho ov items a,
    scheduleD_position_certificate hR hb o ho ov items (repPos _ a)⟩

/-- **A recorded input of the compressed fold.** For the receipt at position j of `compressedFold` with recorded
input `(req, v)`: the request is the scheduled request at some position a, and `v` is the supplied value
`w (coord sched a)` of the request's coordinate (sched := `scheduleD R o ov items`), not the coordinate itself
(the reviewed `compressed_input_root_coordinate`); the request's component, the component at the representative
position of that coordinate and the component of the receipt's context are certified; and every entry
representative of the request's component is a miss in the receipt's actual incoming cache. -/
theorem compressed_input_certificate (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (items : List (DecisionContext × Nat))
    (w : Fin (cdim (scheduleD R o ov items)) → Parity) (j : Nat) (rc : ReceiptDX)
    (hj : (compressedFold R o ov items w).1[j]? = some rc) (req : ParityRequest) (v : Parity)
    (hin : rc.result.input = some (req, v)) :
    ∃ a : Fin (scheduleD R o ov items).length, (scheduleD R o ov items)[a.1]'a.2 = req ∧
      v = w (coord (scheduleD R o ov items) a) ∧ ComponentCertificate σ₀ i req.entry ∧
      ComponentCertificate σ₀ i
        ((scheduleD R o ov items)[(repFin (scheduleD R o ov items) (coord (scheduleD R o ov items) a)).1]'
          (repFin (scheduleD R o ov items) (coord (scheduleD R o ov items) a)).2).entry ∧
      ComponentCertificate σ₀ i rc.ctx.start ∧
      (∀ q, TruchetOrientation.isEntry q = true → (tiling (lapIter i σ₀)).CurveConnected req.entry q →
        rc.cacheBefore.lookup q = none) := by
  obtain ⟨a, ha, hv, _⟩ := compressed_input_root_coordinate R o ov items w j rc hj req v hin
  have hrc : rc ∈ (compressedFold R o ov items w).1 := List.mem_of_getElem? hj
  obtain ⟨_, _, _, _, _, _, hC1, hC2, hmiss, _⟩ := foldDX_receipt_certificate hR hb o ho ov
    (decode (scheduleD R o ov items) (expand (scheduleD R o ov items) w)) items CurveCache.empty rc hrc req v hin
  exact ⟨a, ha, hv, hC2, compressed_representative_certificate hR hb o ho ov items _, hC1, hmiss⟩

end Localisation

/-! ## The blank start -/

section Blank
variable {R : StoredArcState} {i : Nat}

/-- `traceDX_input_certificate` at σ₀ := `blank`, hb := `blank_blockAligned`. -/
theorem blank_traceDX_input_certificate (hR : RealisesArcs R blank i)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect blank blank_blockAligned i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (a : ParityRequest → Parity) (ctx : DecisionContext)
    (c : CurveCache) (fuel : Nat) (req : ParityRequest) (v : Parity)
    (hin : (traceDX R o ov a ctx c fuel).input = some (req, v)) :
    ComponentCertificate blank i ctx.start ∧ ComponentCertificate blank i req.entry :=
  traceDX_input_certificate hR blank_blockAligned o ho ov a ctx c fuel req v hin

/-- `traceDX_input_walker` at σ₀ := `blank`, hb := `blank_blockAligned`: the actual blank walker at the absolute
return times of i, i+1, i+2, i+3. -/
theorem blank_traceDX_input_walker (hR : RealisesArcs R blank i)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect blank blank_blockAligned i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (a : ParityRequest → Parity) (ctx : DecisionContext)
    (c : CurveCache) (fuel : Nat) (req : ParityRequest) (v : Parity)
    (hin : (traceDX R o ov a ctx c fuel).input = some (req, v)) : ∀ k, k ≤ 3 →
      (∀ q, (tiling (W blank (returnTime blank blank_blockAligned.finiteRotorSupport (i + k))).symbols).CurveConnected
          req.entry q ↔
        (tiling (W blank (returnTime blank blank_blockAligned.finiteRotorSupport i)).symbols).CurveConnected
          req.entry q) ∧
      ¬ OnGamma (W blank (returnTime blank blank_blockAligned.finiteRotorSupport (i + k))).symbols req.entry ∧
      ¬ MeetsLine (tiling (W blank (returnTime blank blank_blockAligned.finiteRotorSupport (i + k))).symbols)
        req.entry ∧
      ∀ (w : Cell) (s : Side),
        (tiling (W blank (returnTime blank blank_blockAligned.finiteRotorSupport i)).symbols).CurveConnected
          req.entry ⟨w, s⟩ →
        (W blank (returnTime blank blank_blockAligned.finiteRotorSupport (i + k))).symbols w =
          (W blank (returnTime blank blank_blockAligned.finiteRotorSupport i)).symbols w ∧
        tiling (W blank (returnTime blank blank_blockAligned.finiteRotorSupport (i + k))).symbols w =
          tiling (W blank (returnTime blank blank_blockAligned.finiteRotorSupport i)).symbols w ∧
        (∀ s' : Side, (W blank (returnTime blank blank_blockAligned.finiteRotorSupport (i + k))).counters ⟨w, s'⟩ =
          (W blank (returnTime blank blank_blockAligned.finiteRotorSupport i)).counters ⟨w, s'⟩) ∧
        (∀ s' : Side, historyParity blank blank_blockAligned (i + k) ⟨w, s'⟩ =
          historyParity blank blank_blockAligned i ⟨w, s'⟩) ∧
        (W blank (returnTime blank blank_blockAligned.finiteRotorSupport (i + k))).visited w =
          (W blank (returnTime blank blank_blockAligned.finiteRotorSupport i)).visited w :=
  traceDX_input_walker hR blank_blockAligned o ho ov a ctx c fuel req v hin

/-- `traceDX_input_walker_visited` at σ₀ := `blank`, hb := `blank_blockAligned`. -/
theorem blank_traceDX_input_walker_visited (hR : RealisesArcs R blank i)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect blank blank_blockAligned i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (hov : VisOracleCorrect blank blank_blockAligned i R.erase ov)
    (a : ParityRequest → Parity) (ctx : DecisionContext) (c : CurveCache) (fuel : Nat) (req : ParityRequest)
    (v : Parity) (hin : (traceDX R o ov a ctx c fuel).input = some (req, v)) (w : Cell) (s : Side)
    (hw : (tiling (W blank (returnTime blank blank_blockAligned.finiteRotorSupport i)).symbols).CurveConnected
      req.entry ⟨w, s⟩) :
    ∀ k, k ≤ 3 → (W blank (returnTime blank blank_blockAligned.finiteRotorSupport (i + k))).visited w = true :=
  traceDX_input_walker_visited hR blank_blockAligned o ho ov hov a ctx c fuel req v hin w s hw

/-- `foldDX_request_origin` at σ₀ := `blank`, hb := `blank_blockAligned`. -/
theorem blank_foldDX_request_origin (hR : RealisesArcs R blank i)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect blank blank_blockAligned i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (a : ParityRequest → Parity)
    (items : List (DecisionContext × Nat)) (c : CurveCache) (req : ParityRequest)
    (hreq : req ∈ ReceiptDX.requests (foldDX R o ov a items c).1) :
    ∃ rc ∈ (foldDX R o ov a items c).1, ∃ v, rc.result.input = some (req, v) ∧
      (rc.ctx, rc.fuel) ∈ items ∧ rc.result = traceDX R o ov a rc.ctx rc.cacheBefore rc.fuel ∧
      (traceD R o ov rc.ctx rc.cacheBefore rc.fuel).outcome = .closedWithoutAnchor ∧
      req.entry = normalise R o rc.ctx.start ∧ req.path = (traceD R o ov rc.ctx rc.cacheBefore rc.fuel).path ∧
      v = a req ∧ ComponentCertificate blank i rc.ctx.start ∧ ComponentCertificate blank i req.entry ∧
      (∀ q, TruchetOrientation.isEntry q = true → (tiling (lapIter i blank)).CurveConnected req.entry q →
        rc.cacheBefore.lookup q = none) ∧
      (∀ q, TruchetOrientation.isEntry q = true → (tiling (lapIter i blank)).CurveConnected req.entry q →
        q.cell = rc.ctx.cell → q = req.entry) :=
  foldDX_request_origin hR blank_blockAligned o ho ov a items c req hreq

/-- `scheduleD_request_certificate` at σ₀ := `blank`, hb := `blank_blockAligned`. -/
theorem blank_scheduleD_request_certificate (hR : RealisesArcs R blank i)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect blank blank_blockAligned i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (items : List (DecisionContext × Nat)) :
    ∀ req ∈ scheduleD R o ov items, ComponentCertificate blank i req.entry :=
  scheduleD_request_certificate hR blank_blockAligned o ho ov items

/-- `compressed_representative_certificate` at σ₀ := `blank`, hb := `blank_blockAligned`. -/
theorem blank_compressed_representative_certificate (hR : RealisesArcs R blank i)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect blank blank_blockAligned i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (items : List (DecisionContext × Nat))
    (k : Fin (cdim (scheduleD R o ov items))) :
    ComponentCertificate blank i ((scheduleD R o ov items)[(repFin (scheduleD R o ov items) k).1]'
      (repFin (scheduleD R o ov items) k).2).entry :=
  compressed_representative_certificate hR blank_blockAligned o ho ov items k

end Blank

end TurmiteLean.Parity
