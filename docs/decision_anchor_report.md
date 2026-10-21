# The decision-cell anchor E, its integration into single-curve tracing, and explicit semantic closure — correspondence report

Status: **COMPLETE within its bounded scope** (written 2026-10-21 17:07 BST). Semantic closure is explicit (a negative core probe characterised in observable terms; every cell of a closed trace's curve off cells(Γ_i), cells(Γ_{i+1}), cells(Φ_i) and visited at T_i, under both oracle promises); the anchor E is proved on actual history for both node kinds with its decision bits; E is recognised from traversal data alone through a local geometric fact; a contextual tracer incorporates E beside the core anchors with explicit outcomes and transcript, and keeps every operational guarantee (completeness with the period as budget, stability, lawful access, no question for E, finite-footprint determinism); every returned value is sound against the actual crossing parity of the starting other arc, E is consistent with any core anchor on the curve, the decision formulas follow, recognition is complete when a role arc lies on the traced component, and closure certifies the absence of the core anchors and of E. No empirical execution occurred. Every proof is kernel-checked (§9).

Branch `lean/decision-anchor-2026-10-21` from the reviewed baseline `ceef44a`. The instruction is recorded verbatim in [decision_anchor_instruction_verbatim.md](decision_anchor_instruction_verbatim.md). `vant-hunts` and `Turmites` were read only; pre-existing untracked material is untouched; no earlier commit was amended; nothing was pushed. No existing definition or theorem statement was changed (the one edit to an existing module is the docstring of §1).

## 1. Semantic closure made explicit (`TurmiteLean/Parity/SemanticClosure.lean`)

The completed `trace_closed_certifies` is preserved; its docstring now says that it concerns RECOGNITION by the probe with the supplied visitedness oracle (no correctness premise) and points to the semantic corollary. The distinction: a negative probe means the probe did not recognise an anchor; only with correct oracles does it mean the cell carries none.

```
theorem anchorValue_eq_none_iff (S) (w) (k) (obs) : anchorValue S w k obs = none ↔
  ¬ S.Gamma0Cell w ∧ ¬ S.Gamma1Cell w ∧ ¬ S.PiDom w ∧ (∀ h : S.NDom w, S.N ⟨w, h⟩ = true) ∧ (¬ S.NDom w → obs ≠ some false)
theorem probe_eq_none_iff (R) (ov) (w) (k) : probe R ov w k = none ↔
  ¬ R.erase.Gamma0Cell w ∧ ¬ R.erase.Gamma1Cell w ∧ ¬ R.erase.PiDom w ∧ (∀ h : R.erase.NDom w, R.erase.N ⟨w, h⟩ = true) ∧ (∀ h : ¬ R.erase.NDom w, ov ⟨w, h⟩ = true)
theorem trace_closed_semantic (hR : RealisesArcs R σ₀ i) (hb) (o) (ho : RotorOracleCorrect …) (ov) (hov : VisOracleCorrect …) (p₀) (fuel)
  (h : trace R o ov p₀ fuel = .closedWithoutCoreAnchor) (w) (s) (hw : (tiling (lapIter i σ₀)).CurveConnected p₀ ⟨w, s⟩) :
  ¬ GammaCells σ₀ i w ∧ ¬ GammaCells σ₀ (i + 1) w ∧ ¬ AttachedCells σ₀ (i + 1) w ∧ (W σ₀ T_i).visited w = true
```

The corollary is derived from `trace_closed_certifies'` (coverage) and `probe_eq_none_iff` through the realisation of the erased record and the visitedness promise; nothing is assumed in a well-formedness hypothesis. Closure says nothing about D (outside scope) and, before §4, nothing about E.

## 2. The anchor E (`TurmiteLean/Parity/DecisionAnchor.lean`)

Sources: M7 v4 §3 Lemma P2(E) ("K then contains both arcs of the cell, b and the role arc … the 𝒯_i curve through the role arc, which is K itself, has that parity (Lemma P1(c), Lemma P0); mere incidence of K with a decision cell, through one arc, is not an anchor; the decision bit is then p′ = 0, resp. π′ = 1 + 1 = 0") and §4 ("(E) w is the decision cell itself, entered through its role arc").

The role-arc labels are extracted from the existing formula proofs as theorems: `Certificate.node7_role_label : … C.τ ⟨y, a⟩ = 0` (the companion label at T_{i+2}, P1 through the untouched cell) and `Certificate.node11_role_label : … C.τ ⟨z, f⟩ = 1` (the fossil label at T_{i+3}, P1); on actual history `node7_role_history : historyParity σ₀ hb i ⟨y, a⟩ = 0` and `node11_role_history : … ⟨z, f⟩ = 1` (through `node7_role_arc`, `node11_extract`, `oddCertificate_τ`). The anchor, by constancy along the curve (`historyParity_connected`):

```
theorem node7_E_history (σ₀ hb i hi y) (h : Node7Domain σ₀ i y) (a) (ha : OnGamma (lapIter (i+3) σ₀) ⟨y, a⟩) (b)
  (hab : (tiling (lapIter i σ₀)).CurveConnected ⟨y, b⟩ ⟨y, a⟩) : historyParity σ₀ hb i ⟨y, b⟩ = 0
theorem node11_E_history (… z) (h : Node11Domain σ₀ i z) (f) (hf : AttachedArcs σ₀ (i+3) ⟨z, f⟩) (b) (hfb : … ⟨z, b⟩ ⟨z, f⟩) : historyParity σ₀ hb i ⟨z, b⟩ = 1
theorem node7_E (… hb1 hb2 hab) : parity (lapIter (i + 3) σ₀ y) = 0 ∧ ¬ ExchangeSet σ₀ (i + 3) y
theorem node11_E (… hb1 hb2 hfb) : parity (lapIter (i + 2) σ₀ z) = 0
```

The hypothesis is that BOTH arcs lie on one T_i component (`CurveConnected ⟨y, b⟩ ⟨y, a⟩`); incidence of the component with the cell through one arc proves nothing. Neither the role label nor the bit is assumed.

**Public decision context and validity.** `NodeKind := node7 | node11`; `NodeKind.bitOf : node7 v = v, node11 v = 1 + v`; `NodeKind.eValue : node7 = 0, node11 = 1`; `structure DecisionContext := (kind : NodeKind) (cell : Cell) (other : Side)` with `ctx.start := ⟨ctx.cell, ctx.other⟩` — the tag, the decision cell and a side of its other arc, nothing else. Semantic validity is separate: `ValidContext σ₀ i ctx := ctx.Domain σ₀ i ∧ ∃ r, ctx.RoleSide σ₀ i r ∧ ctx.OtherArc σ₀ i r` (the decision-domain membership; a role side r — on Γ_{i+3} at node 7, on a lap-(i+3) fossil at node 11 — off whose arc the named other side lies: exactly the premises of `node7_history`/`node11_history`). `decisionParity σ₀ i ctx` is p′ (the T_{i+3} parity) or π′ (the T_{i+2} parity); `ValidContext.decisionParity_eq : decisionParity σ₀ i ctx = ctx.kind.bitOf (historyParity σ₀ hb i ctx.start)`; `ValidContext.E_history` and `ValidContext.E_bit : decisionParity σ₀ i ctx = 0` when a role arc lies on the curve of the start.

**E from public traversal data.** The local geometric fact `entry_other_arc (odd) (t) (b a s) (hab : a ≠ b) (ham : a ≠ t.mate b) (hs : entryB odd s = true) (hne : s ≠ arcEntry odd t b) : s = arcEntry odd t a` (a finite table); `normalise_eq_arcEntry`: under a correct rotor oracle the normalised start is the entry side of the start's arc in the actual tiling; and

```
theorem E_recognised (hR) (hb) (o) (ho) (ctx) (hv : ValidContext σ₀ i ctx) (e) (he : isEntry e = true) (hcell : e.cell = ctx.cell)
  (hne : e ≠ normalise R o ctx.start) (hconn : (tiling (lapIter i σ₀)).CurveConnected ctx.start e) :
  ∃ r, ctx.RoleSide σ₀ i r ∧ ctx.OtherArc σ₀ i r ∧ (tiling (lapIter i σ₀)).CurveConnected ctx.start ⟨ctx.cell, r⟩
```

— an entry-side directed state at the decision cell that differs from the normalised start is the entry side of the OTHER tile arc (the tile is the same at T_i and T_{i+3}, `ValidContext.tile_eq`), which is the role arc under validity. The test is `e.cell = ctx.cell ∧ e ≠ e₀`: public data, no oracle question, and distinct from the return to e₀ itself, which closes the traversal. The role-incidence premises stay explicit in `ValidContext`; this milestone does not compute them.

## 3. The contextual tracer (`TurmiteLean/Parity/TracingE.lean`)

`TraceOutcome`, `trace`, `traceQ` are untouched. New: `TraceOutcomeE := foundCoreAnchor w k v | foundDecisionAnchor e v | closedWithoutAnchor | exhausted e steps` (E has its own constructor; `TraceOutcomeE.value` is `some v` for the two found outcomes and `none` otherwise — closure and exhaustion return no parity), and

```
noncomputable def traceFromE (R) (o) (ov) (ctx) (e₀) : Nat → LatticeHalfEdge → Nat → TraceOutcomeE
  | 0, e, steps => if e.cell = ctx.cell ∧ e ≠ e₀ then .foundDecisionAnchor e ctx.kind.eValue
      else match probe R ov e.cell e.side with | some v => .foundCoreAnchor e.cell e.side v | none => .exhausted e steps
  | fuel + 1, e, steps => if e.cell = ctx.cell ∧ e ≠ e₀ then .foundDecisionAnchor e ctx.kind.eValue
      else match probe R ov e.cell e.side with
        | some v => .foundCoreAnchor e.cell e.side v
        | none => if traceStep R o e = e₀ then .closedWithoutAnchor else traceFromE R o ov ctx e₀ fuel (traceStep R o e) (steps + 1)
noncomputable def traceE (R) (o) (ov) (ctx : DecisionContext) (fuel : Nat) : TraceOutcomeE :=
  traceFromE R o ov ctx (normalise R o ctx.start) fuel (normalise R o ctx.start) 0
```

**Order.** Normalisation first (one rotor lookup at the starting cell when the named side is an exit side — before the initial probe; no question when it is an entry side). Then at each directed state e: (1) the E test `e.cell = ctx.cell ∧ e ≠ e₀` (no question); (2) the core probe (B1–B3; C from the stored N on dom(N), from the visitedness oracle off it); (3) fuel exhausted → `exhausted e steps`; (4) advance; the advanced state equal to e₀ → `closedWithoutAnchor`, else continue. At the start e = e₀, so the E test does not fire and the starting cell is probed, including C; a later return to the starting cell through its other arc is a state ≠ e₀, not closed by (4), and caught by (1) at the next iteration. Correspondence is claimed for this policy only. Inputs: the refined record, the two restricted oracles, the public context and a public fuel; no σ₀, history, future state, label, period or supplied E value.

## 4. Operational guarantees (`TracingE.lean`, `TracingEQueries.lean`)

* Found-state and closure structure: `foundE_state` (an E outcome is a directed state at the decision cell, ≠ e₀, with the kind's E value), `foundCore_state`, `closedE_period` (a closed trace returned after m ≥ 1 advances, no E state and a negative probe at every state before the return).
* **Stability**: `traceFromE_stable`, `traceE_stable : fuel ≤ fuel' → (traceE … fuel).value = some v → (traceE … fuel').value = some v`, `traceE_closed_stable`.
* **Completeness**: `traceE_complete (… L : CurvePeriod (tiling (lapIter i σ₀)) (normalise R o ctx.start)) (hf : L.length ≤ fuel)` — E, a core anchor or closure; the existing component period is the sufficient budget (the normalisation and the probes cost no fuel; closure is detected on the L-th advance); `exists_sufficient_fuelE` (externally, from `exists_curvePeriod_at_return`).
* **Instrumented semantics**: `traceFromEQ`/`traceEQ` with `traceEQ_fst : (traceEQ …).1 = traceE …`; `traceFromEQ_E` records the empty transcript (E asks nothing); `traceEQ_lawful` (every rotor question outside M, every visitedness question outside dom(N)); `transcriptE_length_le : (traceEQ …).2.length ≤ 2 * (fuel + 1) + 1` (one visitedness and one rotor event per directed state — the final probed state and the closure step counted like any other — plus one rotor event for the normalisation; events, not distinct cells); `traceEQ_det`/`traceE_det` (agreement on the recorded questions only).

## 5. Actual-history soundness and completeness of recognition (proved)

* `traceE_foundCore_sound` and `traceE_foundE_sound` (the E state is an entry half-edge on the traced curve at the decision cell, ≠ e₀; `E_recognised` gives a role arc on the curve; `ValidContext.E_history`); `traceE_value_sound (hR) (hb) (hi) (o) (ho) (ov) (hov) (ctx) (hv : ValidContext σ₀ i ctx) (fuel) (v) : (traceE R o ov ctx fuel).value = some v → historyParity σ₀ hb i ctx.start = v` — every returned value is the actual crossing parity of the starting other arc.
* `E_core_consistent`: a recognised core anchor on the traced curve and a role arc on it give the same value (both equal the actual parity).
* `traceE_decision : (traceE …).value = some v → decisionParity σ₀ i ctx = ctx.kind.bitOf v` — p′ = v at node (7′), π′ = 1 + v at node (11′).
* `traceE_resolves (… hv) (r) (hor : ctx.OtherArc σ₀ i r) (hab : CurveConnected ctx.start ⟨ctx.cell, r⟩) (L) (hf : L.length ≤ fuel) : ∃ v, (traceE …).value = some v` — if both decision-cell arcs lie on the traced component, a trace funded by the period returns a value through E or an earlier sound core anchor; it cannot close (the role entry state is on the curve, reached within one period by coverage, distinct from e₀ by `role_entry_ne_start`, and the closure invariant excludes it).
* Closure certificates: `traceE_closed_certifies` (no core anchor recognised at any half-edge of the curve), `traceE_closed_semantic` (every cell off cells(Γ_i), cells(Γ_{i+1}), cells(Φ_i) and visited at T_i, from `probe_none_semantic`), `traceE_closed_no_E` (for every role side off whose arc the start lies, the role arc is NOT on the traced curve, through stability and `traceE_resolves`). The result is not called anchor-free or residual: the axis anchor (D) is outside scope.

## 6. Information dependencies

The E test reads the current directed state, the context's cell and the initial state e₀. The probe reads the erased record at the current cell (G0, G1, fos at the named arc; F0, F1; π(w); N(w) on dom(N)) and the visitedness oracle off dom(N). The step reads the lookup at the current cell (K1 on M; the rotor oracle off M). Normalisation reads the lookup at the starting cell. The E value is the kind tag's constant. Nothing else enters.

## 7. Manuscript correspondence

| manuscript (M7 v4) | Lean |
|---|---|
| Lemma P2(E): both arcs on K ⇒ τ_i(K) = 0 (node 7′), 1 (node 11′) | `node7_E_history`, `node11_E_history`, `ValidContext.E_history` |
| the decision bit p′ = 0, π′ = 1 + 1 = 0 | `node7_E`, `node11_E`, `ValidContext.E_bit` |
| §4: "(E) w is the decision cell itself, entered through its role arc" | the E test `e.cell = ctx.cell ∧ e ≠ e₀` with `E_recognised` |
| the trace stops at its first anchor or on closing | `traceE_complete`, `foundE_state`, `foundCore_state`, `closedE_period` |
| the closure certificate (core + E) | `traceE_closed_certifies`, `traceE_closed_semantic`, `traceE_closed_no_E` |

## 8. Classical decisions; model versus implementation

The E test is decidable (cell and half-edge equality); the probe's branch tests and the lookups' domain tests are the record's propositions decided classically; `tileFrom` chooses a registered corner classically. The contextual tracer is a total noncomputable function — the proved operational model — not an extracted executable implementation; no running time beyond the event bound of §4 is claimed.

## 9. Verification evidence (`docs/decision_anchor_evidence/`)

`EVIDENCE=docs/decision_anchor_evidence sh scripts/verify_parity.sh` ([verify_parity_output.txt](decision_anchor_evidence/verify_parity_output.txt)): PASS — the root build, the Parity root (twenty-seven modules), each module compiled with `lake env lean`, the statement probe ([theorem_statements.txt](decision_anchor_evidence/theorem_statements.txt), 701 named declarations), the kernel dependency audit over 1274 constants with dependencies only within {propext, Classical.choice, Quot.sound} ([kernel_axiom_audit.txt](decision_anchor_evidence/kernel_axiom_audit.txt)), no placeholder token in the 29 Lean sources, and `verify_preserved_milestones.py` ("Preserved all 548 baseline named signatures and 1198 kernel dependency records"). The repository's full `scripts/verify.sh` was run on a scratch copy of the tree: PASS ([existing_verify_sh_output.txt](decision_anchor_evidence/existing_verify_sh_output.txt)), the regenerated root statement files byte-identical to the repository's. The nine earlier evidence archives are byte-identical to the baseline (`git diff --stat HEAD` over them is empty); the only changes to existing files are the docstring of §1, the four new imports in `All.lean`, the regenerated `TheoremStatements.lean` and the verifier.

The verifier now also protects `docs/curve_tracing_evidence`; the refusals were retested on a scratch replica with a build shim ([refusal_rehearsal_log.txt](decision_anchor_evidence/refusal_rehearsal_log.txt)): the new archive plain, with a trailing slash, as a dot path, as an absolute path, through a symlink alias, a descendant through the symlink, an archive descendant, five earlier archives, an existing non-archive directory, an existing file, a path outside docs/ and docs/ itself — seventeen refusals with status 2, no build invoked, the replica unchanged.

## 10. Remaining gaps

* One curve, E and the core anchors: the axis anchor (D), reflection, curve caches, residual-bit scheduling, the twin theorem and the complete M6/M7 transducer are deferred; a closed trace certifies the absence of B1–B3, C and E only.
* The validity of a decision context (the decision-domain membership and the role-incidence premises) is a stated hypothesis; this milestone does not establish that the M6 schedule computes it.
* The sufficient fuel is given by the period of the actual component, external to the tracer; the event bound counts query events, not distinct cells; the tracer is a proved model, not an extracted implementation.
* Nothing is inferred about parity elimination, closure or necessity on R.
