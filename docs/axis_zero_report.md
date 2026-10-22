# The general axis-zero theorem: every non-origin frozen curve meeting the mirror line has crossing parity zero — correspondence report

Status: **COMPLETE within its bounded scope** (written 2026-10-22 19:01 BST). A component-level incidence predicate for the mirror line, history- and parity-free and independent of the representative; the physical-edge entry representative, distinct from the other endpoint of a local arc; the finite-curve crossing lemma — for an arbitrary configuration and a finite directed period with an entry base, a component meeting the line contains a northward axis crossing `axisHalfEdge k` with k even, by a discrete finite-period argument (coverage, the side-of-line invariant and a discrete intermediate-value induction), with no northward witness, alternation certificate or planar theorem assumed; exclusion of column zero on a non-origin component; the geometric bridge (a finite non-origin component meeting the line contains `axisHalfEdge k` for some even k ≠ 0); the general axis-zero theorem on actual history at every return, odd or even, i = 0 included, with the origin exception explicit; the blank-start corollary; and semantic anchor-D corollaries for arcs, components and recorded trace paths, with the decision form through the receiving context's `NodeKind.bitOf`. No replacement label or certificate is introduced, zero is never inferred from mirror equality, and no tracer, cache, request, schedule or vector interface is changed. No empirical execution occurred. Every proof is kernel-checked (§8).

Branch `lean/axis-zero-2026-10-22` from the reviewed baseline `1a3655c0a0e7ebf5ffd70b435353918fe014e02b`. The instruction is recorded verbatim in [axis_zero_instruction_verbatim.md](axis_zero_instruction_verbatim.md). `vant-hunts` and `Turmites` were read only; pre-existing untracked material is untouched; no earlier commit was amended; nothing was pushed. No existing definition or theorem statement was changed (the only edit to an existing module is the two new imports in `All.lean`).

## 1. Sources and what is formalised

THEOREM-ADDENDUM-3-DRAFT.md §3.1 — Step 1 (every point of a frozen curve on ℓ is an axis midpoint, crossed transversally), Step 3 (a curve meeting ℓ has a northward crossing, at an even column by Step 2) and Step 4 (that column is not 0, since m₀ lies on Γ_i and distinct curves are disjoint) — together with the completed Steps 2, 5, 6 and the exclusion lemma of [axis_exclusion_report.md](axis_exclusion_report.md). **Formalised here**: Steps 1, 3 and 4 in the discrete model (§§2–3), the general theorem (§4) and the semantic anchor-D corollaries (§5). The theorem is the manuscript's Theorem 3.1 on the actual history of a block-aligned reflection-invariant start.

## 2. Axis incidence and representatives (`TurmiteLean/Parity/AxisIncidence.lean`)

```
def MeetsLine (T : Configuration) (p : LatticeHalfEdge) : Prop := ∃ q, T.CurveConnected p q ∧ OnMirrorLine q
theorem meetsLine_iff_of_connected (T) {p p'} (h : T.CurveConnected p p') : MeetsLine T p ↔ MeetsLine T p'
theorem meetsLine_of_onLine (T) (p) (h : OnMirrorLine p) : MeetsLine T p;   meetsLine_of_mem;   origin_meetsLine (σ) : MeetsLine (tiling σ) axisEdge
def physEntry (p) : LatticeHalfEdge := if isEntry p = true then p else cross p            -- the PHYSICAL-EDGE entry representative
theorem physEntry_of_entry / physEntry_of_exit / isEntry_physEntry / connected_physEntry (T) (p) : T.CurveConnected p (physEntry p)
theorem midpoint_physEntry (p) : midpoint (physEntry p) = midpoint p;   onMirrorLine_physEntry
theorem physEntry_axisHalfEdge (k) : physEntry (axisHalfEdge k) = axisEntry k;   physEntry_cross_axisHalfEdge (k) : physEntry (cross (axisHalfEdge k)) = axisEntry k
```

**Correspondence.** `MeetsLine T p` is the manuscript's "the frozen curve K meets ℓ" in the discrete tiling model: a half-edge q on the component with its midpoint on the line is an arc of the curve ENDING on ℓ — the arcs of a frozen curve are the local tile arcs of its cells, whose endpoints are the midpoints of the cells' edges, and ℓ meets a closed cell only along its north or south edge (Step 1). Merely lying in a cell of row −1 or 0 is insufficient: an arc of such a cell joining its other two edges has no endpoint on ℓ, and `OnMirrorLine` holds for none of its half-edges. The predicate mentions no history and no parity and depends only on the component. The four notions stay apart — a half-edge representative, its physical edge (the `cross`-pair), its local arc (the `internal`-pair) and its entry representative — and when an axis half-edge is normalised its physical-edge entry representative is used (`physEntry`: p or `cross p`, the other representative of the SAME physical edge, which for an axis half-edge is `axisEntry k`), never the other endpoint of its local arc.

## 3. The finite-curve crossing lemma, column zero, and the bridge

```
theorem above_before_south_landing (T) (p) (k) (h : T.curveGraph.Q p = cross (axisHalfEdge k)) : AboveLine p
theorem exists_northward_landing (T) (e₀) (a d : Nat) (hb : ¬ AboveLine (power a e₀)) (ha : AboveLine (power (a + d) e₀)) :
    ∃ j, a ≤ j ∧ j + 1 ≤ a + d ∧ ¬ AboveLine (power j e₀) ∧ AboveLine (power (j + 1) e₀)
theorem northward_landing_axis (T) (e₀) (he : isEntry e₀ = true) (j) (hb : ¬ AboveLine (power j e₀)) (ha : AboveLine (power (j+1) e₀)) :
    ∃ k, k % 2 = 0 ∧ power (j + 1) e₀ = axisHalfEdge k
theorem meetsLine_northward (T) (e₀) (he : isEntry e₀ = true) (L : CurvePeriod T e₀) (hmeet : MeetsLine T e₀) :
    ∃ k, k % 2 = 0 ∧ ∃ n, n ≤ L.length ∧ T.curveGraph.power n e₀ = axisHalfEdge k
theorem meetsLine_northward_connected … : ∃ k, k % 2 = 0 ∧ T.CurveConnected e₀ (axisHalfEdge k)
theorem axis_witness_nonzero (σ) (p) (hp : ¬ OnGamma σ p) (k) (h : (tiling σ).CurveConnected p (axisHalfEdge k)) : k ≠ 0
theorem nonorigin_bridge (σ) (p) (hp : ¬ OnGamma σ p) (L : CurvePeriod (tiling σ) (physEntry p)) (hmeet : MeetsLine (tiling σ) p) :
    ∃ k, k % 2 = 0 ∧ k ≠ 0 ∧ (tiling σ).CurveConnected p (axisHalfEdge k)
```

**The finite-period proof** (an arbitrary configuration, a finite directed period with an entry base, no symmetry). The on-line half-edge q on the component has an axis column k₀ (`onMirrorLine_iff`); its physical-edge entry representative `axisEntry k₀` is on the component — this handles a supplied exit representative — hence is an itinerary element `power n e₀` within one period (`CurvePeriod.entry_iff`, coverage). If k₀ is even, `axisEntry k₀ = axisHalfEdge k₀` is the witness. If k₀ is odd, the element is the partner of an axis edge, a landing in row −1 from a cell in row 0 (`above_before_south_landing`, from `aboveLine_step`): a southward crossing at some index m ∈ [1, L] — index L standing in for index 0 through the period. A finite closed traversal returns to its starting side: if the base is above the line the walk is below at m and above at L (= the base), if below it is below at 0 and above at m − 1; in either case a step from below to above occurs (`exists_northward_landing`, a discrete intermediate-value induction on the interval length), and `step_northward` identifies its landing half-edge as the south half-edge of a row-0 cell, `axisHalfEdge k`, with k even because an itinerary element of an entry-based period is an entry half-edge (`power_entry`, `isEntry_axisHalfEdge_iff`). No northward witness, alternation certificate, planar or Jordan-curve theorem, and no exactly-two-crossings statement for an arbitrary component is used; only a northward crossing is needed, and only that is proved.

**Column zero.** On a component not containing the axis edge the witness column is not 0 (`axisHalfEdge 0 = axisEdge`; a connection to it is the origin-curve membership `OnGamma`). **The bridge** combines the two: a finite non-origin component meeting the line contains `axisHalfEdge k` for some even k ≠ 0 — a static geometric statement about a tiling with a period witness, distinct from the actual-history theorem below.

## 4. The general axis-zero theorem (`TurmiteLean/Parity/AxisZero.lean`)

```
theorem axis_zero (σ₀) (hb : BlockAligned σ₀) (hρ : ReflInvariant σ₀) (i : Nat) (p) (hp : ¬ OnGamma (lapIter i σ₀) p)
    (hmeet : MeetsLine (tiling (lapIter i σ₀)) p) : historyParity σ₀ hb i p = 0
theorem axis_zero_physEntry … : historyParity σ₀ hb i (physEntry p) = 0
theorem origin_label (σ₀) (hb) (i) : historyParity σ₀ hb i axisEdge = natParity i
theorem origin_label_odd (σ₀) (hb) (i) (hi : i % 2 = 1) : historyParity σ₀ hb i axisEdge = 1;   origin_meetsLine_at_return
theorem historyParity_zero_at_start (σ₀) (hb) (p) : historyParity σ₀ hb 0 p = 0
theorem blank_axis_zero (i) (p) (hp : ¬ OnGamma (lapIter i blank) p) (hmeet) : historyParity blank blank_blockAligned i p = 0
```

At the return T_i of a block-aligned reflection-invariant start, the component of any half-edge is finite — `exists_curvePeriod_at_return` gives a directed period for the physical-edge entry representative of p, from the finite-support chain at every return (finiteness of the origin component alone would not suffice) — the bridge supplies an even-column axis edge k ≠ 0 on p's component, and `axis_curve_parity_zero` — the zero actual counter on that excluded edge followed by curve-label constancy — gives `historyParity σ₀ hb i p = 0`. No replacement parity label and no certificate carrying the value is introduced. **Returns covered**: every i, odd or even; the proof includes i = 0 naturally (`historyParity_zero_at_start` records that every counter is zero there). **The origin exception is explicit**: the origin component meets the line, its label is i mod 2, hence 1 at an odd return, so the hypothesis `¬ OnGamma` is necessary. The blank-start corollary instantiates σ₀ = 0.

## 5. Semantic anchor D

```
theorem anchorD_arc (σ₀) (hb) (hρ) (i) (x : Cell) (s : Side) (hp : ¬ OnGamma (lapIter i σ₀) ⟨x, s⟩)
    (hline : OnMirrorLine ⟨x, s⟩ ∨ OnMirrorLine ⟨x, (tiling (lapIter i σ₀) x).mate s⟩) : historyParity σ₀ hb i ⟨x, s⟩ = 0
theorem anchorD_component (σ₀) (hb) (hρ) (i) {p q} (hp : ¬ OnGamma (lapIter i σ₀) p) (hq : CurveConnected p q) (hl : OnMirrorLine q) : historyParity σ₀ hb i p = 0
theorem anchorD_trace (hR : RealisesArcs R σ₀ i) (hb) (hρ) (o) (ho) (ov) (ctx) (hv : ValidContext σ₀ i ctx) (c) (fuel) (k) (hk : k ∈ (traceC R o ov ctx c fuel).path)
    (hline : OnMirrorLine k ∨ OnMirrorLine ((tiling (lapIter i σ₀)).internal k)) : historyParity σ₀ hb i ctx.start = 0
theorem anchorD_trace_decision (hR) (hb) (hi : i % 2 = 1) (hρ) (o) (ho) (ov) (ctx) (hv) (c) (fuel) (k) (hk) (hline) : decisionParity σ₀ i ctx = ctx.kind.bitOf 0
theorem blank_anchorD_arc …
```

An arc of a non-origin component with either endpoint on the mirror line has label 0 (either half-edge of the local arc at x is on the component, through the tile pairing). On a recorded trace path, a recorded key — or the other endpoint of its local arc — on the line gives label 0 for the context's starting other arc: the key is on the start's curve by `traceC_path_on_curve`, and the start is off the origin component by the context's `start_off_gamma`. The decision form converts the label through the receiving context's `NodeKind.bitOf` under the existing validity and odd-return premises; the curve label τ stays distinct from the decision bit. These are soundness statements only — anchor D's operational integration (recognising the line from traversal data inside the tracer, caching it) is deferred, and every tracer, cache, request, schedule and vector interface is unchanged.

## 6. Proved versus deferred

* **Proved**: the general axis-zero theorem on actual history (§4) and its semantic anchor-D corollaries (§5), on the geometric bridge of §3.
* **Deferred**: operational anchor-D integration, operational mirror caching, compressed vector inputs, the unit-loop classification (Corollary 3.2.2), the full reflection/axis classification of arbitrary components (Corollary 3.2.3: a curve meets ℓ iff it is ς-invariant, with exactly two crossings), automatic context production, automatic budget selection and the complete M6/M7 transducer. Zero is never inferred from mirror equality alone; nothing is extended to arbitrary class-𝒜 certificates or nonsymmetric starts; nothing is inferred about parity elimination, necessity, state closure, a scaling law or any asymptotic conclusion on R.

## 7. Classical decisions; model versus implementation

`physEntry` tests entry status (a computable Boolean); `MeetsLine` is an existential over the component, used only in semantic statements. The crossing lemma is finite case analysis and a bounded induction over the period. These are proved properties of the existing model, not executable code.

## 8. Verification evidence (`docs/axis_zero_evidence/`)

`docs/axis_exclusion_evidence` was added to the verifier's protected archives, and the refusals rehearsed, BEFORE any verification write. `EVIDENCE=docs/axis_zero_evidence sh scripts/verify_parity.sh` ([verify_parity_output.txt](axis_zero_evidence/verify_parity_output.txt)): PASS on its first and only run into a destination that did not exist — the root build, the Parity root, each of the forty-eight modules compiled with `lake env lean`, the statement probe ([theorem_statements.txt](axis_zero_evidence/theorem_statements.txt), 1226 named declarations, 33 added by this milestone), the kernel dependency audit over 2425 constants with dependencies only within {propext, Classical.choice, Quot.sound} ([kernel_axiom_audit.txt](axis_zero_evidence/kernel_axiom_audit.txt)), no placeholder token in the 50 Lean sources, and `verify_preserved_milestones.py` ("Preserved all 548 baseline named signatures and 1198 kernel dependency records"). The repository's full `scripts/verify.sh` was run on a scratch copy of the tree: PASS ([existing_verify_sh_output.txt](axis_zero_evidence/existing_verify_sh_output.txt); its root audit covers 1552 declarations), the regenerated root statement files byte-identical to the repository's. The sixteen existing evidence archives are byte-identical to the baseline (`git diff --stat HEAD` over them is empty); the only changes to existing files are the two new imports in `All.lean`, the regenerated `TheoremStatements.lean` and the verifier (its header, the protected list gaining `docs/axis_exclusion_evidence`, the two new modules in the compile loop). Toolchain: Lean 4.34.1, Lake 5.0.0 ([toolchain.txt](axis_zero_evidence/toolchain.txt)).

Refusal rehearsal on a scratch replica with a build shim ([refusal_rehearsal_log.txt](axis_zero_evidence/refusal_rehearsal_log.txt)): a missing destination, the newly protected archive plain, with a trailing slash, as a dot path, as an absolute path, through a symlink alias, a descendant through the symlink, an archive descendant, twelve earlier archives, an existing non-archive directory, an existing file, a path outside docs/ and docs/ itself — twenty-four refusals with status 2, no build invoked, the replica's checksum unchanged.

## 9. Remaining gaps

* The deferred items of §6, in particular anchor D's operational integration and the classification corollaries 3.2.2–3.2.3.
* The theorem concerns block-aligned, reflection-invariant starts and the actual execution's returns; the bridge needs a finite component (a period witness), supplied at returns by the finite-support chain.
