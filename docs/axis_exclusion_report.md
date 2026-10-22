# Axis exclusion: every lap crosses the mirror line northward only through the distinguished axis edge — correspondence report

Status: **COMPLETE within its bounded scope** (written 2026-10-22 18:42 BST). The axis-edge conventions (e_k as the south half-edge of (k, 0), its cross-partner, the mirror line as midpoint second coordinate −1, the correspondence between an axis midpoint, its two representatives and the fixed points of the entry-preserving reflection, the one-way direction rule from checkerboard entry status); for a reflection-invariant symbol field with a finite lap witness, the finite origin itinerary crosses the mirror line exactly twice within one period — at index 0 and at L/2 — with L even, the first crossing northward and the second southward in an odd column, the first half above the line and the second below, the two crossing edges distinct physical edges, the closing occurrence not a third crossing; the exclusion lemma (a nonzero even-column axis edge is on neither representative of the origin component), applied at every stage of a block-aligned reflection-invariant start; and the transfer to the actual history — the natural-number crossing count of every nonzero even-column axis edge is zero at every return and at every time, no move ever crosses one, their crossing parity is zero, and curve-label constancy carries zero to any current curve containing one, with blank-start corollaries. The proof is discrete: fixed points, injectivity within a period, neighbour steps and a side-of-line invariant; no planar or Jordan-curve assumption, no exactly-two-crossings assumption and no geometric certificate is introduced, and zero parity is never assumed or inferred from mirror equality. No empirical execution occurred. Every proof is kernel-checked (§8).

Branch `lean/axis-exclusion-2026-10-22` from the reviewed baseline `beef8b17702e574fa46dd068906a6d8cc12a3993`. The instruction is recorded verbatim in [axis_exclusion_instruction_verbatim.md](axis_exclusion_instruction_verbatim.md). `vant-hunts` and `Turmites` were read only; pre-existing untracked material is untouched; no earlier commit was amended; nothing was pushed. No existing definition or theorem statement was changed (the only edit to an existing module is the three new imports in `All.lean`).

## 1. Sources and what is formalised

THEOREM.md Step 9 (ς-invariance of Γ_i, orientation reversal, ς(m_j) = m_{−j}, exactly two crossings with L even, the two arcs above and below ℓ), THEOREM-ADDENDUM-3-DRAFT.md §3.1 — Step 2 (the direction of every crossing is fixed by the column: northward only at even columns, southward only at odd), Step 5 (each completed lap crosses ℓ exactly twice, northward only at m₀) and Step 6 (no lap crosses any even column other than 0) — and §3.5's axis family E_ℓ = {e_p : p even, p ≠ 0} with its exclusion lemma, and the completed reports through [reflection_symmetry_report.md](reflection_symmetry_report.md).

**Formalised here**: Steps 2, 5 and 6 and the exclusion lemma, in the discrete model, with Step 9's two-crossings statement PROVED rather than assumed (§3); the transfer of the exclusion to the actual counters (§5). **Not formalised** (§7): Theorem 3.1 itself — its remaining bridge is that a non-origin frozen curve meeting ℓ contains a nonzero even-column axis edge (Steps 1, 3, 4) — and its corollaries.

## 2. Axis-edge conventions (`TurmiteLean/Parity/AxisEdges.lean`)

```
def axisHalfEdge (k : Int) : LatticeHalfEdge := ⟨(k, 0), .south⟩                -- e_k
theorem axisHalfEdge_zero : axisHalfEdge 0 = axisEdge
theorem cross_axisHalfEdge (k) : cross (axisHalfEdge k) = ⟨(k, -1), .north⟩       -- the same physical edge
def OnMirrorLine (p) : Prop := (midpoint p).2 = -1                                  -- the mirror line in doubled coordinates
theorem midpoint_axisHalfEdge (k) : midpoint (axisHalfEdge k) = (2 * k, -1);   midpoint_cross_axisHalfEdge
theorem onMirrorLine_iff (p) : OnMirrorLine p ↔ ∃ k, p = axisHalfEdge k ∨ p = cross (axisHalfEdge k)
theorem reflectEntry_fixed_iff (p) : reflectEntry p = p ↔ OnMirrorLine p
theorem isEntry_axisHalfEdge_iff (k) : isEntry (axisHalfEdge k) = true ↔ k % 2 = 0            -- even columns: northward into row 0
theorem isEntry_cross_axisHalfEdge_iff (k) : isEntry (cross (axisHalfEdge k)) = true ↔ k % 2 = 1  -- odd columns: southward into row −1
noncomputable def axisEntry (k) : LatticeHalfEdge := if k % 2 = 0 then axisHalfEdge k else cross (axisHalfEdge k)
theorem axisEntry_even / axisEntry_odd / isEntry_axisEntry / midpoint_axisEntry
theorem itinerary_ne_exit (σ) (n) (p) (hp : isEntry p = false) : itinerary σ n ≠ p
theorem onGamma_axisHalfEdge_cross_iff (σ) (k) : OnGamma σ (cross (axisHalfEdge k)) ↔ OnGamma σ (axisHalfEdge k)
def AboveLine (p) : Prop := 0 ≤ p.cell.2
theorem aboveLine_step (T : Configuration) (p) : AboveLine (T.curveGraph.Q p) ↔ (AboveLine p ↔ ¬ OnMirrorLine (T.curveGraph.Q p))
theorem step_southward (T) (p) (ha : AboveLine p) (hn : ¬ AboveLine (Q p)) : (Q p).cell.1 = p.cell.1 ∧ (Q p).cell.2 = -1 ∧ (Q p).side = .north ∧ p.cell.2 = 0
theorem step_northward (T) (p) (ha : ¬ AboveLine p) (hn : AboveLine (Q p)) : (Q p).cell.1 = p.cell.1 ∧ (Q p).cell.2 = 0 ∧ (Q p).side = .south ∧ p.cell.2 = -1
```

**Representatives.** e_k is the south half-edge of (k, 0); its partner, the north half-edge of (k, −1), represents the same physical edge; e_0 is the axis edge. The half-edges with midpoint on the mirror line are exactly the axis half-edges and their partners, and these are exactly the fixed points of the entry-preserving reflection — the correspondence between an axis midpoint, its two representatives and the reflection's fixed points. **The one-way rule** follows from checkerboard entry status: e_k is an entry half-edge iff k is even (the walker enters (k, 0) through its south side: a northward crossing into row 0), its partner iff k is odd (entering (k, −1) through its north side: southward into row −1); `axisEntry k` is the appropriate entry representative. **Physical-edge absence is kept distinct from an impossible direction**: membership of the origin curve is a property of the physical edge (both representatives or neither, `onGamma_axisHalfEdge_cross_iff`), while an exit representative is never an itinerary element at all (`itinerary_ne_exit`) — for even k the partner of e_k is excluded from the itinerary by direction alone, whereas the absence of e_k from Γ is the exclusion lemma (§4).

**The side of the line.** One frozen step changes the side (row ≥ 0 versus row ≤ −1) exactly when it lands on the mirror line, for ANY configuration, from the neighbour steps alone (`aboveLine_step`); a southward crossing lands on the partner of an axis edge in row −1 from a cell in row 0 (`step_southward`), a northward one on an axis edge in row 0 from row −1 (`step_northward`).

## 3. The two crossings and their directions (`TurmiteLean/Parity/AxisCrossings.lean`)

Everything in this module needs only `hρ : ReflInvariant σ` and a lap witness `lap : Lap σ` (the minimal positive period of the frozen itinerary of the axis edge). No actual-history hypothesis enters.

```
theorem itinerary_fixed_iff (hρ) (lap) (n) (hn : n < lap.length) : reflectEntry (itinerary σ n) = itinerary σ n ↔ (n = 0 ∨ 2 * n = lap.length)
theorem itinerary_onMirrorLine_iff (hρ) (lap) (n) (hn) : OnMirrorLine (itinerary σ n) ↔ (n = 0 ∨ 2 * n = lap.length)
theorem aboveLine_itinerary_succ (σ) (n) : AboveLine (itinerary σ (n+1)) ↔ (AboveLine (itinerary σ n) ↔ ¬ OnMirrorLine (itinerary σ (n+1)))
theorem aboveLine_const (σ) (a) (d) (h : ∀ j, a < j → j ≤ a + d → ¬ OnMirrorLine (itinerary σ j)) : AboveLine (itinerary σ (a + d)) ↔ AboveLine (itinerary σ a)
theorem lap_even (hρ) (lap) : lap.length % 2 = 0;   lap_half : ∃ h, lap.length = 2 * h ∧ 0 < h
theorem aboveLine_first_half (hρ) (lap) (n) (hn : 2 * n < lap.length) : AboveLine (itinerary σ n)                      -- rows ≥ 0
theorem belowLine_second_half (hρ) (lap) (m) (hL : lap.length = 2 * (m + 1)) (n) (h1 : m + 1 ≤ n) (hn : n < lap.length) : ¬ AboveLine (itinerary σ n)   -- rows ≤ −1
theorem first_crossing (σ) : itinerary σ 0 = axisHalfEdge 0 ∧ (itinerary σ 0).cell.2 = 0 ∧ (itinerary σ 0).side = .south        -- northward
theorem second_crossing (hρ) (lap) (m) (hL) : (itinerary σ (m+1)).cell.1 = (itinerary σ m).cell.1 ∧ (itinerary σ (m+1)).cell.2 = -1 ∧ (itinerary σ (m+1)).side = .north ∧ (itinerary σ m).cell.2 = 0   -- southward
theorem second_crossing_eq (hρ) (lap) (m) (hL) : itinerary σ (m+1) = cross (axisHalfEdge (itinerary σ (m+1)).cell.1)
theorem second_crossing_odd (hρ) (lap) (m) (hL) : (itinerary σ (m+1)).cell.1 % 2 = 1
theorem crossing_edges_distinct (hρ) (lap) (m) (hL) : (itinerary σ (m+1)).cell.1 ≠ 0
theorem closing_occurrence (lap) : itinerary σ lap.length = itinerary σ 0
```

**The finite-orbit proof.** By `reflectEntry_itinerary` (ς(mₙ) = m_{L−n}) and the injectivity of the itinerary within a period, mₙ (0 ≤ n < L) is fixed by the entry-preserving reflection iff n = 0 or 2n = L; by `reflectEntry_fixed_iff` these are exactly the on-line indices. **The discrete cut argument** replaces the planar one: the side of the line changes along the itinerary exactly at the on-line indices, so it is constant on any index interval free of them. The itinerary starts above the line (m₀ = e₀, row 0) and returns to it at m_L = e₀; if L were odd no index in (0, L) would be on the line, the side would be unchanged up to L − 1 and would flip at L — contradicting m_L = e₀. Hence **L is even**, the first half 0 ≤ n < L/2 lies above the line, the side flips at L/2 and the second half L/2 ≤ n < L lies below. The crossing at index 0 is northward (e₀ enters the origin cell through its south side); the crossing at L/2 goes from a row-0 cell to the north half-edge of a row-(−1) cell (`step_southward`), i.e. it is the partner of an axis edge, whose column is ODD because an itinerary element is an entry half-edge — hence a physical edge distinct from the axis edge. Nothing is inferred about the sign of that column. Index ranges are explicit: the on-line indices in [0, L) are 0 and L/2; the closing occurrence at L is the axis edge of index 0, not a third crossing; the two representatives of each crossing edge are one crossing.

## 4. The exclusion lemma

```
theorem axis_exclusion (hρ : ReflInvariant σ) (lap : Lap σ) (k : Int) (hk : k % 2 = 0) (hk0 : k ≠ 0) : ¬ OnGamma σ (axisHalfEdge k)
theorem axis_exclusion_cross (hρ) (lap) (k) (hk) (hk0) : ¬ OnGamma σ (cross (axisHalfEdge k))
theorem itinerary_ne_axis (hρ) (lap) (k) (hk) (hk0) (n) : itinerary σ n ≠ axisHalfEdge k ∧ itinerary σ n ≠ cross (axisHalfEdge k)
theorem stage_axis_exclusion (σ₀) (hb : BlockAligned σ₀) (hρ : ReflInvariant σ₀) (i) (k) (hk) (hk0) : ¬ OnGamma (lapIter i σ₀) (axisHalfEdge k)
theorem stage_axis_exclusion_cross …;   stage_lap_even (σ₀) (hb) (hρ) (i) : (stageLap σ₀ hb.finiteRotorSupport i).length % 2 = 0
```

A nonzero even-column axis edge is an entry half-edge on the line; if it lay on the origin curve it would be an itinerary element mₙ with n < L (`Lap.onGamma_entry_iff`, coverage), so n = 0 — but then its column would be 0 — or 2n = L — but m_{L/2} is a north half-edge and e_k a south one. Exclusion is derived from coverage and the crossing-direction results, not from any parity. At every stage of a block-aligned reflection-invariant start the stage field is reflection-invariant (`lapIter_reflect`) and has a lap witness (`stageLap`, from the finite-support chain), so the lemma applies at every stage; nothing is assumed independently at later stages.

## 5. The actual crossing history (`TurmiteLean/Parity/AxisHistory.lean`)

```
theorem countersIter_axis_zero (σ₀) (hb) (hρ) (k) (hk) (hk0) : ∀ i, countersIter i σ₀ zeroCounters (axisHalfEdge k) = 0
theorem return_axis_counter_zero (σ₀) (hb) (hρ) (i) (k) (hk) (hk0) : (W σ₀ (returnTime σ₀ hb.finiteRotorSupport i)).counters (axisHalfEdge k) = 0;   return_axis_counter_zero_cross
theorem axisEdge_count_returnTime (σ₀) (hb) (i) : (W σ₀ T_i).counters axisEdge = i                       -- the counting convention, recalled
theorem step_counters_mono (w) (p) : w.counters p ≤ (step w).counters p;   run_counters_mono;   W_counters_mono (σ₀) (p) (h : m ≤ n) : (W σ₀ m).counters p ≤ (W σ₀ n).counters p
theorem axis_never_counted (σ₀) (hb) (hρ) (n) (k) (hk) (hk0) : (W σ₀ n).counters (axisHalfEdge k) = 0;   axis_never_counted_cross
theorem axis_never_crossed (σ₀) (hb) (hρ) (n) (k) (hk) (hk0) : ¬ crossesAt (initial σ₀ emptyVisited zeroCounters) n (axisHalfEdge k)
theorem return_axis_parity_zero (σ₀) (hb) (hρ) (i) (k) (hk) (hk0) : historyParity σ₀ hb i (axisHalfEdge k) = 0;   return_axis_parity_zero_cross
theorem axis_curve_parity_zero (σ₀) (hb) (hρ) (i) (k) (hk) (hk0) {q} (h : (tiling (lapIter i σ₀)).CurveConnected (axisHalfEdge k) q) : historyParity σ₀ hb i q = 0
theorem blank_stage_axis_exclusion / blank_axis_never_counted / blank_axis_never_crossed / blank_return_axis_parity_zero / blank_axis_curve_parity_zero
```

The actual-history hypotheses enter here. The abstract counter update adds the Γ-indicator of the stage field, which vanishes on an excluded edge, so the iterated counters stay zero, and `W_returnTime_counters` identifies them with the actual counters of the moves at every return: these are the counters updated by the genuine step (`W_counters_eq_moves`), no replacement counter. Counters never decrease along the genuine step — proved from the step definition (`step_counters_mono`: a step adds 0 or 1) — and every time n lies below the return T_n ≥ n (`returnTime_ge`, the complete unbounded return sequence), so the count is zero at every time and no move ever crosses such an edge. The counting convention is the existing one: time zero contributes no crossing, and a completed lap's closing passage through the distinguished axis edge is counted once (`counters_axis_returnTime`, recalled); the excluded edges are never the axis edge. Their crossing parity is zero at every return, and curve-label constancy (`history_constant_on_curve`, every return) transfers zero to any current curve containing one of these excluded-history edges. Zero is never inferred from mirror equality.

## 6. Which results need what

* Only the lattice and a configuration: §2 entirely (`aboveLine_step`, `step_southward`, `step_northward` hold for any configuration; `itinerary_ne_exit` for any field).
* Reflection invariance and a finite lap witness: §3 and the exclusion lemma of §4 (`lap_even`, the halves, the crossing directions, `axis_exclusion`).
* The actual-history premises — a block-aligned, reflection-invariant σ₀ — enter in §4's stage version (through `lapIter_reflect` and `stageLap`) and in §5 (through `W_returnTime_counters`, `W_counters_eq_moves`, `returnTime_ge`); no oddness of the return is required anywhere.

## 7. The remaining bridge to the general axis-zero theorem

Not proved: that every non-origin frozen curve meeting the mirror line has parity zero (Theorem 3.1). Its remaining bridge is Steps 1, 3 and 4 of its proof — that such a curve contains the midpoint of a nonzero even-column axis edge: every point of a frozen curve on ℓ is an axis midpoint crossed transversally (Step 1, available here in the form of `onMirrorLine_iff` and `aboveLine_step`), a closed curve meeting ℓ crosses it an even number of times and hence has a northward crossing, which by the direction rule sits at an even column (Step 3), and that column is not 0 because distinct frozen curves are disjoint and m₀ lies on Γ_i (Step 4). Given such an edge, `axis_curve_parity_zero` already supplies the conclusion. Also deferred: anchor D's operational integration, operational mirror caching, compressed vector inputs, automatic context production, automatic budget selection and the complete M6/M7 transducer. Existing tracers, caches, requests, schedules and vector interfaces are unchanged. Nothing is extended to arbitrary class-𝒜 certificates or nonsymmetric starts, and nothing is inferred about parity elimination, necessity, state closure, a scaling law or any asymptotic conclusion on R.

## 8. Verification evidence (`docs/axis_exclusion_evidence/`)

`docs/reflection_symmetry_evidence` was added to the verifier's protected archives, and the refusals rehearsed, BEFORE any verification write. `EVIDENCE=docs/axis_exclusion_evidence sh scripts/verify_parity.sh` ([verify_parity_output.txt](axis_exclusion_evidence/verify_parity_output.txt)): PASS on its first and only run into a destination that did not exist — the root build, the Parity root, each of the forty-six modules compiled with `lake env lean`, the statement probe ([theorem_statements.txt](axis_exclusion_evidence/theorem_statements.txt), 1193 named declarations, 70 added by this milestone), the kernel dependency audit over 2377 constants with dependencies only within {propext, Classical.choice, Quot.sound} ([kernel_axiom_audit.txt](axis_exclusion_evidence/kernel_axiom_audit.txt)), no placeholder token in the 48 Lean sources, and `verify_preserved_milestones.py` ("Preserved all 548 baseline named signatures and 1198 kernel dependency records"). The repository's full `scripts/verify.sh` was run on a scratch copy of the tree: PASS ([existing_verify_sh_output.txt](axis_exclusion_evidence/existing_verify_sh_output.txt); its root audit covers 1552 declarations), the regenerated root statement files byte-identical to the repository's. The fifteen existing evidence archives are byte-identical to the baseline (`git diff --stat HEAD` over them is empty); the only changes to existing files are the three new imports in `All.lean` and the verifier (its header, the protected list gaining `docs/reflection_symmetry_evidence`, the three new modules in the compile loop). Toolchain: Lean 4.34.1, Lake 5.0.0 ([toolchain.txt](axis_exclusion_evidence/toolchain.txt)).

Refusal rehearsal on a scratch replica with a build shim ([refusal_rehearsal_log.txt](axis_exclusion_evidence/refusal_rehearsal_log.txt)): a missing destination, the newly protected archive plain, with a trailing slash, as a dot path, as an absolute path, through a symlink alias, a descendant through the symlink, an archive descendant, eleven earlier archives, an existing non-archive directory, an existing file, a path outside docs/ and docs/ itself — twenty-three refusals with status 2, no build invoked, the replica's checksum unchanged.

## 9. Remaining gaps

* The bridge of §7 (a non-origin curve meeting the line contains a nonzero even-column axis edge), hence Theorem 3.1 and its corollaries 3.2.1–3.2.3 and anchor D.
* The results concern reflection-invariant fields with a lap witness (geometry) and block-aligned reflection-invariant starts (history); the sign of the second crossing's column is not determined; no statement is made about odd columns other than that the second crossing lies in one.
