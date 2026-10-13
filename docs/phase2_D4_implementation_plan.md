# Phase II D4a — Proposed D4b implementation plan

2026-10-13 (work began 2026-10-12). **Planning document only. No D4b Lean work is authorised or begun.** This plan implements the [D4 mathematical specification](phase2_D4_mathematical_specification.md) after explicit mathematical approval, preserving the completed A–C2 and D0–D3 work.

## 1. Review gate and first target

**D4b must not begin until the user approves the D4a mathematical specification.** Approval should cover the fixed full-F interval carrier, the entry-end physical direction, and the distinct end/right and start/left factors. This document does not itself supply that approval.

Start with the smallest physical statement: toggling one cell interchanges its two entry successors. Prove the actual local matching identity from `Tile.mate` before constructing or factoring a global successor. Then transport the entry transposition through D1's invariant endpoint bijection and prove

$$\widehat Q_{\operatorname{toggle}(U,x)}=\widehat Q_U\circ\tau_x^{\rm end}.$$

The required companion statement is

$$\widehat Q_{\operatorname{toggle}(U,x)}\circ\widehat Q_U^{-1}
=\lambda_x^{\rm start},\qquad
\widehat Q_U^{-1}\circ\widehat Q_{\operatorname{toggle}(U,x)}=\tau_x^{\rm end}.$$

Do not define τ as this relative product and then assume its support. Define it by the two geometric entry ports of x, prove its support and bijectivity, and derive the formula from the physical pairing table. λ is independently the exit/start transport; its equality to the current conjugate is a theorem.

Initial scope: arbitrary T,F,h, a current U, and `x : {c : Cell // F.Contains c}`. The permutation algebra needs no `AgreeOutside` premise; the physical-curve interpretation requires `SequentialRepairing.AgreeOutside T U F`. No extra termination condition is a mathematical input. Use the existing Lean 4.34.1 toolchain, Lake and standard library only. No Mathlib need has been identified.

## 2. Proposed modules and proof order

The paths and names below are **proposals**, not files or declarations created during D4a. Use namespace `TurmiteLean.Phase2`. Preserve all approved sources rather than generalising them in place.

### D4b.1 — Local pairing and canonical switch labels

Proposed module: `TurmiteLean/Phase2/LocalSwitch.lean`.

Reuse `SequentialRepairing.localMatching U F` as the current R_U. The existing `Phase2.old_pairing_flip U F` already proves its colour reversal. Provide only the restricted current entry/exit maps and inverse packaging needed for subsequent composition.

Define a port permutation applying `Side.opposite` at x and identity elsewhere. Restrict it to entries and exits. Package it as a `Bijection`; it has fixed points off x and must not be declared a global `PerfectMatching`.

| Proposed declaration | Mathematical parameters / purpose |
|---|---|
| `currentEntryToExit`, `currentExitToEntry` | U,F; apply R_U with the already proved subtype flip |
| `currentPairingBijection` | E↔X using R_U's involution |
| `cellOppositePermutation` | F,x; full-P opposite-side operation at x |
| `cellEntrySwitch`, `cellExitSwitch` | Restrictions t_x:E↔E and u_x:X↔X |
| `cell_entry_switch_on`, `cell_entry_switch_off` | Opposite entry at x; fixed outside x |
| `cell_exit_switch_on`, `cell_exit_switch_off` | Analogous exit laws |
| `cell_switch_involutive` | κ_x²=id, with corresponding restricted inverse laws |
| `current_pairing_toggle` | `r_toggle = r_U ∘ t_x = u_x ∘ r_U` |
| `current_pairing_commutes_cell_switch` | Full R_U and κ_x commute |
| `cell_entry_switch_support`, `cell_exit_switch_support` | Exactly the two corresponding ports of x |

Prove `current_pairing_toggle` by a same-cell/off-cell split and the two tile cases; independently check both parity classes for its entry/exit interpretation. Use `LocalSurgery.toggle_at` and the off-singleton unchanged law, or unfold the existing toggle definition without changing it. The single-switch claim is derived, not an imported unproved assumption.

**Checkpoint:** local four-port table and independent swap definition compile and pass the new milestone audit before broader current-orbit machinery is added. Mathematical difficulty low; formalisation difficulty low to medium (subtypes, Boolean proof fields and conditional cell equality).

### D4b.2 — Fixed-carrier successor and exact composition side

Proposed module: `TurmiteLean/Phase2/CurrentPermutation.lean`, importing LocalSwitch and preserved D1 modules.

Keep `Interval T F h` throughout. Build q_U=σ⁻¹r_U on entries, with inverse r_U⁻¹σ, and transport through the existing `intervalEntryBijection`. The canonical exit-start bijection is the existing `intervalStartBijection`.

| Proposed declaration | Purpose |
|---|---|
| `currentEntryProductBijection` | q_U:E↔E with both inverse laws |
| `currentSegmentPermutation` | Q̂_U on the fixed old S-edge carrier |
| `current_successor_formula` | `Q̂_U(I) = S.edge (R_U(end I))` |
| `current_successor_end` | Entry-end conjugacy with Q_U |
| `current_successor_start` | Exit-start conjugacy with Q_U⁻¹, using the actual current R_U |
| `current_permutation_final` | At `U=F.switchConfiguration T`, equals the existing D1 permutation |
| `intervalEndSwitch`, `intervalStartSwitch` | τ_x^end=e⁻¹t_xe and λ_x^start=s⁻¹u_xs, defined independently |
| `interval_end_switch_support`, `interval_start_switch_support` | Exact support formulas through endpoint cells |
| `interval_end_switch_two_labels`, `interval_start_switch_two_labels` | Two distinct labels swapped in each case |
| `current_switch_right`, `current_switch_left` | Correct right/end and left/start updates |
| `current_switch_right_relative`, `current_switch_left_relative` | Both relative products with the required order |
| `current_switch_inverse` | Inverse update: τ_x Q̂_U⁻¹ = Q̂_U⁻¹ λ_x |
| `current_switch_left_factor_static` | Current conjugate equals the same fixed λ_x for every U |

Use `Bijection.trans`/`symm` to package maps and the existing e/j inverse identities to cancel compositions. Do not mix the untyped full-port Q with restricted entry or exit maps. Prove current final-specialisation using `SequentialRepairing.final_local_matching`.

**Checkpoint:** the physical direction and both relative products are accepted; the adjacent example disproves equality of those products before any commutation theorem is approved. Mathematical difficulty low after D4a; formalisation difficulty medium, mainly coercions and composition normalisation. No graph or orbit assumption belongs in these definitions.

### D4b.3 — Commutation and multi-cell factorisation

Proposed module: `TurmiteLean/Phase2/SwitchFactorisation.lean`.

Prove same-family disjoint support on ports first, then transport through a common fixed bijection. This gives commutation on intervals without pretending that physical-cell separation automatically implies every type of interval-factor separation.

| Proposed declaration | Purpose |
|---|---|
| `cell_entry_switch_commute`, `cell_exit_switch_commute` | Distinct cells give disjoint subtype supports |
| `interval_end_switch_commute`, `interval_start_switch_commute` | Two separate commuting fixed-carrier families |
| `endSwitchProduct`, `startSwitchProduct` | Explicit finite list products, with documented composition convention |
| `current_permutation_prefix_factorisation` | Chronological right product; reverse chronological left product |
| `current_permutation_order_independent` | Same distinct cells give identical final fixed-carrier successor |
| `stage_permutation_factorisation` | Specialise to `SequentialRepairing.stage T order k` |
| `final_permutation_factorisation` | Recover preserved D1's final successor for a full `Order F` |

Use `SequentialRepairing.Order`, `stage_step`, `stage_agrees`, `stage_next_in_F`, `stage_final` and `final_local_matching`. Define products explicitly so the convention can be tested before simplification by commutation hides order mistakes. At k+1, the next end factor multiplies on the **right**; the next start factor multiplies on the **left**.

For order independence there are two valid proof routes: a finite-product commutation proof (genuine algebraic content), and equality of final current configurations plus extensionality of the current pairing/permutation. Retain the algebraic statement and use the configuration equality as a consistency check. Do not replace the algebraic commutation theorem with a claim that toggles commute geometrically.

Repeated-toggle parity products are a convenient later refinement. The initial formal scope uses duplicate-free orders, matching the archived membership-based `partialConfiguration`. No generic permutation-sign, parity statistic, hypergraph partition or geometric scale analysis is needed.

**Checkpoint:** opposite-order tests pass on the same carrier, and mixed-family noncommutation is explicitly preserved as a counterexample. Mathematical difficulty low; formalisation difficulty medium (list product convention and permutation of order lists). Avoid introducing a second configuration-stage framework.

### D4b.4 — Native current orbits and C2 compatibility

Proposed module: `TurmiteLean/Phase2/SwitchCompatibility.lean`.

Define natural iterates of `currentSegmentPermutation` and the native common-forward-iterate relation independently of geometry. Its quotient depends on U; its interval carrier remains the fixed `Interval T F h`.

| Proposed declaration | Purpose / indispensable hypothesis |
|---|---|
| `currentIntervalPower` | Natural iterates of the actual constructed current permutation |
| `CurrentIntervalOrbit`, `CurrentIntervalOrbitClass` | Native relation and its equivalence-relation quotient |
| `current_interval_power_end` | Iterate conjugacy with `(fixedSkeleton T F h U).power` |
| `current_entry_orbit_iff_connected` | Colour-preservation proof eliminates the second orbit |
| `current_interval_orbit_iff_connected` | Native interval relation iff fixed-skeleton connectivity |
| `current_normalize_component` | D1 normalization preserves the component for current R_U |
| `currentIntervalOrbitComponentBijection` | Native quotient ↔ fixed-skeleton components |
| `currentIntervalOrbitReconstructionBijection` | Compose with existing `intermediateBijection`; requires `AgreeOutside T U F` |
| `current_reconstruction_class` | Agreement with the actual U-curve at the entry endpoint |
| `current_split_iff_interval_orbit` | Two end labels in the same current orbit iff existing physical Split |
| `current_native_orbit_cardinality` | Transfer actual `affectedCount U F` to the independently defined native quotient |
| `current_switch_cycle_count` | Native ±1 change obtained through the existing C2 surgery theorem |
| `current_stage_cycle_ledger` | Transfer the already proved stage/endpoint join–split identities |

Reuse the *proof structure* of D2, but do not apply its final-specific bijection to R_U incorrectly. Two approaches are available:

1. Keep the fixed carrier and adapt the short quotient-lift argument to `fixedSkeleton T F h U`, using archived general `AlternatingGraph` normal forms and current flip laws. Reuse D1 normalization and e/j; derive its current-component invariance directly along an S-edge. Compose with C2's existing `intermediateBijection`.
2. Use `fixedSkeleton_unswitch` with V=`F.switchConfiguration U`, derive its termination by `termination_transport`, and transport appropriate D2 statements along the verified matching/graph equalities. Port-level entry statements share the same F.Port, but interval and quotient types can require explicit dependent casts.

Prefer approach 1 initially: it retains one interval type throughout and avoids disguising casts as definitional equalities. This repeats only short finite quotient bookkeeping, not the geometric reconstruction proof. It must not modify D2 to add a new R parameter.

For the split criterion, derive the required singleton termination via `TruchetOrientation.singleton_termination T U F h agree x hit`, then apply `LocalSurgery.split_iff_entry_sides_connected`. Never introduce a separate `Terminates U (singleton x)` premise. Compose with `AffectedPartition.local_surgery`/count equivalences and `JoinSplitIdentity` to obtain the native count and ledger results. This is a valid proof through independently established bijections, not a definition of native orbits by desired counts.

The generic finite-permutation cycle-cut theorem has a complete paper proof in the specification. A reusable Lean module for arbitrary finite `Bijection` transpositions is **convenient, not indispensable** to the physical core: C2 already proves the physical surgery and its counts. If later requested, it can be a separate `PermutationCycleSurgery.lean` refinement using proved finite enumeration; do not enlarge the first implementation or import Mathlib merely to obtain a permutation API.

**Checkpoint:** current representative-level curve compatibility and split criterion are kernel accepted with exactly h and outside-F agreement. Mathematical difficulty low to medium; formalisation difficulty medium to high because quotient types vary with U. The dependent-transport route is the main avoidable complexity risk.

### D4b.5 — Explicit physical examples and negative identities

Proposed module: `TurmiteLean/Phase2/LocalSwitchExamples.lean`.

Use archived configurations and termination witnesses; do not provide abstract matchings in place of a requested physical example. The specification's labelled tables are target calculations, not implementation assumptions.

| Required check | Existing physical data / target |
|---|---|
| Both tile states and both parity classes | All four rows of the specification's table; current entry/exit maps and toggled routing |
| Singleton blank | Native current permutation id→transposition; C2 physical trace `[2,1]` |
| Singleton sharedOld / parallel edges | Transposition→id; fixed interval retained; C2 trace `[1,2]`; D2 singleton full-Q fibres |
| Adjacent S table | A↔yN, B↔xW, C↔yS, D↔xE; first-return lengths 2,3,3,0 |
| Current adjacent four states | `(AD)(B)(C)`, `(ABD)(C)`, `(ADC)(B)`, `(ABDC)` |
| Different relative products | x-switch gives right `(AB)`, left `(BD)`; prove inequality |
| Exit-start direction | x-only forward `(ABD)(C)` is Q_U⁻¹ on exits; Q_U gives the reverse `(ADB)(C)` |
| Both switch orders | Same final `(ABDC)` for blank; existing sharedOld traces `[2,3,2]` and `[2,1,2]` |
| Same-family versus mixed factors | End `(AB)`/`(CD)` commute; start `(BD)`/`(AC)` commute; end-x/start-y do not |
| Invalid full-port quotient descent | I_A's two representatives give I_B versus I_A under κ_x |
| Empty F | Empty current carrier, no native orbit/affected curve, identity empty products |
| Separated cells / same-current-curve cases | Disjoint endpoint-label supports persist independently of curve membership |

`ReconstructionExamples.computed_matches_extraction` and the existing first-return witnesses let the adjacent S table be checked without a new extraction algorithm. Use accepted finite computations with `decide` where appropriate, or explicit finite cases. An in-memory calculator or a manuscript replay is not a substitute for kernel acceptance of the eventual example theorems.

The specification also gives an abstract counterexample to independently conjugating two factors by unrelated relabellings. It can remain a paper warning or be an explicitly marked abstract Lean example, but must not be represented as an archived Truchet geometry result. No extra current-label convention should be silently added to make it disappear.

## 3. Dependency diagram and reuse map

```mermaid
flowchart TD
  A[Archived Tile and matching laws] --> L[LocalSwitch]
  D1[D1 fixed entry/end and exit/start bijections] --> L
  L --> P[CurrentPermutation and single-switch transport]
  P --> F[SwitchFactorisation and order independence]
  P --> C[SwitchCompatibility and native current orbits]
  A2[Archived alternating-orbit normal form] --> C
  C2[C2 intermediate reconstruction and physical surgery] --> C
  D2[D2 quotient-lift proof structure] --> C
  F --> E[LocalSwitchExamples]
  C --> E
  G[Archived geometric examples and C2 traces] --> E
  D3[D3 fixed raw geometry and final box results] -. context only .-> C
```

The dotted D3 edge supplies geometric context, not an indispensable algebraic dependency. No current-box, scale or hypergraph extension belongs in the core.

| Reused declaration family | Role |
|---|---|
| `Tile.mate`, `switch`, `mate_involutive`, `switch_involutive`, `ofRotor`, `rotor_switch_table` | Actual two-tile and parity table, repeated-toggle involution |
| `Side.opposite_involutive`, `opposite_ne`; D1 `opposite_flag`, `oppositeEntry`, `oppositeEntry_distinct` | Canonical local entry/exit swap, without component orientation choice |
| `PerfectMatching.involutive`, `edge_mate`, `edge_eq_iff`, `bijection`; `Bijection.trans`, `symm` | Matching maps and invariant endpoint/label transport |
| D1 `old_pairing_flip`, `segment_flip`, `intervalEntryBijection`, `intervalStartBijection`, both endpoint inverse identities | Typed current R_U maps and fixed interval carrier |
| D1 `interval_entry_unique`, `interval_exit_unique`, `intervals_of_distinct_entries` | Unique endpoint labels and true transposition supports |
| `SequentialRepairing.localMatching`, `fixedSkeleton`, `final_local_matching` | Correct current pairing and final D1 specialisation |
| `AgreeOutside`, `firstReturn_transport`, `termination_transport`, `segment_matching_transport` | Proved invariance of extraction; no fresh mathematical termination input |
| `fixedSkeleton_unswitch`, `intermediateBijection`, `intermediate_port_connectivity`, `intermediate_support_finite` | Physical current-configuration bridge and comparison route |
| `Order`, `stage_zero`, `stage_step`, `stage_next_in_F`, `stage_agrees`, `stage_final`, `each_cell_once` | Verified stage structure and full-F order semantics |
| `AlternatingGraph.connected_iff_two_orbits`, `orbit_connected`, `orbit_iff_forward_or_backward`, component/orbit quotient identities | Current native orbit equivalence |
| D2 `interval_orbit_iff_connected`, `normalize_component`, quotient inverse proofs | Reusable reasoning pattern; final-specific declarations remain unchanged |
| `TruchetOrientation.singleton_termination`; `LocalSurgery.split_iff_entry_sides_connected` | Derived singleton premise and exact physical event criterion |
| `AffectedPartition.local_surgery`, count equivalences; `JoinSplitIdentity` stage/endpoint identities and order-independent totals | C2 compatibility without a duplicate geometric surgery proof |
| D3 `intervalGeometricSegmentBijection`, `interval_box_exact`, `orbit_box_curveBox` | Fixed raw decorations and final-case compatibility context only |

## 4. Failure modes and review checks

| Risk | Required safeguard |
|---|---|
| Using final repairing matching for an intermediate U | Construct current R_U with `localMatching U F`; verify final specialisation separately |
| Re-extracting segments at each step or shrinking to F′ | Keep T,F,h,S and 𝓘 fixed; use the archived transport results for the physical interpretation |
| Multiplying on the wrong side | Keep τ_end and λ_start separate; negative adjacent example must compile |
| Claiming the two relative products are equal | Test `(AB)` versus `(BD)` explicitly |
| Calling the successor update conjugation | Check that the actual adjacent switch changes the number of cycles |
| Using Q on exit-start labels | Use Q⁻¹; require a three-cycle direction test, not only singleton involutions |
| Descending κ_x through arbitrary S-edge representatives | Transport through e or s; keep the I_A representative counterexample |
| Treating a local swap as a global perfect matching | It is an involutive Bijection with fixed points off x |
| Assuming distinct cells separate every interval-factor support | Prove same-family disjointness via e/s; retain mixed noncommutation |
| Inferring commutation from geometry or unrelated moving labels | Prove common fixed transport; analyse current-Q conjugates using the physical pairing identities |
| Confusing fixed interval labels with changing orbit labels | Current native quotients depend on U and may have different cardinalities |
| Assuming singleton termination or global finite curves | Derive needed facts from h and `AgreeOutside` using C2 |
| Defining the orbit relation by connectivity or expected counts | Define it first from powers of the new bijection, then prove equivalences |
| Claiming new boxes, bin promotion or Born° identities from cycle changes | Leave them outside this implementation |

The mathematical statements are paper proved in D4a; new Lean proofs remain obligations. In particular, type-correct current-orbit transport and its representative-level physical compatibility deserve an explicit review checkpoint before count transfer.

## 5. Verification and preservation plan for an approved D4b

Do not alter any archived Lean declaration, D1–D3 mathematical source, report, frozen inventory or evidence file. The current D4a creates no code or evidence changes.

Once a future D4b instruction authorises implementation and audit infrastructure updates:

1. Freeze hashes of all approved D0–D4a documents and A–D3 sources/evidence before editing. Confirm the same branch, HEAD, annotated tag and intentional untracked status. Include the present 238 named Phase II declarations, 278 additional constant records and 1,830 combined records as the individually preserved D3 baseline.
2. Create only approved new modules. Extend `Phase2/All.lean`; route **all** new logs and audit outputs to a separately authorised D4b evidence directory before any wrapper run. Never reuse D1/D2/D3 evidence as an output destination.
3. Compile each substantial theorem/module, the aggregate target and the original build. Use an independent combined declaration enumeration, exact `#check` statements and kernel dependency collection for every new/generated project constant.
4. Compare every original 738 signature and 1,552 dependency record individually, and every D3 named/generated entry individually; the increased total is not a baseline failure. Newly materialised equations for imported definitions must be identified as additions, not silently inserted into historical inventories.
5. Scan all nested Phase II Lean files and verification probes for proof placeholders and proof escapes; inspect transitive dependencies and reject custom axioms. Permitted foundations remain only `propext`, `Classical.choice`, `Quot.sound`. Ordinary classical and noncomputable definitions are allowed where justified; no `sorry`, `admit`, `native_decide`, unsafe shortcuts or new dependencies.
6. Preserve the archived verifier and inventories. Its existing wrapper writes archived generated files, and the present Phase II wrapper writes D3 evidence. Execute such wrappers only within the future milestone's explicit write permissions. Otherwise run the archived source/probe checks with output captured in memory or newly authorised D4b evidence, as demonstrated in D4a, without changing historical files. Output redirection alone does not neutralise internal writes.
7. Record command results, source/auditor hashes, exact theorem hypotheses, generated-constant counts, old-entry preservation and the physical examples in the new report. Re-check all preservation hashes and the Git index after completion; no commit/tag/push is implicit in implementation approval.

The audit extension is part of a future approved D4b task. This plan does not edit `scripts/verify.sh`, `scripts/verify_phase2.sh`, their supporting infrastructure, the aggregate import or any inventory now.

## 6. Scope, difficulty and completion boundary

| Block | Mathematical difficulty | Formalisation difficulty | Required endpoint |
|---|---|---|---|
| Local pairing table and cell swaps | Low | Low–medium | Derived physical entry/exit switch |
| Current permutation and both relative products | Low | Medium | Canonical transport, correct side/direction |
| Same-family commutation and finite factorisation | Low | Medium | Order-independent fixed-carrier endpoint |
| Current native quotient / physical C2 bridge | Low–medium | Medium–high | Independent relation, correct varying quotient types |
| Physical examples and counterexamples | Low, data already archived | Medium | Kernel-accepted labelled calculations |
| Generic arbitrary-permutation cycle-cut library | Paper proof supplied | Medium–high | Optional refinement, not initial core |

No unresolved central mathematical identity prevents starting the proposed core after review. The principal risk is incorrect type/label transport, followed by overextending current-orbit claims from D2's final-specific declarations. The referee arrow typo and notation ambiguities are documented in the specification; they do not require stronger hypotheses.

D5, hypergraph connectivity, interval statistics, bin promotion, continuous arc embeddings, Born°/origin identification and LLRR-specific dynamical/scaling claims remain out of scope. D4b should stop after the approved local factorisation and physical/C2 compatibility targets; any further refinement requires its own scope decision.

Only [the specification](phase2_D4_mathematical_specification.md) and this plan are delivered by D4a. All previous project-file hashes, HEAD/tag/index and the read-only reference checks are preserved. No Lean implementation, commit, tag, merge, rebase or push is performed. **The next step is mathematical review, not D4b execution.**
