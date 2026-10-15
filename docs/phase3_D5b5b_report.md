# D5b.5b — Geometric reconstruction and growth bins

Status: **COMPLETE — S1, S2, S3, S4 and the separate final audit PASS.** Implementation follows the approved D5b.5a specification and plan, with sequential independently audited gates S1 → S2 → S3 → S4. No subsequent milestone is begun.

## 1. Definitions and scope

The common marked frame W is an arbitrary configuration T, finite exchanged cells F, the existing hypothesis `h : SegmentExtraction.Terminates T F`, a marked old native interval orbit `γ : MarkedOldOrbit T F h`, and `star : Star T F h γ`. Write V = F.switchConfiguration T, f = currentSuccessor T F h V, G = GammaInterval T F h γ, and Φ = gammaReturnToFinal. No new termination, planar, dynamical, orientation or retention hypothesis is introduced.

The unmarked frame is T,F,h alone. All general full-final quotient, support, box and flanking results use this weaker frame. The purely arithmetic results take integer optional boxes and explicit threshold/comparator premises, with no Truchet frame at all.

New production modules, with separate example modules:

| Gate | Production | Examples |
|---|---|---|
| S1 | [GammaReturnSupport.lean](../TurmiteLean/Phase3/GammaReturnSupport.lean) | [GammaReturnSupportExamples.lean](../TurmiteLean/Phase3/GammaReturnSupportExamples.lean) |
| S2 | [GammaReturnBoundingBox.lean](../TurmiteLean/Phase3/GammaReturnBoundingBox.lean) | [GammaReturnBoxExamples.lean](../TurmiteLean/Phase3/GammaReturnBoxExamples.lean) |
| S3 | [GammaFlankingBounds.lean](../TurmiteLean/Phase3/GammaFlankingBounds.lean) | [GammaFlankingExamples.lean](../TurmiteLean/Phase3/GammaFlankingExamples.lean) |
| S4 | [GammaGrowthBins.lean](../TurmiteLean/Phase3/GammaGrowthBins.lean) | [GammaGrowthBinExamples.lean](../TurmiteLean/Phase3/GammaGrowthBinExamples.lean) |

All declarations remain in new `TurmiteLean.Phase3` families. The public compressed box is independent of the physical reconstruction. The general proof modules do not import example modules. S1/S2 do not directly import the slot or factorisation constructions.

### S1: independent departures, support and quotient conversion

`GammaReturnStepIndex I = Fin (gammaReturnTime ... I)`. The actual departure label is `currentIntervalPower ... V k.val I.val`. The half-open `returnLabels` list is `[I.val]` when r=1 and `[I.val,f I.val]` when r=2. The terminal Ψ(I) is not appended. A fixed Ψ label can have r=2.

`RawReturnArc` and `ReturnArcSupport` retain actual V-arc identities before projecting cells. Raw support belongs to the geometrically extracted S-edge and excludes F; each departure also contributes the actual new local arc at its entry end. `GammaReturnSupport O c` is the union of these return-step supports over G labels whose native Ψ class is O. Neither physical support, the full quotient, D3 support nor piece components occur in this definition or its independent finiteness proof.

The reverse support inclusion is proved by actual departure coverage: a Γ label uses index 0; a non-Γ label uses index 1 in the two-step return of its actual Γ predecessor. No departure is assumed covered. `FullNativeSupport` is defined separately over full final native classes, and both implications are proved.

`finalNativeIntervalBijection` consists of two identity-on-intervals quotient lifts between the separately defined full-current and D3 quotients. Both relation implications, inverse laws, representative identity and physical reconstruction coherence are proved. S1 then applies the accepted D3 support reconstruction theorem; it does not duplicate the global C1 geometric proof.

### S2: independent exact integer boxes

`intervalContributionBox J = hull (intervalBox J) (point (intervalEndCell J))`. `returnStepBox I` is the finite hull over the half-open departure list. Public `gammaReturnBox O` is `supportBox` of independently finite `GammaReturnSupport O`. Its filtered finite-hull presentation is separately proved exact, with arbitrary covering lists, order, repetitions and representative independence.

Pointwise equalities to `fullFinalBox (Φ O)` and to the actual reconstructed physical `curveBox` follow by support correspondence and exact-box uniqueness. These are theorems, not definitions. The start coordinate is the actual predecessor's end coordinate; S is never asserted to preserve cell coordinates. Consequently the full end-only and two-endpoint decorations have equal boxes. Each nonempty native orbit has a local-cell witness, even if every raw interval box is `none`; `none` is never a point at the origin.

Boxes are integer extrema of arc-supporting cells. `Exact` gives a least bounding rectangle, not a claim that every cell inside it lies on the curve. No continuous quarter-arc extent is asserted.

### S3: universal local flanking containment

`FlankingSupport J` is the union of raw supports of the independently defined physical `leftOldFlank J`, J and `rightOldFlank J`, plus J's actual start and end cells. `flankingBox` is the corresponding five-term hull β⁺. Its exactness and nonemptiness are proved.

The unmarked proof uses f(LJ)=J, f(J)=RJ and the actual successor's start-cell identity. It obtains ε(LJ)=σ(J), full-native class membership of both flanks, support inclusion and β⁺≤Bfull. Only then is the bound transferred through Φ to BΨ. The universal theorem has no γ, STAR or non-Γ premise. Interpretation of the two flanks as Γ-owned companion flanks uses the accepted STAR/non-Γ results separately. No whole-owner retention or same-piece conclusion is used.

### S4: explicit comparators and inclusive bins

Width and height on `some b` are `Int.toNat (upper-lower+1)`; their maximum is the inclusive diameter D. On `none` all three numbers are zero, but every bin predicate is false.

`StrictBoxGrowth B0 B := Below B0 B ∧ B0 ≠ B`.

`InScaleBin t k B := B ≠ none ∧ t k ≤ D(B) ∧ D(B) < t(k+1)`.

`BinPromotion t B0 B := ∃ k l, InScaleBin t k B0 ∧ InScaleBin t l B ∧ k < l`.

Unique bin existence is expressed in core Lean as `∃ k, InScaleBin t k B ∧ ∀ j, InScaleBin t j B → j=k`. Its hypotheses are t(0)=1, strict increase, unboundedness, and B≠none. The proof uses a least threshold index. No logarithm implementation or additional dependency is needed.

Given `Below B0 B` and `InScaleBin t k B0`, membership of B in the same bin is equivalent to D(B)<t(k+1); this result needs no threshold contract beyond the displayed premises. Promotion is equivalent to t(k+1)≤D(B) under the threshold contract. Promotion implies increased diameter, and with containment implies strict box growth. No converse is asserted. The dyadic instances discharge the threshold conditions for t(k)=2^k. The one-bin criterion additionally requires D(B)<2^(k+2); the multiple-bin criterion is D(B)≥2^(k+2).

The flanking corollaries name β⁺(J) as the comparator and require its base-bin membership and `[J]_f=Φ O`. No old Γ, old companion or intermediate-piece box is silently substituted.

## 2. Theorem-to-specification crosswalk and hypotheses

The exact kernel-printed types of **every** new theorem, including all implicit parameters, are recorded in `phase3_D5b5b_evidence/final/D5b5b_theorem_statements.txt`. Every named definition and generated constant is separately inventoried there. The following table identifies the principal interfaces; the complete theorem crosswalk follows in the appendix and in `phase3_D5b5b_evidence/theorem_specification_crosswalk.json`, which includes all 136 exact kernel types with their hypotheses.

| D5b.5a interface | Actual declaration(s) | Exact additional premises beyond the indicated frame |
|---|---|---|
| GEO1 departure trace | `gamma_return_step_cases`, `gamma_return_terminal`, `gamma_return_step_arc_cells`, `gamma_return_step_label_class` | Unmarked T,F,h plus γ and I:G; terminal uses STAR; step index where applicable |
| Native representative independence | `gamma_return_support_representative` | W; I,J:G and native `GammaReturnOrbit I J`; cell c |
| Independent finite/nonempty support | `gamma_return_support_finite`, `gamma_return_exchanged_support_nonempty` | W and O only |
| Reverse departure coverage | `gamma_return_departures_cover` | W; O,J and `[J]_f=Φ O` |
| Both support inclusions | `gamma_return_support_iff_full` | W,O,c only |
| Explicit quotient conversion | `final_native_relation_iff_interval`, `finalNativeIntervalBijection`, `final_native_interval_left_inv`, `final_native_interval_right_inv`, `final_native_interval_class` | Unmarked T,F,h; labels/classes appropriate to each type |
| D3 support and physical coherence | `final_native_support_iff_D3`, `final_native_reconstruction_coherent` | Unmarked T,F,h,H; cell for support |
| Physical support equality | `gamma_return_support_reconstruction` | W,O,c only |
| GEO2 exact step / orbit boxes | `gamma_return_step_box_exact`, `gamma_return_box_exact` | Step: T,F,h,γ,I; orbit: W,O |
| Exact finite-hull presentation | `gamma_return_box_on_exact`, `gamma_return_box_on`, `gamma_return_box_enumeration` | W,O; covering G list(s), `∀ I, I∈xs`; no nodup/order hypothesis |
| Partial enumeration/repetition | `gamma_return_box_on_membership`, `gamma_return_box_on_repeat` | Same membership of partial lists, or an explicitly repeated I respectively |
| Representative/nonempty boxes | `gamma_return_box_representative`, `gamma_return_box_nonempty` | W and native equivalence, or O respectively |
| Pointwise full/physical equality | `gamma_return_box_full`, `gamma_return_box_physical` | W,O only |
| Both endpoint conventions | `final_predecessor_end_cell`, `full_two_endpoint_box_exact`, `gamma_return_box_two_endpoints` | Unmarked predecessor identity; covering full interval list for exactness; W,O for compressed equality |
| GEO3 local sites/class/support | `left_flank_end_cell`, `left_flank_native_class`, `right_flank_native_class`, `full_final_flanking_support` | Unmarked T,F,h,J; H and `[J]_f=H`, c and local-support membership for inclusion |
| Local exact/lower boxes | `flanking_box_exact`, `flanking_box_nonempty`, `full_final_flanking_box` | Unmarked T,F,h,J; H and membership for bound |
| Compressed support/lower box | `gamma_return_flanking_support`, `gamma_return_flanking_box` | W,O,J and `[J]_f=Φ O`; c/local support for inclusion |
| Positive dimensions / monotonicity | `inclusive_dimensions_positive`, `inclusive_diameter_positive`, `inclusive_dimensions_monotone`, `inclusive_diameter_monotone` | Valid integer box; optional nonemptiness for positivity; `Below` for monotonicity |
| GEO4 unique bins | `scale_bin_exists_unique`, `scale_bin_unique` | Existence: start/strict increase/unboundedness/nonempty; uniqueness: strict increase and two bin memberships |
| Same-bin iff threshold | `bin_equal_iff_threshold` | t,k,B0,B; containment and base-bin membership only |
| Promotion iff threshold | `bin_promoted_iff_threshold` | Above plus start/strict increase/unboundedness |
| Promotion ⇒ diameter / strict growth | `bin_promotion_increases_diameter`, `bin_promotion_implies_strict_growth` | Strict thresholds and promotion; containment additionally for strict growth |
| Dyadic bins / exact threshold | `dyadic_bin_exists_unique`, `dyadic_promotion_iff`, `dyadic_one_bin_iff`, `dyadic_multiple_bins_iff` | Nonempty or the explicit comparator/base-bin/promotion premises in the exact type |
| Comparator-visible flanking criteria | `flanking_same_bin_iff`, `flanking_promotion_iff` | W,O,J; full-native membership and β⁺ base-bin membership |

## 3. Physical and arithmetic certificates

All items below are Lean kernel proofs. Finite calculations use ordinary `decide` on actual Truchet tile walks, first returns, supporting-cell lists or integer arithmetic. Python supplies no mathematical premise. Helpers with period/list premises are instantiated with proved closed certificates; the audit records both helper and concrete theorem types.

| Physical frame | Exact BΨ boxes | Status and control |
|---|---|---|
| Blank singleton | `[-1,1]×[-1,1]` | Fixed Ψ with two departures; Γ-only raw support misses a negative cell; old unit-loop D=2 and final D=3 remain in bin 1; complete old support retained |
| Shared singleton | `[0,1]²`; `[-1,0]²` | Both time-one fixed points; distinct actual arcs at the same exchanged-cell coordinate |
| Adjacent blank cells | `[-1,2]×[-1,1]` | Two Γ departures; zero-length interval valid; exchanged-cell contribution remains |
| C1 | `[-1,0]×[0,1]`; `[-2,1]×[-1,2]` | Separate final classes in one piece component; actual forward and reverse periods 24 certify all labels |
| Three-site | `[-1,0]×[0,1]`; `[0,1]×[1,2]`; `[-2,2]×[-1,3]` | Actual forward and reverse periods 48 certify all labels |
| Two-piece | `[-2,2]×[-1,3]` | Actual forward and reverse periods 24 certify all labels; both return-time branches |

For the two-piece empty companion I5, S3 proves L=I3 and R=I1, the attachment cells (0,1),(0,2), raw boxes, β⁺=`[-2,0]×[-1,2]`, and the final box above. Its Γ pieces are distinct but its native final orbit is the same. The flanking comparator has D=4 and final D=5; both are in bin 2. Unary repeated flanks and equal attachment coordinates are checked. C1 bounds are stated for each native Γ orbit separately.

**C3 contingency discharged.** The new concrete configuration is blank toggled at {(-1,-1),(0,0)}, with exchanged cell (-1,0). `c3_first_returns` certifies all four actual returns (lengths 3,11,11,3); `c3_terminates` derives termination. Both entries E,W are checked. `c3_periods` proves old K period 12, old Γ period 4 and final period 16, in both directions. `c3_physical_attachment` proves the old curves distinct and the final curves identical by an actual four-step final walk. The exact old K and final boxes both equal `[-2,1]²`; old Γ is `[-2,-1]×[0,1]`. `c3_support_union` proves equality of final cell support to the union of both old supports; `c3_companion_retained` proves whole K cell-support retention. `c3_added_support` proves each of (-2,0),(-2,1),(-1,1) absent from old K but present in the final curve. Thus this is an actual physical attachment with new support and no box growth, not a box-overlap surrogate. No general old-owner geometric bridge is assumed or introduced.

C1's old physical Γ box is `[0,1]²`; its small final output fails to contain it. The witness (1,1) also refutes whole Γ cell-support retention for that output. The old physical K box `[-2,0]×[-1,2]` is strictly below the large final box but both diameters are 4. This is a comparator statement; whole K retention is not asserted in C1.

Static kernel controls include two point boxes in bin 0 whose hull is in bin 3, explicitly refuting max-of-constituent-bins; the exact D=3→4 threshold crossing from bin 1 to 2; separate one-bin and multiple-bin cases; and `none` unbinned for every k.

## 4. Verification evidence

Verification entry point: `sh scripts/verify_phase3.sh`, selecting the new versioned `scripts/phase3/verify_D5b5.py`. Each gate uses a fresh, non-overwriting directory and checks the preceding gate before beginning the next. The final audit is separately rerun against the passing S4 retry. Exact accepted theorem types and generated constant types, transitive dependencies, forbidden-escape scans, per-module compilation, aggregate compilation, project build, physical controls, whitespace checks and the separate 59-command archived read-only verification are required at every gate.

| Gate | Status | Cumulative new named declarations | Cumulative new theorems | New generated constants | New dependency records |
|---|---|---:|---:|---:|---:|
| [S1](phase3_D5b5b_evidence/gates/S1/verification_summary.json) | PASS | 63 | 40 | 18 | 81 |
| [S2](phase3_D5b5b_evidence/gates/S2/verification_summary.json) | PASS | 104 | 69 | 32 | 136 |
| [S3](phase3_D5b5b_evidence/gates/S3/verification_summary.json) | PASS | 124 | 86 | 34 | 158 |
| [S4 retry](phase3_D5b5b_evidence/gates/S4_retry1/verification_summary.json) | PASS | 191 | 136 | 70 | 261 |

The separate [final audit](phase3_D5b5b_evidence/final/verification_summary.json) also PASSes with the same 191 new named declarations, 136 new theorems, 70 generated constants and 261 new dependency records. The resulting totals are 1169 Phase III named declarations, 801 Phase III theorems, 1543 Phase III dependency records and 3657 combined records. It completed 40 main commands plus the independent 59-command archival verification. The final [completion integrity summary](phase3_D5b5b_evidence/completion/verification_summary.json) records the finished report hash, exact new-file scope, unchanged passing-gate snapshots and evidence hashes.

The first S4 audit (`gates/S4`) deliberately remains recorded as FAIL: new S4 example proofs invoked simplifier unfolding of archived `rect`, `northBox` and `joinedBox`, creating three new `.eq_1` constants in frozen namespaces. No old type, record or source changed. The new S4 proofs were adjusted to use direct kernel arithmetic and structure projections, preserving every S1–S3 source. A separate kernel recheck confirmed zero non-Phase-III additions. The full S4 retry uses `gates/S4_retry1`; no audit or historical evidence is overwritten.

The permitted foundations remain exactly `propext`, `Classical.choice`, `Quot.sound`; no custom axiom or proof escape is accepted. `lake-manifest.json` still has no packages. Accepted warning messages are retained, without editing historical sources. The final exact inventories, physical certificate types, output hash manifest and machine-readable verification summary are in `phase3_D5b5b_evidence/final/`.

## 5. Preservation and Git state

The preflight reconciled exactly 2,569 accepted non-ignored project files, including both approved D5b.5a documents. It reran the accepted D5b.4c-b R4 verifier to a fresh ignored destination before edits. `phase3_D5b5b_evidence/preservation_manifest.json` freezes those input hashes, index, tags and source bytes. At each gate 2,567 files are byte-identical; the other two have only the explicitly authorised changes:

1. Append the eight new module imports, in gate order, to `TurmiteLean/Phase3/All.lean`.
2. Change only the version comment and active script selection in `scripts/verify_phase3.sh`.

The exact diffs and before/after hashes are recorded for each gate. All historical verifiers and evidence, D5b.4c-b R1–R4 sources, accepted mathematical declarations and both approved specification documents are unchanged. All 978 accepted Phase III named declarations, 665 theorems and 1,282 kernel records are preserved individually; all 3,396 accepted combined dependency records remain unchanged. The 2,114 non-Phase-III records, including original 738 theorem signatures / 1,552 kernel records, remain unchanged. All 871 archived working-file blobs match HEAD.

Branch remains `phase3-D5-attachments-spec`; HEAD remains `e6121550c13ce1729e5210407831416f4d57f4ba`. The Git index hash remains `918a95c439d0e2650fc2b35b415ebb3640f9e77226b528af5b05327eaabe58d4`. Tracked and staged diffs are empty; accepted untracked files remain present, alongside this authorised new work. The working tree is intentionally not described as clean.

Both annotated archival tag objects and targets remain unchanged:

| Tag | Annotated object | Target commit |
|---|---|---|
| `truchet-lean-v1.0-A-C2` | `42d2726b4febe495af69462284d8ece9ef070c57` | `c47a5eae91281790758b73ae1269d6a3f1386300` |
| `truchet-lean-v2.0-D1-D4b` | `36fe0a1c5f4e92e0c307363fcce645b1bf868a97` | `e6121550c13ce1729e5210407831416f4d57f4ba` |

No command writes either protected reference tree, and no reference script is executed. The six frozen reference-file hashes are checked unchanged at every audit; this is a hash check of those designated references, not a newly claimed exhaustive content manifest of the entire reference trees. All generated probes, builds and logs remain inside this project. Nothing is staged, committed, tagged or pushed.

## 6. Differences and remaining obligations

There is no mathematical discrepancy or strengthened unreviewed hypothesis. Core Lean expresses unique existence with an explicit uniqueness clause. Implementation names `FlankingSupport` with initial capitalisation; its orientation of coordinate equalities is endpoint=cell, logically the same convention as the approved paper predicate. `fullFinalBox` is D3's orbit box through the explicit quotient conversion, as proposed; the independent public BΨ is proved equal to it. The optional all-empty square control remains an accepted unmarked D3 example; the general S2 nonemptiness theorem covers all raw-none marked orbits without manufacturing a new STAR instance.

C3 moves from finite calculation to a proper new Lean physical certificate. Its direct old/new support certificates avoid introducing an unnecessary general arbitrary-current geometry API. The required support and box statements concern arc-supporting cells; equality of complete physical arc sets across old/new configurations is not claimed merely from cell-support equality.

No D5b.5c, origin/Born/Lost, planar or continuous geometry, LLRR dynamics, unconditional growth, scaling law, full old-owner/intermediate-piece physical geometry, or Phase III archive is implemented. The optional two-Self-site split-then-join example from earlier specifications remains outside these required six frames and C3 and is not promoted from finite calculation. Any future whole-old-owner/piece comparator still needs explicit retention and a separate physical support bridge. The work stops after S4 for mathematical review.

## Appendix: complete new theorem crosswalk

| Theorem (prefix `TurmiteLean.Phase3.`) | Approved specification / plan | Exact kernel type and hypotheses |
|---|---|---|
| [flanking_box_exact](../TurmiteLean/Phase3/GammaFlankingBounds.lean#L20) | GEO3; specification §7 / plan §5 | [kernel type](phase3_D5b5b_evidence/final/D5b5b_theorem_statements.txt#L1) |
| [left_flank_end_cell](../TurmiteLean/Phase3/GammaFlankingBounds.lean#L25) | GEO3; specification §7 / plan §5 | [kernel type](phase3_D5b5b_evidence/final/D5b5b_theorem_statements.txt#L4) |
| [left_flank_native_class](../TurmiteLean/Phase3/GammaFlankingBounds.lean#L31) | GEO3; specification §7 / plan §5 | [kernel type](phase3_D5b5b_evidence/final/D5b5b_theorem_statements.txt#L8) |
| [right_flank_native_class](../TurmiteLean/Phase3/GammaFlankingBounds.lean#L36) | GEO3; specification §7 / plan §5 | [kernel type](phase3_D5b5b_evidence/final/D5b5b_theorem_statements.txt#L13) |
| [full_final_flanking_support](../TurmiteLean/Phase3/GammaFlankingBounds.lean#L41) | GEO3; specification §7 / plan §5 | [kernel type](phase3_D5b5b_evidence/final/D5b5b_theorem_statements.txt#L18) |
| [full_final_flanking_box](../TurmiteLean/Phase3/GammaFlankingBounds.lean#L51) | GEO3; specification §7 / plan §5 | [kernel type](phase3_D5b5b_evidence/final/D5b5b_theorem_statements.txt#L25) |
| [flanking_box_nonempty](../TurmiteLean/Phase3/GammaFlankingBounds.lean#L57) | GEO3; specification §7 / plan §5 | [kernel type](phase3_D5b5b_evidence/final/D5b5b_theorem_statements.txt#L31) |
| [gamma_return_flanking_support](../TurmiteLean/Phase3/GammaFlankingBounds.lean#L66) | GEO3; specification §7 / plan §5 | [kernel type](phase3_D5b5b_evidence/final/D5b5b_theorem_statements.txt#L34) |
| [gamma_return_flanking_box](../TurmiteLean/Phase3/GammaFlankingBounds.lean#L71) | GEO3; specification §7 / plan §5 | [kernel type](phase3_D5b5b_evidence/final/D5b5b_theorem_statements.txt#L42) |
| [GammaFlankingExamples.two_piece_raw_boxes](../TurmiteLean/Phase3/GammaFlankingExamples.lean#L13) | GEO3; specification §7 / plan §5 (controls) | [kernel type](phase3_D5b5b_evidence/final/D5b5b_theorem_statements.txt#L50) |
| [GammaFlankingExamples.two_piece_empty_and_sites](../TurmiteLean/Phase3/GammaFlankingExamples.lean#L29) | GEO3; specification §7 / plan §5 (controls) | [kernel type](phase3_D5b5b_evidence/final/D5b5b_theorem_statements.txt#L66) |
| [GammaFlankingExamples.two_piece_flanking_box](../TurmiteLean/Phase3/GammaFlankingExamples.lean#L40) | GEO3; specification §7 / plan §5 (controls) | [kernel type](phase3_D5b5b_evidence/final/D5b5b_theorem_statements.txt#L82) |
| [GammaFlankingExamples.two_piece_different_pieces_one_curve](../TurmiteLean/Phase3/GammaFlankingExamples.lean#L47) | GEO3; specification §7 / plan §5 (controls) | [kernel type](phase3_D5b5b_evidence/final/D5b5b_theorem_statements.txt#L88) |
| [GammaFlankingExamples.two_piece_bound](../TurmiteLean/Phase3/GammaFlankingExamples.lean#L55) | GEO3; specification §7 / plan §5 (controls) | [kernel type](phase3_D5b5b_evidence/final/D5b5b_theorem_statements.txt#L105) |
| [GammaFlankingExamples.two_piece_boxes_control](../TurmiteLean/Phase3/GammaFlankingExamples.lean#L63) | GEO3; specification §7 / plan §5 (controls) | [kernel type](phase3_D5b5b_evidence/final/D5b5b_theorem_statements.txt#L117) |
| [GammaFlankingExamples.unary_repeated_flanks](../TurmiteLean/Phase3/GammaFlankingExamples.lean#L69) | GEO3; specification §7 / plan §5 (controls) | [kernel type](phase3_D5b5b_evidence/final/D5b5b_theorem_statements.txt#L131) |
| [GammaFlankingExamples.c1_orbitwise_bound](../TurmiteLean/Phase3/GammaFlankingExamples.lean#L83) | GEO3; specification §7 / plan §5 (controls) | [kernel type](phase3_D5b5b_evidence/final/D5b5b_theorem_statements.txt#L140) |
| [GammaGrowthBinExamples.physical_support_exact](../TurmiteLean/Phase3/GammaGrowthBinExamples.lean#L12) | GEO4; specification §8 / plan §6 (controls) | [kernel type](phase3_D5b5b_evidence/final/D5b5b_theorem_statements.txt#L147) |
| [GammaGrowthBinExamples.physical_support_subset](../TurmiteLean/Phase3/GammaGrowthBinExamples.lean#L21) | GEO4; specification §8 / plan §6 (controls) | [kernel type](phase3_D5b5b_evidence/final/D5b5b_theorem_statements.txt#L154) |
| [GammaGrowthBinExamples.c3_first_returns](../TurmiteLean/Phase3/GammaGrowthBinExamples.lean#L38) | GEO4; specification §8 / plan §6 (controls) | [kernel type](phase3_D5b5b_evidence/final/D5b5b_theorem_statements.txt#L162) |
| [GammaGrowthBinExamples.c3_terminates](../TurmiteLean/Phase3/GammaGrowthBinExamples.lean#L45) | GEO4; specification §8 / plan §6 (controls) | [kernel type](phase3_D5b5b_evidence/final/D5b5b_theorem_statements.txt#L167) |
| [GammaGrowthBinExamples.c3_periods](../TurmiteLean/Phase3/GammaGrowthBinExamples.lean#L58) | GEO4; specification §8 / plan §6 (controls) | [kernel type](phase3_D5b5b_evidence/final/D5b5b_theorem_statements.txt#L169) |
| [GammaGrowthBinExamples.c3_old_boxes](../TurmiteLean/Phase3/GammaGrowthBinExamples.lean#L66) | GEO4; specification §8 / plan §6 (controls) | [kernel type](phase3_D5b5b_evidence/final/D5b5b_theorem_statements.txt#L189) |
| [GammaGrowthBinExamples.c3_final_box](../TurmiteLean/Phase3/GammaGrowthBinExamples.lean#L71) | GEO4; specification §8 / plan §6 (controls) | [kernel type](phase3_D5b5b_evidence/final/D5b5b_theorem_statements.txt#L199) |
| [GammaGrowthBinExamples.c3_companion_retained](../TurmiteLean/Phase3/GammaGrowthBinExamples.lean#L75) | GEO4; specification §8 / plan §6 (controls) | [kernel type](phase3_D5b5b_evidence/final/D5b5b_theorem_statements.txt#L206) |
| [GammaGrowthBinExamples.c3_added_support](../TurmiteLean/Phase3/GammaGrowthBinExamples.lean#L79) | GEO4; specification §8 / plan §6 (controls) | [kernel type](phase3_D5b5b_evidence/final/D5b5b_theorem_statements.txt#L217) |
| [GammaGrowthBinExamples.c3_physical_attachment](../TurmiteLean/Phase3/GammaGrowthBinExamples.lean#L86) | GEO4; specification §8 / plan §6 (controls) | [kernel type](phase3_D5b5b_evidence/final/D5b5b_theorem_statements.txt#L229) |
| [GammaGrowthBinExamples.c3_growth_control](../TurmiteLean/Phase3/GammaGrowthBinExamples.lean#L101) | GEO4; specification §8 / plan §6 (controls) | [kernel type](phase3_D5b5b_evidence/final/D5b5b_theorem_statements.txt#L239) |
| [GammaGrowthBinExamples.c3_entry_ports](../TurmiteLean/Phase3/GammaGrowthBinExamples.lean#L108) | GEO4; specification §8 / plan §6 (controls) | [kernel type](phase3_D5b5b_evidence/final/D5b5b_theorem_statements.txt#L255) |
| [GammaGrowthBinExamples.c3_support_union](../TurmiteLean/Phase3/GammaGrowthBinExamples.lean#L111) | GEO4; specification §8 / plan §6 (controls) | [kernel type](phase3_D5b5b_evidence/final/D5b5b_theorem_statements.txt#L259) |
| [GammaGrowthBinExamples.blank_old_box](../TurmiteLean/Phase3/GammaGrowthBinExamples.lean#L123) | GEO4; specification §8 / plan §6 (controls) | [kernel type](phase3_D5b5b_evidence/final/D5b5b_theorem_statements.txt#L274) |
| [GammaGrowthBinExamples.blank_whole_retention](../TurmiteLean/Phase3/GammaGrowthBinExamples.lean#L126) | GEO4; specification §8 / plan §6 (controls) | [kernel type](phase3_D5b5b_evidence/final/D5b5b_theorem_statements.txt#L279) |
| [GammaGrowthBinExamples.blank_growth_same_bin](../TurmiteLean/Phase3/GammaGrowthBinExamples.lean#L131) | GEO4; specification §8 / plan §6 (controls) | [kernel type](phase3_D5b5b_evidence/final/D5b5b_theorem_statements.txt#L288) |
| [GammaGrowthBinExamples.c1_old_physical_boxes](../TurmiteLean/Phase3/GammaGrowthBinExamples.lean#L142) | GEO4; specification §8 / plan §6 (controls) | [kernel type](phase3_D5b5b_evidence/final/D5b5b_theorem_statements.txt#L296) |
| [GammaGrowthBinExamples.c1_strict_same_diameter](../TurmiteLean/Phase3/GammaGrowthBinExamples.lean#L148) | GEO4; specification §8 / plan §6 (controls) | [kernel type](phase3_D5b5b_evidence/final/D5b5b_theorem_statements.txt#L308) |
| [GammaGrowthBinExamples.c1_not_whole_gamma](../TurmiteLean/Phase3/GammaGrowthBinExamples.lean#L152) | GEO4; specification §8 / plan §6 (controls) | [kernel type](phase3_D5b5b_evidence/final/D5b5b_theorem_statements.txt#L312) |
| [GammaGrowthBinExamples.two_piece_growth_same_bin](../TurmiteLean/Phase3/GammaGrowthBinExamples.lean#L165) | GEO4; specification §8 / plan §6 (controls) | [kernel type](phase3_D5b5b_evidence/final/D5b5b_theorem_statements.txt#L327) |
| [GammaGrowthBinExamples.separated_point_bins](../TurmiteLean/Phase3/GammaGrowthBinExamples.lean#L174) | GEO4; specification §8 / plan §6 (controls) | [kernel type](phase3_D5b5b_evidence/final/D5b5b_theorem_statements.txt#L338) |
| [GammaGrowthBinExamples.threshold_three_to_four](../TurmiteLean/Phase3/GammaGrowthBinExamples.lean#L181) | GEO4; specification §8 / plan §6 (controls) | [kernel type](phase3_D5b5b_evidence/final/D5b5b_theorem_statements.txt#L343) |
| [GammaGrowthBinExamples.empty_no_bin](../TurmiteLean/Phase3/GammaGrowthBinExamples.lean#L188) | GEO4; specification §8 / plan §6 (controls) | [kernel type](phase3_D5b5b_evidence/final/D5b5b_theorem_statements.txt#L352) |
| [GammaGrowthBinExamples.hull_not_max_constituent_bin](../TurmiteLean/Phase3/GammaGrowthBinExamples.lean#L192) | GEO4; specification §8 / plan §6 (controls) | [kernel type](phase3_D5b5b_evidence/final/D5b5b_theorem_statements.txt#L355) |
| [GammaGrowthBinExamples.one_and_multiple_bin_controls](../TurmiteLean/Phase3/GammaGrowthBinExamples.lean#L197) | GEO4; specification §8 / plan §6 (controls) | [kernel type](phase3_D5b5b_evidence/final/D5b5b_theorem_statements.txt#L358) |
| [empty_unbinned](../TurmiteLean/Phase3/GammaGrowthBins.lean#L25) | GEO4; specification §8 / plan §6 | [kernel type](phase3_D5b5b_evidence/final/D5b5b_theorem_statements.txt#L364) |
| [inclusive_dimensions_positive](../TurmiteLean/Phase3/GammaGrowthBins.lean#L27) | GEO4; specification §8 / plan §6 | [kernel type](phase3_D5b5b_evidence/final/D5b5b_theorem_statements.txt#L365) |
| [inclusive_diameter_positive](../TurmiteLean/Phase3/GammaGrowthBins.lean#L33) | GEO4; specification §8 / plan §6 | [kernel type](phase3_D5b5b_evidence/final/D5b5b_theorem_statements.txt#L367) |
| [below_nonempty](../TurmiteLean/Phase3/GammaGrowthBins.lean#L38) | GEO4; specification §8 / plan §6 | [kernel type](phase3_D5b5b_evidence/final/D5b5b_theorem_statements.txt#L369) |
| [inclusive_dimensions_monotone](../TurmiteLean/Phase3/GammaGrowthBins.lean#L41) | GEO4; specification §8 / plan §6 | [kernel type](phase3_D5b5b_evidence/final/D5b5b_theorem_statements.txt#L371) |
| [inclusive_diameter_monotone](../TurmiteLean/Phase3/GammaGrowthBins.lean#L53) | GEO4; specification §8 / plan §6 | [kernel type](phase3_D5b5b_evidence/final/D5b5b_theorem_statements.txt#L375) |
| [threshold_mono](../TurmiteLean/Phase3/GammaGrowthBins.lean#L59) | GEO4; specification §8 / plan §6 | [kernel type](phase3_D5b5b_evidence/final/D5b5b_theorem_statements.txt#L377) |
| [scale_bin_unique](../TurmiteLean/Phase3/GammaGrowthBins.lean#L65) | GEO4; specification §8 / plan §6 | [kernel type](phase3_D5b5b_evidence/final/D5b5b_theorem_statements.txt#L379) |
| [scale_bin_exists_unique](../TurmiteLean/Phase3/GammaGrowthBins.lean#L74) | GEO4; specification §8 / plan §6 | [kernel type](phase3_D5b5b_evidence/final/D5b5b_theorem_statements.txt#L383) |
| [scale_bin_index_lower_iff](../TurmiteLean/Phase3/GammaGrowthBins.lean#L86) | GEO4; specification §8 / plan §6 | [kernel type](phase3_D5b5b_evidence/final/D5b5b_theorem_statements.txt#L389) |
| [scale_bin_reaches_iff](../TurmiteLean/Phase3/GammaGrowthBins.lean#L96) | GEO4; specification §8 / plan §6 | [kernel type](phase3_D5b5b_evidence/final/D5b5b_theorem_statements.txt#L393) |
| [bin_equal_iff_threshold](../TurmiteLean/Phase3/GammaGrowthBins.lean#L106) | GEO4; specification §8 / plan §6 | [kernel type](phase3_D5b5b_evidence/final/D5b5b_theorem_statements.txt#L401) |
| [bin_promoted_iff_threshold](../TurmiteLean/Phase3/GammaGrowthBins.lean#L112) | GEO4; specification §8 / plan §6 | [kernel type](phase3_D5b5b_evidence/final/D5b5b_theorem_statements.txt#L406) |
| [bin_promotion_increases_diameter](../TurmiteLean/Phase3/GammaGrowthBins.lean#L125) | GEO4; specification §8 / plan §6 | [kernel type](phase3_D5b5b_evidence/final/D5b5b_theorem_statements.txt#L414) |
| [bin_promotion_implies_strict_growth](../TurmiteLean/Phase3/GammaGrowthBins.lean#L133) | GEO4; specification §8 / plan §6 | [kernel type](phase3_D5b5b_evidence/final/D5b5b_theorem_statements.txt#L419) |
| [dyadic_start](../TurmiteLean/Phase3/GammaGrowthBins.lean#L144) | GEO4; specification §8 / plan §6 | [kernel type](phase3_D5b5b_evidence/final/D5b5b_theorem_statements.txt#L424) |
| [dyadic_increasing](../TurmiteLean/Phase3/GammaGrowthBins.lean#L146) | GEO4; specification §8 / plan §6 | [kernel type](phase3_D5b5b_evidence/final/D5b5b_theorem_statements.txt#L425) |
| [dyadic_unbounded](../TurmiteLean/Phase3/GammaGrowthBins.lean#L149) | GEO4; specification §8 / plan §6 | [kernel type](phase3_D5b5b_evidence/final/D5b5b_theorem_statements.txt#L427) |
| [dyadic_bin_exists_unique](../TurmiteLean/Phase3/GammaGrowthBins.lean#L151) | GEO4; specification §8 / plan §6 | [kernel type](phase3_D5b5b_evidence/final/D5b5b_theorem_statements.txt#L428) |
| [dyadic_promotion_iff](../TurmiteLean/Phase3/GammaGrowthBins.lean#L155) | GEO4; specification §8 / plan §6 | [kernel type](phase3_D5b5b_evidence/final/D5b5b_theorem_statements.txt#L433) |
| [dyadic_one_bin_iff](../TurmiteLean/Phase3/GammaGrowthBins.lean#L160) | GEO4; specification §8 / plan §6 | [kernel type](phase3_D5b5b_evidence/final/D5b5b_theorem_statements.txt#L438) |
| [dyadic_multiple_bins_iff](../TurmiteLean/Phase3/GammaGrowthBins.lean#L167) | GEO4; specification §8 / plan §6 | [kernel type](phase3_D5b5b_evidence/final/D5b5b_theorem_statements.txt#L444) |
| [same_bin_not_promoted](../TurmiteLean/Phase3/GammaGrowthBins.lean#L171) | GEO4; specification §8 / plan §6 | [kernel type](phase3_D5b5b_evidence/final/D5b5b_theorem_statements.txt#L448) |
| [flanking_same_bin_iff](../TurmiteLean/Phase3/GammaGrowthBins.lean#L183) | GEO4; specification §8 / plan §6 | [kernel type](phase3_D5b5b_evidence/final/D5b5b_theorem_statements.txt#L453) |
| [flanking_promotion_iff](../TurmiteLean/Phase3/GammaGrowthBins.lean#L190) | GEO4; specification §8 / plan §6 | [kernel type](phase3_D5b5b_evidence/final/D5b5b_theorem_statements.txt#L464) |
| [interval_contribution_box_exact](../TurmiteLean/Phase3/GammaReturnBoundingBox.lean#L11) | GEO2; specification §6 / plan §4 | [kernel type](phase3_D5b5b_evidence/final/D5b5b_theorem_statements.txt#L475) |
| [full_final_box_exact](../TurmiteLean/Phase3/GammaReturnBoundingBox.lean#L18) | GEO2; specification §6 / plan §4 | [kernel type](phase3_D5b5b_evidence/final/D5b5b_theorem_statements.txt#L479) |
| [gamma_return_step_box_exact](../TurmiteLean/Phase3/GammaReturnBoundingBox.lean#L30) | GEO2; specification §6 / plan §4 | [kernel type](phase3_D5b5b_evidence/final/D5b5b_theorem_statements.txt#L483) |
| [gamma_return_box_exact](../TurmiteLean/Phase3/GammaReturnBoundingBox.lean#L44) | GEO2; specification §6 / plan §4 | [kernel type](phase3_D5b5b_evidence/final/D5b5b_theorem_statements.txt#L488) |
| [gamma_return_box_on_exact](../TurmiteLean/Phase3/GammaReturnBoundingBox.lean#L50) | GEO2; specification §6 / plan §4 | [kernel type](phase3_D5b5b_evidence/final/D5b5b_theorem_statements.txt#L493) |
| [gamma_return_box_on](../TurmiteLean/Phase3/GammaReturnBoundingBox.lean#L60) | GEO2; specification §6 / plan §4 | [kernel type](phase3_D5b5b_evidence/final/D5b5b_theorem_statements.txt#L500) |
| [gamma_return_box_enumeration](../TurmiteLean/Phase3/GammaReturnBoundingBox.lean#L64) | GEO2; specification §6 / plan §4 | [kernel type](phase3_D5b5b_evidence/final/D5b5b_theorem_statements.txt#L506) |
| [gamma_return_box_on_membership](../TurmiteLean/Phase3/GammaReturnBoundingBox.lean#L69) | GEO2; specification §6 / plan §4 | [kernel type](phase3_D5b5b_evidence/final/D5b5b_theorem_statements.txt#L513) |
| [gamma_return_box_on_repeat](../TurmiteLean/Phase3/GammaReturnBoundingBox.lean#L77) | GEO2; specification §6 / plan §4 | [kernel type](phase3_D5b5b_evidence/final/D5b5b_theorem_statements.txt#L519) |
| [gamma_return_box_representative](../TurmiteLean/Phase3/GammaReturnBoundingBox.lean#L84) | GEO2; specification §6 / plan §4 | [kernel type](phase3_D5b5b_evidence/final/D5b5b_theorem_statements.txt#L525) |
| [gamma_return_box_nonempty](../TurmiteLean/Phase3/GammaReturnBoundingBox.lean#L88) | GEO2; specification §6 / plan §4 | [kernel type](phase3_D5b5b_evidence/final/D5b5b_theorem_statements.txt#L531) |
| [gamma_return_box_full](../TurmiteLean/Phase3/GammaReturnBoundingBox.lean#L95) | GEO2; specification §6 / plan §4 | [kernel type](phase3_D5b5b_evidence/final/D5b5b_theorem_statements.txt#L535) |
| [gamma_return_box_physical](../TurmiteLean/Phase3/GammaReturnBoundingBox.lean#L103) | GEO2; specification §6 / plan §4 | [kernel type](phase3_D5b5b_evidence/final/D5b5b_theorem_statements.txt#L540) |
| [gamma_return_box_at_entry](../TurmiteLean/Phase3/GammaReturnBoundingBox.lean#L112) | GEO2; specification §6 / plan §4 | [kernel type](phase3_D5b5b_evidence/final/D5b5b_theorem_statements.txt#L546) |
| [final_successor_start_cell](../TurmiteLean/Phase3/GammaReturnBoundingBox.lean#L120) | GEO2; specification §6 / plan §4 | [kernel type](phase3_D5b5b_evidence/final/D5b5b_theorem_statements.txt#L552) |
| [final_predecessor_end_cell](../TurmiteLean/Phase3/GammaReturnBoundingBox.lean#L126) | GEO2; specification §6 / plan §4 | [kernel type](phase3_D5b5b_evidence/final/D5b5b_theorem_statements.txt#L556) |
| [final_predecessor_native_class](../TurmiteLean/Phase3/GammaReturnBoundingBox.lean#L132) | GEO2; specification §6 / plan §4 | [kernel type](phase3_D5b5b_evidence/final/D5b5b_theorem_statements.txt#L560) |
| [full_two_endpoint_box_exact](../TurmiteLean/Phase3/GammaReturnBoundingBox.lean#L142) | GEO2; specification §6 / plan §4 | [kernel type](phase3_D5b5b_evidence/final/D5b5b_theorem_statements.txt#L565) |
| [gamma_return_box_two_endpoints](../TurmiteLean/Phase3/GammaReturnBoundingBox.lean#L159) | GEO2; specification §6 / plan §4 | [kernel type](phase3_D5b5b_evidence/final/D5b5b_theorem_statements.txt#L572) |
| [GammaReturnBoxExamples.physical_box_certificate](../TurmiteLean/Phase3/GammaReturnBoxExamples.lean#L13) | GEO2; specification §6 / plan §4 (controls) | [kernel type](phase3_D5b5b_evidence/final/D5b5b_theorem_statements.txt#L578) |
| [GammaReturnBoxExamples.blank_box](../TurmiteLean/Phase3/GammaReturnBoxExamples.lean#L22) | GEO2; specification §6 / plan §4 (controls) | [kernel type](phase3_D5b5b_evidence/final/D5b5b_theorem_statements.txt#L589) |
| [GammaReturnBoxExamples.shared_boxes](../TurmiteLean/Phase3/GammaReturnBoxExamples.lean#L27) | GEO2; specification §6 / plan §4 (controls) | [kernel type](phase3_D5b5b_evidence/final/D5b5b_theorem_statements.txt#L596) |
| [GammaReturnBoxExamples.adjacent_box](../TurmiteLean/Phase3/GammaReturnBoxExamples.lean#L36) | GEO2; specification §6 / plan §4 (controls) | [kernel type](phase3_D5b5b_evidence/final/D5b5b_theorem_statements.txt#L605) |
| [GammaReturnBoxExamples.c1_physical_boxes](../TurmiteLean/Phase3/GammaReturnBoxExamples.lean#L46) | GEO2; specification §6 / plan §4 (controls) | [kernel type](phase3_D5b5b_evidence/final/D5b5b_theorem_statements.txt#L616) |
| [GammaReturnBoxExamples.c1_boxes](../TurmiteLean/Phase3/GammaReturnBoxExamples.lean#L56) | GEO2; specification §6 / plan §4 (controls) | [kernel type](phase3_D5b5b_evidence/final/D5b5b_theorem_statements.txt#L622) |
| [GammaReturnBoxExamples.triple_physical_boxes](../TurmiteLean/Phase3/GammaReturnBoxExamples.lean#L69) | GEO2; specification §6 / plan §4 (controls) | [kernel type](phase3_D5b5b_evidence/final/D5b5b_theorem_statements.txt#L632) |
| [GammaReturnBoxExamples.triple_boxes](../TurmiteLean/Phase3/GammaReturnBoxExamples.lean#L79) | GEO2; specification §6 / plan §4 (controls) | [kernel type](phase3_D5b5b_evidence/final/D5b5b_theorem_statements.txt#L638) |
| [GammaReturnBoxExamples.two_piece_physical_boxes](../TurmiteLean/Phase3/GammaReturnBoxExamples.lean#L87) | GEO2; specification §6 / plan §4 (controls) | [kernel type](phase3_D5b5b_evidence/final/D5b5b_theorem_statements.txt#L648) |
| [GammaReturnBoxExamples.two_piece_boxes](../TurmiteLean/Phase3/GammaReturnBoxExamples.lean#L97) | GEO2; specification §6 / plan §4 (controls) | [kernel type](phase3_D5b5b_evidence/final/D5b5b_theorem_statements.txt#L654) |
| [return_labels_mem](../TurmiteLean/Phase3/GammaReturnSupport.lean#L50) | GEO1; specification §§3–5 / plan §3 | [kernel type](phase3_D5b5b_evidence/final/D5b5b_theorem_statements.txt#L664) |
| [return_labels_one](../TurmiteLean/Phase3/GammaReturnSupport.lean#L55) | GEO1; specification §§3–5 / plan §3 | [kernel type](phase3_D5b5b_evidence/final/D5b5b_theorem_statements.txt#L668) |
| [return_labels_two](../TurmiteLean/Phase3/GammaReturnSupport.lean#L58) | GEO1; specification §§3–5 / plan §3 | [kernel type](phase3_D5b5b_evidence/final/D5b5b_theorem_statements.txt#L672) |
| [gamma_return_step_cases](../TurmiteLean/Phase3/GammaReturnSupport.lean#L62) | GEO1; specification §§3–5 / plan §3 | [kernel type](phase3_D5b5b_evidence/final/D5b5b_theorem_statements.txt#L678) |
| [return_step_support_labels](../TurmiteLean/Phase3/GammaReturnSupport.lean#L70) | GEO1; specification §§3–5 / plan §3 | [kernel type](phase3_D5b5b_evidence/final/D5b5b_theorem_statements.txt#L685) |
| [gamma_return_step_arc_cells](../TurmiteLean/Phase3/GammaReturnSupport.lean#L80) | GEO1; specification §§3–5 / plan §3 | [kernel type](phase3_D5b5b_evidence/final/D5b5b_theorem_statements.txt#L690) |
| [return_step_end_support](../TurmiteLean/Phase3/GammaReturnSupport.lean#L93) | GEO1; specification §§3–5 / plan §3 | [kernel type](phase3_D5b5b_evidence/final/D5b5b_theorem_statements.txt#L695) |
| [return_step_local_inside](../TurmiteLean/Phase3/GammaReturnSupport.lean#L97) | GEO1; specification §§3–5 / plan §3 | [kernel type](phase3_D5b5b_evidence/final/D5b5b_theorem_statements.txt#L699) |
| [return_step_raw_outside](../TurmiteLean/Phase3/GammaReturnSupport.lean#L101) | GEO1; specification §§3–5 / plan §3 | [kernel type](phase3_D5b5b_evidence/final/D5b5b_theorem_statements.txt#L703) |
| [gamma_geometry_labels_cover](../TurmiteLean/Phase3/GammaReturnSupport.lean#L119) | GEO1; specification §§3–5 / plan §3 | [kernel type](phase3_D5b5b_evidence/final/D5b5b_theorem_statements.txt#L707) |
| [interval_geometry_cells_exact](../TurmiteLean/Phase3/GammaReturnSupport.lean#L127) | GEO1; specification §§3–5 / plan §3 | [kernel type](phase3_D5b5b_evidence/final/D5b5b_theorem_statements.txt#L710) |
| [gamma_return_support_finite](../TurmiteLean/Phase3/GammaReturnSupport.lean#L136) | GEO1; specification §§3–5 / plan §3 | [kernel type](phase3_D5b5b_evidence/final/D5b5b_theorem_statements.txt#L713) |
| [gamma_return_support_union](../TurmiteLean/Phase3/GammaReturnSupport.lean#L146) | GEO1; specification §§3–5 / plan §3 | [kernel type](phase3_D5b5b_evidence/final/D5b5b_theorem_statements.txt#L717) |
| [gamma_return_support_representative](../TurmiteLean/Phase3/GammaReturnSupport.lean#L151) | GEO1; specification §§3–5 / plan §3 | [kernel type](phase3_D5b5b_evidence/final/D5b5b_theorem_statements.txt#L724) |
| [gamma_return_exchanged_support_nonempty](../TurmiteLean/Phase3/GammaReturnSupport.lean#L155) | GEO1; specification §§3–5 / plan §3 | [kernel type](phase3_D5b5b_evidence/final/D5b5b_theorem_statements.txt#L732) |
| [gamma_return_terminal](../TurmiteLean/Phase3/GammaReturnSupport.lean#L159) | GEO1; specification §§3–5 / plan §3 | [kernel type](phase3_D5b5b_evidence/final/D5b5b_theorem_statements.txt#L737) |
| [final_native_power_class](../TurmiteLean/Phase3/GammaReturnSupport.lean#L169) | GEO1; specification §§3–5 / plan §3 | [kernel type](phase3_D5b5b_evidence/final/D5b5b_theorem_statements.txt#L743) |
| [gamma_return_step_label_class](../TurmiteLean/Phase3/GammaReturnSupport.lean#L174) | GEO1; specification §§3–5 / plan §3 | [kernel type](phase3_D5b5b_evidence/final/D5b5b_theorem_statements.txt#L748) |
| [gamma_return_departures_cover](../TurmiteLean/Phase3/GammaReturnSupport.lean#L178) | GEO1; specification §§3–5 / plan §3 | [kernel type](phase3_D5b5b_evidence/final/D5b5b_theorem_statements.txt#L754) |
| [gamma_return_support_iff_full](../TurmiteLean/Phase3/GammaReturnSupport.lean#L197) | GEO1; specification §§3–5 / plan §3 | [kernel type](phase3_D5b5b_evidence/final/D5b5b_theorem_statements.txt#L763) |
| [final_native_power_eq_interval](../TurmiteLean/Phase3/GammaReturnSupport.lean#L208) | GEO1; specification §§3–5 / plan §3 | [kernel type](phase3_D5b5b_evidence/final/D5b5b_theorem_statements.txt#L769) |
| [final_native_relation_iff_interval](../TurmiteLean/Phase3/GammaReturnSupport.lean#L214) | GEO1; specification §§3–5 / plan §3 | [kernel type](phase3_D5b5b_evidence/final/D5b5b_theorem_statements.txt#L773) |
| [final_native_interval_left_inv](../TurmiteLean/Phase3/GammaReturnSupport.lean#L228) | GEO1; specification §§3–5 / plan §3 | [kernel type](phase3_D5b5b_evidence/final/D5b5b_theorem_statements.txt#L778) |
| [final_native_interval_right_inv](../TurmiteLean/Phase3/GammaReturnSupport.lean#L232) | GEO1; specification §§3–5 / plan §3 | [kernel type](phase3_D5b5b_evidence/final/D5b5b_theorem_statements.txt#L782) |
| [final_native_interval_class](../TurmiteLean/Phase3/GammaReturnSupport.lean#L243) | GEO1; specification §§3–5 / plan §3 | [kernel type](phase3_D5b5b_evidence/final/D5b5b_theorem_statements.txt#L785) |
| [final_native_support_iff_D3](../TurmiteLean/Phase3/GammaReturnSupport.lean#L246) | GEO1; specification §§3–5 / plan §3 | [kernel type](phase3_D5b5b_evidence/final/D5b5b_theorem_statements.txt#L790) |
| [final_native_reconstruction_coherent](../TurmiteLean/Phase3/GammaReturnSupport.lean#L256) | GEO1; specification §§3–5 / plan §3 | [kernel type](phase3_D5b5b_evidence/final/D5b5b_theorem_statements.txt#L795) |
| [gamma_return_support_reconstruction](../TurmiteLean/Phase3/GammaReturnSupport.lean#L265) | GEO1; specification §§3–5 / plan §3 | [kernel type](phase3_D5b5b_evidence/final/D5b5b_theorem_statements.txt#L801) |
| [GammaReturnSupportExamples.blank_departures](../TurmiteLean/Phase3/GammaReturnSupportExamples.lean#L9) | GEO1; specification §§3–5 / plan §3 (controls) | [kernel type](phase3_D5b5b_evidence/final/D5b5b_theorem_statements.txt#L808) |
| [GammaReturnSupportExamples.shared_departures](../TurmiteLean/Phase3/GammaReturnSupportExamples.lean#L17) | GEO1; specification §§3–5 / plan §3 (controls) | [kernel type](phase3_D5b5b_evidence/final/D5b5b_theorem_statements.txt#L818) |
| [GammaReturnSupportExamples.adjacent_departures](../TurmiteLean/Phase3/GammaReturnSupportExamples.lean#L20) | GEO1; specification §§3–5 / plan §3 (controls) | [kernel type](phase3_D5b5b_evidence/final/D5b5b_theorem_statements.txt#L823) |
| [GammaReturnSupportExamples.c1_departures](../TurmiteLean/Phase3/GammaReturnSupportExamples.lean#L26) | GEO1; specification §§3–5 / plan §3 (controls) | [kernel type](phase3_D5b5b_evidence/final/D5b5b_theorem_statements.txt#L830) |
| [GammaReturnSupportExamples.triple_departures](../TurmiteLean/Phase3/GammaReturnSupportExamples.lean#L31) | GEO1; specification §§3–5 / plan §3 (controls) | [kernel type](phase3_D5b5b_evidence/final/D5b5b_theorem_statements.txt#L838) |
| [GammaReturnSupportExamples.two_piece_departures](../TurmiteLean/Phase3/GammaReturnSupportExamples.lean#L37) | GEO1; specification §§3–5 / plan §3 (controls) | [kernel type](phase3_D5b5b_evidence/final/D5b5b_theorem_statements.txt#L849) |
| [GammaReturnSupportExamples.adjacent_empty_still_contributes](../TurmiteLean/Phase3/GammaReturnSupportExamples.lean#L48) | GEO1; specification §§3–5 / plan §3 (controls) | [kernel type](phase3_D5b5b_evidence/final/D5b5b_theorem_statements.txt#L864) |
| [GammaReturnSupportExamples.blank_north_missing_negative](../TurmiteLean/Phase3/GammaReturnSupportExamples.lean#L55) | GEO1; specification §§3–5 / plan §3 (controls) | [kernel type](phase3_D5b5b_evidence/final/D5b5b_theorem_statements.txt#L870) |
| [GammaReturnSupportExamples.blank_south_has_negative](../TurmiteLean/Phase3/GammaReturnSupportExamples.lean#L63) | GEO1; specification §§3–5 / plan §3 (controls) | [kernel type](phase3_D5b5b_evidence/final/D5b5b_theorem_statements.txt#L873) |
| [GammaReturnSupportExamples.gamma_only_raw_insufficient](../TurmiteLean/Phase3/GammaReturnSupportExamples.lean#L68) | GEO1; specification §§3–5 / plan §3 (controls) | [kernel type](phase3_D5b5b_evidence/final/D5b5b_theorem_statements.txt#L876) |
| [GammaReturnSupportExamples.shared_distinct_arcs_same_coordinate](../TurmiteLean/Phase3/GammaReturnSupportExamples.lean#L80) | GEO1; specification §§3–5 / plan §3 (controls) | [kernel type](phase3_D5b5b_evidence/final/D5b5b_theorem_statements.txt#L886) |
| [GammaReturnSupportExamples.c1_separate_support_classes](../TurmiteLean/Phase3/GammaReturnSupportExamples.lean#L93) | GEO1; specification §§3–5 / plan §3 (controls) | [kernel type](phase3_D5b5b_evidence/final/D5b5b_theorem_statements.txt#L899) |
